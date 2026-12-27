import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31600 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 837764097147093036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503909059) (lf 1117004866230616140) (lf 15503909059) (lf 15503909059)) (node (lf 16577847527) (lf 7674755349754201849888) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 14227767307) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 9150539922645040398388) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1103472077786349576) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 122058542137406) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295670931) (lf 9150422813661565763608) (lf 14295670931) (lf 14295670931)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 7674539163777948139528) (lf 66526426882121) (lf 66526426882121)) (lf 3277079)) (node (node (lf 6375612447) (lf 837769590141796380) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 981890280339488832) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1004422578034032798) (lf 720658409657204758) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227973))) (node (node (node (lf 1335443) (lf 11543085063) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 117659287601196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 1026937271729553492) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040878283) (lf 855774095059959844) (lf 16040878283) (lf 16040878283))) (node (node (lf 647179) (lf 15301640199) (lf 647179) (lf 647179)) (node (lf 846773498580074636) (lf 12080627764) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123159329751244) (lf 1103509462792863776) (lf 123159329751244) (lf 123159329751244)) (node (lf 140754200477940) (lf 130855843250256) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 84023517546408279781031942) (lf 8412634115505134338072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 1116994970222919738) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 7453340364479616499720) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 14966841503) (lf 105557948629020) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 1026932871938015304) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345375905) (lf 909809594007109654) (lf 141302345375905) (lf 141302345375905)) (lf 3408215))) (node (node (node (lf 11074117765) (lf 100064887291958) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 7084387492795500675124) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 136353804124246) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 130853024677926) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 1116976278524887064) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 1103496269726875696) (lf 14430134419) (lf 14430134419)) (node (lf 17249018049) (lf 1044942872669519940) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945346057) (lf 119856968712216) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220062870) (lf 119859250413626) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990912328639266970) (lf 7453205258689818394636) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326251)) (node (node (lf 123705863954585) (lf 112158642372636) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 119855223881800) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 111061009776666) (lf 1859779) (lf 1859779)) (lf 3408225))) (node (node (node (lf 9731907717) (lf 1116998268757737479) (lf 9731907717) (lf 9731907717)) (node (lf 10994520702001000833034) (lf 105565196386356) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121509793800333) (lf 1026943868799320160) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 1044928579018358826) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 810731500642664472) (lf 14027071633) (lf 14027071633)) (node (lf 12953460909) (lf 116560447045686) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 1103512764549021776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260681)) (node (node (lf 120409073868947) (lf 11543085084) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 12885491776) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364451415) (lf 8560145011103226118156) (lf 69825364451415) (lf 69825364451415)) (lf 3359035)) (node (node (lf 11208532131) (lf 125352782102556) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 9150539935839179931724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099005867797004452) (lf 91270202834976) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3506547)))) (node (node (node (node (lf 286731) (lf 83572212432920) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 9150449846254446313516) (lf 15369281699) (lf 15369281699)) (node (lf 15436792002) (lf 9150548947436481200212) (lf 15436792002) (lf 15436792002)) (node (lf 9076870068535266394278) (lf 999887084515426336) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95117487743109) (lf 1026938372113596502) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 119858847760436) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827023) (lf 1103489669972656136) (lf 1827023) (lf 1827023)) (node (lf 16712130743) (lf 13154058308) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295670917) (lf 8412580072309605793816) (lf 14295670917) (lf 14295670917)) (node (lf 6863008549520194945170) (lf 7822284280641524072506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769429) (lf 720650713075810312) (lf 66526963769429) (lf 66526963769429)) (lf 3424537)) (node (node (lf 4228112407) (lf 12214255644) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405471) (lf 1008911878103760960) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 7453232285785140805654) (lf 53332689952801) (lf 53332689952801)) (lf 3195211))) (node (node (node (lf 1089541) (lf 864790088797028363) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 125355869110316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 50033081278531) (lf 1117009264277127252) (lf 50033081278531) (lf 50033081278531)) (node (lf 15973761194) (lf 999889283538681892) (lf 15973761194) (lf 15973761194))) (node (node (lf 1433745) (lf 15436177510) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 7527109351664846848054) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751184) (lf 1103496268921569316) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105565) (lf 127558247841886) (lf 2105565) (lf 2105565))) (node (node (lf 118208171548823) (lf 8412670144302153367576) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512780695877238806) (lf 112162668904506) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 909801897425715208) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227941)) (node (node (lf 35736342732825) (lf 1026926274868150300) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926222913568) (lf 1008922871206674504) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397716005126304) (lf 7010483408616565243930) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277145))) (node (node (node (lf 13221798021) (lf 1026922978950807610) (lf 13221798021) (lf 13221798021)) (node (lf 15637815461) (lf 8043618184630142189620) (lf 15637815461) (lf 15637815461)) (node (lf 5167996997) (lf 123159932829786) (lf 5167996997) (lf 5167996997)) (node (lf 974899) (lf 8191264187117543702566) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 774702703623634968) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 1008906378532159542) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 16443277380) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195139)) (node (node (lf 1261056276323049480) (lf 8486511163792654336024) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 32439015923739) (lf 123157785346106) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 738667310608580620) (lf 15101305045) (lf 15101305045)) (lf 3260721)) (node (node (lf 123708011454617) (lf 116556688949276) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161584323) (lf 123153758814280) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264549) (lf 130852219371546) (lf 57731139264549) (lf 57731139264549)) (lf 3539297))) (node (node (node (lf 1138699) (lf 589835) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 981883680853655604) (lf 11611234467) (lf 11611234467)) (node (lf 990904631520952460) (lf 136354475212896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 122057602613296) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 9150395792063801491480) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912544912) (lf 9150548930943806783542) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134423) (lf 1103512766159634536) (lf 14430134423) (lf 14430134423)) (lf 3195149)) (node (node (lf 981886983751221386) (lf 837768490630152220) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107373) (lf 8412634137495366893632) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195735) (lf 999876089399148556) (lf 123710025195735) (lf 123710025195735)) (lf 3522875)) (node (node (lf 11476983971) (lf 136347898544156) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 119860458373196) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 107762877497376) (lf 1892455) (lf 1892455)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411463179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 1008900880974020652) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874309) (lf 981901275455766612) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 792723700276658212) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918813498284261508) (lf 1026940571136852058) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460059277) (lf 123157382692916) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 1103509461182251016) (lf 53331750412365) (lf 53331750412365)) (node (lf 1117028512710705334) (lf 114362765934666) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 954862087250788484) (lf 918817891968155672) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 169328347856932) (lf 105565599039546) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426865689) (lf 7453277314084833198088) (lf 66526426865689) (lf 66526426865689)) (lf 3244315)) (node (node (lf 10805829783) (lf 102259413696540) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 1026926276613275712) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457250336) (lf 792716003695263766) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244369))) (node (node (node (lf 2483134469) (lf 12080021511) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 11543756844) (lf 12282355879) (lf 12282355879)) (node (lf 13893214411) (lf 981902374967394390) (lf 13893214411) (lf 13893214411)) (node (lf 827469) (lf 7453277330577507614758) (lf 827469) (lf 827469))) (node (node (lf 1695883) (lf 774702701744455704) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 102266795671606) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1103489671985922086) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 8560172060188781084734) (lf 1810621) (lf 1810621))) (node (node (lf 819742003801809042) (lf 8043744270026546003992) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 100617327796375) (lf 8265096210403906191418) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 999873890375893000) (lf 121510733373595) (lf 121510733373595)) (lf 3260711)) (node (node (lf 53330676293661) (lf 125351037042716) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744817) (lf 981902372551442504) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 91269800181786) (lf 6913040483) (lf 6913040483)) (lf 3440987))) (node (node (node (lf 1122313) (lf 1116994970222804999) (lf 1122313) (lf 1122313)) (node (lf 127555161342116) (lf 9150422829054728552500) (lf 127555161342116) (lf 127555161342116)) (node (lf 5436448781) (lf 1026940570264436826) (lf 5436448781) (lf 5436448781)) (node (lf 2023669) (lf 111062083518506) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 8043555118842196099096) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 7822338321638029361206) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330785989) (lf 16443572328) (lf 121510330785989) (lf 121510330785989)) (lf 3350935)) (node (node (lf 10805780617) (lf 125354526933016) (lf 10805780617) (lf 10805780617)) (node (lf 1414162721943142426) (lf 9150611983537613340730) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 107761535320076) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 1008911880453079192) (lf 119855223881756) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1859779) (lf 15435874376) (lf 1859779) (lf 1859779)) (node (lf 7047258149) (lf 8560145018799807512602) (lf 7047258149) (lf 7047258149)) (lf 3244399))) (node (node (node (lf 614411) (lf 981896874993221643) (lf 614411) (lf 614411)) (node (lf 12550758563) (lf 8043699249423435006004) (lf 12550758563) (lf 12550758563)) (node (lf 6376005711) (lf 136354743648356) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 909823887658270768) (lf 8523817079) (lf 8523817079))) (node (node (lf 1728659) (lf 819738699897421848) (lf 1728659) (lf 1728659)) (node (lf 3557187619) (lf 8412724203990356328502) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568553951382) (lf 6493929528659879837704) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211535)) (node (node (lf 156132798865434) (lf 954862082686615580) (lf 156132798865434) (lf 156132798865434)) (node (lf 864795044787683500) (lf 8265096213702441074752) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123710025162911) (lf 84672461881366) (lf 123710025162911) (lf 123710025162911)) (lf 3309887)) (node (node (lf 15235113123) (lf 6863008545114027376684) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 1008918475173527628) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726957799) (lf 122056528871456) (lf 135805726957799) (lf 135805726957799)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 8455946251) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 9150503889449974857772) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 9150593983432754987092) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257893) (lf 11006574628) (lf 15638257893) (lf 15638257893))) (node (node (lf 253969) (lf 1026943867054456843) (lf 253969) (lf 253969)) (node (lf 846773498580123812) (lf 1026919679543509044) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396644407632502292496) (lf 1103496267310956556) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161176) (lf 130855440597066) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47832447000599) (lf 1026904284635660312) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170917) (lf 963872580610621498) (lf 12148170917) (lf 12148170917)) (node (lf 66526426767385) (lf 114358336749576) (lf 66526426767385) (lf 66526426767385)) (lf 3391773)) (node (node (lf 12819095707) (lf 1008908577555300380) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299262110) (lf 1116998269160849472) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490641) (lf 122055857782806) (lf 141302345490641) (lf 141302345490641)) (lf 3424597))) (node (node (node (lf 1122437) (lf 837769590141796363) (lf 1122437) (lf 1122437)) (node (lf 1035927981531652258) (lf 8043600170231632674868) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893198019) (lf 125358687682646) (lf 13893198019) (lf 13893198019)) (node (lf 69826438291535) (lf 114360350015526) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 927837191354318986) (lf 83567715778584) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11879702699) (lf 7822284278442500816950) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1103512761730449446) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 8191291221909447508030) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963870386419851410) (lf 9150548914451132366872) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 855784546461073558) (lf 954865384040333370) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410684874907) (lf 675616915825278988) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 87045020344130017658339344) (lf 1008918473160097820) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1153027620231151792) (lf 117656200593480) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369789603) (lf 7674611231267590848538) (lf 15369789603) (lf 15369789603)) (lf 3277151))) (node (node (node (lf 79791760533807327459983364) (lf 981890277923356683) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127555161325704) (lf 7822284277342989189172) (lf 127555161325704) (lf 127555161325704)) (node (lf 121509793849541) (lf 1117012562812010586) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 855777393594843178) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 9150359763266782461976) (lf 10805715081) (lf 10805715081)) (node (lf 1369129474381430800) (lf 9150503894947532996662) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1761367) (lf 134703328460868) (lf 1761367) (lf 1761367)) (lf 3383707)) (node (node (lf 50031738724379) (lf 1116976278928293912) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 1116994970625966138) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034719) (lf 122055186694156) (lf 53332690034719) (lf 53332690034719)) (lf 3359031)) (node (node (lf 1335331) (lf 1117015860944044060) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 7896161338824648720460) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 999883785980543002) (lf 128108474425541) (lf 128108474425541)) (lf 3482023))) (node (node (node (lf 1663115) (lf 112158642372619) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 918833288486420532) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 15436071014) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 107764890763326) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 819738703521300504) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 125356540198966) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603545) (lf 6051225685288554807304) (lf 48934106603545) (lf 48934106603545)) (lf 3326223)) (node (node (lf 1302559) (lf 1035926877187244060) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 117660629778496) (lf 35738356244511) (lf 35738356244511)) (node (lf 8265145767599913156766) (lf 8559982887014198624278) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440961)) (node (node (lf 55528894275619) (lf 9150404810258172526636) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276495052932) (lf 126457528238156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 855771896036704288) (lf 15638257831) (lf 15638257831)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 7527136367765052981292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909071) (lf 8265105231896812109908) (lf 15503909071) (lf 15503909071)) (node (lf 135805726941351) (lf 909815091565248544) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000833945388945089052676) (lf 116556688949259) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288703013) (lf 954862085505450036) (lf 3288703013) (lf 3288703013)) (node (lf 1695947) (lf 1103473177297993736) (lf 1695947) (lf 1695947)) (node (lf 7986667575) (lf 127556100358206) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147957893) (lf 837753102030815256) (lf 12147957893) (lf 12147957893)) (node (lf 12282388627) (lf 12214845494) (lf 12282388627) (lf 12282388627)) (node (lf 48934106505241) (lf 693629115311538184) (lf 48934106505241) (lf 48934106505241)) (lf 3293463)) (node (node (lf 2080595991) (lf 864791188308672540) (lf 2080595991) (lf 2080595991)) (node (lf 96114251522628260181950494) (lf 8412724209487914467392) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 7453223278585886048278) (lf 1843297) (lf 1843297)) (lf 3342661))) (node (node (node (lf 1597587) (lf 11543085067) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 12101532535098593321028) (lf 126458065109076) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040681643) (lf 8560145024297365651492) (lf 16040681643) (lf 16040681643))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1116991672091082804) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 1103473179177041956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905708437736) (lf 14898937944) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 100615582834835) (lf 112160387203096) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437260579116744491030) (lf 102263037689914) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909905947) (lf 855758701897170952) (lf 52232909905947) (lf 52232909905947)) (lf 3211553)) (node (node (lf 8191210140627843104918) (lf 954868679756480540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028272) (lf 13690830920) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564942032) (lf 8191264178321450680342) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 864793387331960843) (lf 13221601413) (lf 13221601413)) (node (lf 15637815463) (lf 837768491569725492) (lf 15637815463) (lf 15637815463)) (node (lf 44535388921925) (lf 14362329174) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 7453340380972290916390) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957261) (lf 83571339657240) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 9150449851752004452406) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 134701986283568) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 999913472794493008) (lf 17248821441) (lf 17248821441))) (node (node (lf 48930482233353) (lf 9150566928849641881624) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 9150566947541339553850) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 720652912099065868) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 123708011454623) (lf 981901273039798300) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 1026943867054456904) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 114359544709146) (lf 1859747) (lf 1859747)) (lf 3440993))) (node (node (node (lf 10268778629) (lf 1116998270033264704) (lf 10268778629) (lf 10268778629)) (node (lf 10994520702000933650442) (lf 9150449850652492824628) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989769924) (lf 126458870415456) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1728691) (lf 111062486171696) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 8043591147639215128600) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 9150539923744552026166) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419557713788950) (lf 134705744511064) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3293449)) (node (node (lf 837756402512576650) (lf 1116987273641295900) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855786745484361882) (lf 1116998268757803072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364451407) (lf 7453367388276404027404) (lf 69825364451407) (lf 69825364451407)) (lf 3391803)) (node (node (lf 11476967587) (lf 126452293746716) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 954875279644983372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 7453232291282698944544) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 981868287690473483) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 864785694911365164) (lf 99517413499043) (lf 99517413499043)) (node (lf 15436792014) (lf 963886876946251860) (lf 15436792014) (lf 15436792014)) (node (lf 1908841) (lf 1071944679627096096) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 14362001419) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 9150566944242804670516) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958095) (lf 1103492968507588616) (lf 1958095) (lf 1958095)) (node (lf 16577781975) (lf 122058944790596) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966248243332) (lf 105563317338136) (lf 98966248243332) (lf 98966248243332)) (node (lf 1482805) (lf 8043645209526441345082) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 91268592222216) (lf 53332287332377) (lf 53332287332377)) (lf 3490073)) (node (node (lf 6375596055) (lf 1116992771199516700) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 8486529200181396406336) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332287299617) (lf 7453250300183650320406) (lf 53332287299617) (lf 53332287299617)) (lf 3244363))) (node (node (node (lf 872488965) (lf 864790093830291508) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 9150611975841031946284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 8412697199984778100822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973564586) (lf 93469628776486) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 7822257256844736544822) (lf 7449485359) (lf 7449485359)) (node (lf 123159329734800) (lf 134701180977188) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105533) (lf 130856782774366) (lf 2105533) (lf 2105533))) (node (node (lf 118209782161559) (lf 116558433779736) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503480342) (lf 9150503897146556252218) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224209946) (lf 8191264170624869285896) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162407)) (node (node (lf 53328528777241) (lf 12885426204) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421873) (lf 14227767368) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564843680) (lf 7453205266386399789082) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342681))) (node (node (node (lf 73735) (lf 12482723847) (lf 73735) (lf 73735)) (node (lf 15637717129) (lf 8264979113515059462196) (lf 15637717129) (lf 15637717129)) (node (lf 42336231399437) (lf 9150593986731289870426) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 999890383050309670) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 7527046284777389129752) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 12214403126) (lf 16040583343) (lf 16040583343)) (node (lf 186922882998354) (lf 16443326538) (lf 186922882998354) (lf 186922882998354)) (lf 3227907)) (node (node (lf 10805780631) (lf 123155503644696) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814629418) (lf 9150593969139103825978) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305037) (lf 91268860657676) (lf 15101305037) (lf 15101305037)) (lf 3309873)) (node (node (lf 123708011454609) (lf 1117010363385823260) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 1035953265466703944) (lf 15235326147) (lf 15235326147)) (node (lf 6778806341) (lf 7453340374375221149722) (lf 6778806341) (lf 6778806341)) (lf 3391845))) (node (node (node (lf 106507) (lf 1138760) (lf 106507) (lf 106507)) (node (lf 12550774955) (lf 1008905279020531764) (lf 12550774955) (lf 12550774955)) (node (lf 990906280989720716) (lf 15033417824) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007253) (lf 127555160834096) (lf 2007253) (lf 2007253))) (node (node (lf 1237139) (lf 810731504266543128) (lf 1237139) (lf 1237139)) (node (lf 1466419) (lf 119858981978166) (lf 1466419) (lf 1466419)) (node (lf 16577716439) (lf 7453115184498247565320) (lf 16577716439) (lf 16577716439)) (lf 3244301)) (node (node (lf 8043618172539877081226) (lf 864790088797028380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559221) (lf 112163071557696) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195727) (lf 1044912086343942156) (lf 123710025195727) (lf 123710025195727)) (lf 3211583)) (node (node (lf 12013854883) (lf 7822230229749414133804) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 8412724216084984234060) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 111061412429856) (lf 61029942616103) (lf 61029942616103)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 9328721948) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 11543314476) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 8412724220483030745172) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 104464611000356) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046280383705464964) (lf 14630469643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 9150593965840568942644) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1103512759717183496) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 13556711498) (lf 2039929) (lf 2039929))) (node (node (lf 116560313335940) (lf 954846689523990552) (lf 116560313335940) (lf 116560313335940)) (node (lf 20669964324) (lf 9150449853951027707962) (lf 20669964324) (lf 20669964324)) (node (lf 66526963769417) (lf 792708307113869320) (lf 66526963769417) (lf 66526963769417)) (lf 3277083)) (node (node (lf 12819112095) (lf 918836583665713180) (lf 12819112095) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 126456722931776) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401054597152) (lf 111060741341206) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342673))) (node (node (node (lf 4630618117) (lf 12080021515) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 6863008549512073887796) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 8412724221582542372950) (lf 120410282221763) (lf 120410282221763)) (node (lf 827437) (lf 104464745218086) (lf 827437) (lf 827437))) (node (node (lf 1433759) (lf 810731499300290584) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 9150422830154240180278) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1103496269055787046) (lf 6107619411) (lf 6107619411)) (node (lf 140753864720572) (lf 7674755366246876266558) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 963857191877664914) (lf 8265105198911463276568) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105015642742935) (lf 8412670162993851039802) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 1044909887320686600) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)) (node (node (lf 53328528744465) (lf 589852) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115557105825) (lf 1008923970718318664) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 7453232287984164061210) (lf 15504023779) (lf 15504023779)) (lf 3490139))) (node (node (node (lf 40133852209157) (lf 1116994970222805003) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044931881714614408) (lf 837768495193604148) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5167947789) (lf 126458467762266) (lf 5167947789) (lf 5167947789)) (node (lf 2007267) (lf 11409227818) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 8264916047727113371672) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 8265060179407863906358) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916741) (lf 16443621486) (lf 14295916741) (lf 14295916741)) (lf 3449251)) (node (node (lf 87971199107208) (lf 126454038577176) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015911276715) (lf 1026922978078392378) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 111060070252556) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 1008911880453079184) (lf 1026943867054456860) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 16643981384) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 882790195266093082) (lf 57731139018789) (lf 57731139018789)) (lf 3285391))) (node (node (node (lf 1155211) (lf 1008918473160097803) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 8265060178308352278580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 15301853284) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 8191264192615101841456) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 8264961083723387158552) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 123157516910646) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348821) (lf 82472499068936) (lf 53332287348821) (lf 53332287348821)) (lf 3244303)) (node (node (lf 1279039888305635340) (lf 981883680853491740) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 7010456384819777716246) (lf 122610245099727) (lf 122610245099727)) (lf 3350935)) (node (node (lf 8338730055520019054755) (lf 7084369473998944649260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839618) (lf 125358016593996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040927463) (lf 127554087092256) (lf 16040927463) (lf 16040927463)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 837764098019508268) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 918828890439909420) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 1008922873220038740) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712016103) (lf 122056797306916) (lf 16712016103) (lf 16712016103))) (node (node (lf 385041) (lf 15033171979) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 126455917625396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502259728) (lf 134699570364428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307046488) (lf 13959364688) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 84022336846697872777953286) (lf 10201137176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685058213) (lf 1008908577555415098) (lf 12685058213) (lf 12685058213)) (node (lf 103971162662587912732344344) (lf 9127526408) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3440925)) (node (node (lf 14966579355) (lf 12482723868) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 954875276826345544) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025113761) (lf 127553416003606) (lf 123710025113761) (lf 123710025113761)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 12214255627) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 100067638165556) (lf 11879637157) (lf 11879637157)) (node (lf 14698537163) (lf 1026938371241181270) (lf 14698537163) (lf 14698537163)) (node (lf 69826438291503) (lf 11140792358) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187857) (lf 954846689523630104) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 8043645207327418089526) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1103509463463952426) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 999903577189843006) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1253401) (lf 963853891597418520) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161190) (lf 117660227125306) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999920078253867210) (lf 6272586616372495335436) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244331)) (node (node (lf 87046200935750735069642768) (lf 1026932871938015260) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153027620231151776) (lf 1008926169741606984) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892579) (lf 7453277323980437848090) (lf 1892579) (lf 1892579)) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 1008911876090232843) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 8043645206227906461748) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8486529217773582450784) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 909820589123387434) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 774702707247513624) (lf 11879456905) (lf 11879456905)) (node (lf 1369129474381414416) (lf 918834387998048310) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 52232775721043) (lf 1103509465208782916) (lf 52232775721043) (lf 52232775721043)) (lf 3178761)) (node (node (lf 85231410240267290920763402) (lf 918828887084204060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 954868679756546112) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701911) (lf 127552744914956) (lf 69825498701911) (lf 69825498701911)) (lf 3408183)) (node (node (lf 2617548835) (lf 123153758814236) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 8265096220299510841420) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 1044919782925336602) (lf 125909316706469) (lf 125909316706469)) (lf 3359091))) (node (node (node (lf 1155085) (lf 963886874261880839) (lf 1155085) (lf 1155085)) (node (lf 3288703019) (lf 8043735278220454035508) (lf 3288703019) (lf 3288703019)) (node (lf 14027448523) (lf 1117019159881777254) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 111063425695806) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 7084387477402337886232) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 9150611981338590085174) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348809) (lf 84671522357256) (lf 53332287348809) (lf 53332287348809)) (lf 3162391)) (node (node (lf 2214846491) (lf 12080021532) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 8412697187890150195264) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708973726) (lf 87970996813846) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3506497)) (node (node (lf 29140078338053) (lf 819749698637578284) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276964839556) (lf 1035940072937799756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911075) (lf 8191210140623480274976) (lf 16040911075) (lf 16040911075)) (lf 3359103))))) (node (node (node (node (node (lf 286727) (lf 3539327) (lf 286727) (lf 286727)) (node (lf 11611185315) (lf 8265006130714777223212) (lf 11611185315) (lf 11611185315)) (node (lf 14362984642) (lf 8412679184486756958292) (lf 14362984642) (lf 14362984642)) (node (lf 16040911015) (lf 8191264183819008819232) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 981902372551442443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288702989) (lf 117659824472116) (lf 3288702989) (lf 3288702989)) (node (lf 14966972619) (lf 1103478674856214536) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 111063828348996) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295441541) (lf 7822284261949826400280) (lf 14295441541) (lf 14295441541)) (node (lf 12550824099) (lf 1116992771602710582) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882073) (lf 87970057289736) (lf 66526426882073) (lf 66526426882073)) (lf 3326231)) (node (node (lf 4228112411) (lf 100060390408220) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405495) (lf 123158187999296) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018385) (lf 738672808166719510) (lf 53332690018385) (lf 53332690018385)) (lf 3457353))) (node (node (node (lf 1597603) (lf 94566456066059) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 123156845821996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532535098123517960) (lf 136353669906516) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15235375275) (lf 7453367401470543560740) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187979) (lf 15301959780) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 7084387493895012302902) (lf 3288719403) (lf 3288719403)) (node (lf 114912791199888) (lf 16443015204) (lf 114912791199888) (lf 114912791199888)) (node (lf 140754200461544) (lf 15570108504) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 118207768879251) (lf 7896161310237346398232) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578662) (lf 7822338323837052616762) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 882780299661443080) (lf 52232909840411) (lf 52232909840411)) (lf 3244321)) (node (node (lf 1318945) (lf 981890277923356700) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 1117004865827602504) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714698912) (lf 8781559988681230073878) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490135))) (node (node (node (lf 1351813) (lf 102263910105146) (lf 1351813) (lf 1351813)) (node (lf 15637733513) (lf 7527109350565335220276) (lf 15637733513) (lf 15637733513)) (node (lf 5436448843) (lf 1117010363788755030) (lf 5436448843) (lf 5436448843)) (node (lf 974947) (lf 7674755353052736733222) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 6715389545532692463640) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 864791192469504054) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1103509463866605616) (lf 14698569875) (lf 14698569875)) (node (lf 141303889002688) (lf 1044949469739286608) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1261056276323049494) (lf 981868290106933272) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1531963) (lf 981886981804605498) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 7231862344203410636812) (lf 14832853205) (lf 14832853205)) (lf 3211569)) (node (node (lf 106113677861009) (lf 14227767324) (lf 106113677861009) (lf 106113677861009)) (node (lf 1614019) (lf 15033172040) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 10335485978) (lf 1876069) (lf 1876069)) (lf 3490145))) (node (node (node (lf 10268844169) (lf 105561572507659) (lf 10268844169) (lf 10268844169)) (node (lf 11745468587) (lf 864790092957876276) (lf 11745468587) (lf 11745468587)) (node (lf 936861435992506508) (lf 9150621011627589025888) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1108019663920054450) (lf 114361021104176) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1204243) (lf 8264952076524132401176) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 954863185017077814) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672278) (lf 134706147213400) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326217)) (node (node (lf 981871590588432522) (lf 94566456066076) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559227) (lf 105561572573248) (lf 12953559227) (lf 12953559227)) (node (lf 69825364418639) (lf 882782498684698636) (lf 69825364418639) (lf 69825364418639)) (lf 3440955)) (node (node (lf 12013838499) (lf 16643981340) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 8265105227498765598796) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099004218327990436) (lf 7453277327278972731424) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 98965375057948) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 954857684640268332) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200178882) (lf 119860995244116) (lf 126458200178882) (lf 126458200178882)) (node (lf 66527500755045) (lf 91270471270436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835717) (lf 117656200593419) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059301) (lf 981883683269722164) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 1103496267042521096) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 127556503011396) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558434287748) (lf 9150449835259330035736) (lf 116558434287748) (lf 116558434287748)) (node (lf 169328347856932) (lf 8265006138411358617658) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426865737) (lf 7453232278088559411208) (lf 66526426865737) (lf 66526426865737)) (lf 3162395)) (node (node (lf 6375858207) (lf 100064014286876) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 125357211287616) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 765694405930991638) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 981883680853491723) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 126455380754476) (lf 12282290339) (lf 12282290339)) (node (lf 12175202411205714526218) (lf 119861129461846) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15168258218) (lf 7453250308979743342630) (lf 15168258218) (lf 15168258218))) (node (node (lf 1302667) (lf 16644137080) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 8264979114614571089974) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1103509463061299236) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 130857453863016) (lf 2007261) (lf 2007261))) (node (node (lf 118209782145171) (lf 9150539907251877609496) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 918836587021303866) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 8781559980984648679432) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211559)) (node (node (lf 35736342732817) (lf 1116998268757737500) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691421857) (lf 1117009263874179144) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214430625952) (lf 7674566195271317061658) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3359067))) (node (node (node (lf 188423) (lf 12482723851) (lf 188423) (lf 188423)) (node (lf 15637815433) (lf 8412553066105004310580) (lf 15637815433) (lf 15637815433)) (node (lf 5167996941) (lf 125358956118106) (lf 5167996941) (lf 5167996941)) (node (lf 679987) (lf 7453277332776530870314) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 7822194189957278826520) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 1116992771199664182) (lf 1450033) (lf 1450033)) (node (lf 186922681647172) (lf 16443375696) (lf 186922681647172) (lf 186922681647172)) (lf 3260675)) (node (node (lf 10268893321) (lf 9150593950447406153752) (lf 10268893321) (lf 10268893321)) (node (lf 1414164371814629402) (lf 1008908579568877626) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832804045) (lf 7453232280287582666764) (lf 14832804045) (lf 14832804045)) (lf 3375413)) (node (node (lf 864779649745617040) (lf 14630469660) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1663171) (lf 15301640264) (lf 1663171) (lf 1663171)) (node (lf 6778806309) (lf 855768597501820954) (lf 6778806309) (lf 6778806309)) (lf 3457381))) (node (node (node (lf 221195) (lf 8456306699) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 12080185396) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1117015861346893920) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 7453340386469849055280) (lf 2007221) (lf 2007221))) (node (node (lf 1269907) (lf 6863008534118911098904) (lf 1269907) (lf 1269907)) (node (lf 3691421747) (lf 9150566945342316298294) (lf 3691421747) (lf 3691421747)) (node (lf 14967038103) (lf 630578720528236552) (lf 14967038103) (lf 14967038103)) (lf 3293453)) (node (node (lf 18143888236557) (lf 98960878764060) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 9150503900445091135552) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195679) (lf 1071933684510818316) (lf 123710025195679) (lf 123710025195679)) (lf 3244351)) (node (node (lf 15235080355) (lf 7896017206044386557996) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 123158993305676) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777123) (lf 114359947362336) (lf 131407277777123) (lf 131407277777123)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 125353654517788) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 1116987273641525292) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745221) (lf 8486511196778003169364) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353597059760200) (lf 111061680865316) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 918828891648401546) (lf 14630871130) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915728511117) (lf 1008905281033994292) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 1103473177566429196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264484952) (lf 122059347443786) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 116560313385092) (lf 963853888912949272) (lf 116560313385092) (lf 116560313385092)) (node (lf 103915996995749) (lf 864793391492759610) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287234073) (lf 107761266884616) (lf 53332287234073) (lf 53332287234073)) (lf 3293467)) (node (node (lf 14966595743) (lf 954865381221548060) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299327662) (lf 136352327729216) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025212113) (lf 114359276273686) (lf 123710025212113) (lf 123710025212113)) (lf 3375445))) (node (node (node (lf 4630814725) (lf 12080734260) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 7084369478396991160372) (lf 15503646887) (lf 15503646887)) (node (lf 13758980291) (lf 123159664394326) (lf 13758980291) (lf 13758980291)) (node (lf 630829) (lf 107763280150566) (lf 630829) (lf 630829))) (node (node (lf 1695903) (lf 837753097467166744) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 864791188845625398) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 134701315194918) (lf 14430150867) (lf 14430150867)) (node (lf 69826438225983) (lf 909831584239665214) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 963870386017198226) (lf 8412679151501408124952) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802505322663) (lf 116560715481146) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 82472767504396) (lf 122610245066907) (lf 122610245066907)) (lf 3326247)) (node (node (lf 53330676293657) (lf 8456306716) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197630113) (lf 14362001480) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876195) (lf 7674593216869081333786) (lf 1876195) (lf 1876195)) (lf 3539291))) (node (node (node (lf 40133852274697) (lf 1116994971498381370) (lf 40133852274697) (lf 40133852274697)) (node (lf 127554490237064) (lf 864790089333997620) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912724082885) (lf 136354072559706) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 127554758180906) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 8412490000317058220056) (lf 11879456909) (lf 11879456909)) (node (lf 1369121227842879504) (lf 8412634131997808754742) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832804037) (lf 1103509464806129726) (lf 14832804037) (lf 14832804037)) (lf 3514795)) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 136351925076026) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034767) (lf 114358605185036) (lf 53332690034767) (lf 53332690034767)) (lf 3506485)) (node (node (lf 8265006124671624741008) (lf 1035951066443415580) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15235375299) (lf 1032264) (lf 15235375299) (lf 15235375299)) (node (lf 6778560549) (lf 909811793030365210) (lf 6778560549) (lf 6778560549)) (lf 3309935))) (node (node (node (lf 1269899) (lf 1026932874555457612) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 112162266251316) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1117018060370149476) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 999895880608448560) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 8412535036313332006936) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 9150593966940080570422) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 7453160220494521352200) (lf 48934106603593) (lf 48934106603593)) (lf 3260687)) (node (node (lf 156132597514252) (lf 1008905279020367900) (lf 156132597514252) (lf 156132597514252)) (node (lf 35738356244535) (lf 9150539929242110165056) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099679) (lf 7453178242589612261398) (lf 122610245099679) (lf 122610245099679)) (lf 3375425)) (node (node (lf 1351717) (lf 7822239236948668891180) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 9150611993433217990732) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 7453340377673756033056) (lf 131407277777063) (lf 131407277777063)) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 918828891312324652) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 125358553464916) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016101) (lf 127554355527716) (lf 16712016101) (lf 16712016101))) (node (node (lf 253963) (lf 1117015862219309152) (lf 253963) (lf 253963)) (node (lf 846773498580123788) (lf 1035926878798266420) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709085573325) (lf 1103509461450686476) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315284712) (lf 122059750096976) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84023517438318590189256710) (lf 1116976278525247512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098981675319574692) (lf 1026922976333332538) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103972048137830297584074776) (lf 122054918258696) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3490077)) (node (node (lf 12819095703) (lf 1116994970222805020) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 963882476215304264) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345490593) (lf 7453340372176197894166) (lf 141302345490593) (lf 141302345490593)) (lf 3539285))) (node (node (node (lf 13221568645) (lf 12214951990) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 9150404814656219037748) (lf 11208532105) (lf 11208532105)) (node (lf 14698504387) (lf 126458199326806) (lf 14698504387) (lf 14698504387)) (node (lf 1648378493358686254) (lf 122056931524646) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1140957193) (lf 1026904284635299864) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 8265006136212335362102) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 16443113520) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884026638398) (lf 1044939574134636606) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 18143619768329) (lf 8265123213309972791320) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 9150548933142830039098) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 999920078253867162) (lf 7453178237092054122508) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260715)) (node (node (lf 87046201075363972919787536) (lf 13690830876) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1153027620231053472) (lf 1026940568519524424) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504007363) (lf 792718202718519322) (lf 15504007363) (lf 15504007363)) (lf 3342687))) (node (node (node (lf 9740205143286557491204) (lf 1026926274868150283) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90067113590792198824411146) (lf 8265006135112823734324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 125359358771296) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 8191291210914331230250) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 6862999526919656341528) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 8265096208204882935862) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 134703731114058) (lf 52232775720983) (lf 52232775720983)) (lf 3211529)) (node (node (lf 85232590957989897410068490) (lf 963864884028997660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221082) (lf 981890277923422272) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701903) (lf 7453340366678639755276) (lf 69825498701903) (lf 69825498701903)) (lf 3424567)) (node (node (lf 2885984291) (lf 15301640220) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 8412670172889455689804) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 1071941381092212762) (lf 128108474179749) (lf 128108474179749)) (lf 3391859))) (node (node (node (lf 24740957888517) (lf 1026937269984591883) (lf 24740957888517) (lf 24740957888517)) (node (lf 24741897609229) (lf 8265096207105371308084) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712335) (lf 16644030584) (lf 1712335) (lf 1712335)) (node (lf 8523800631) (lf 114361960628286) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147957907) (lf 837753098406936600) (lf 12147957907) (lf 12147957907)) (node (lf 12148170899) (lf 1026920779055136822) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 7010456377123196321800) (lf 66526963769431) (lf 66526963769431)) (lf 3211543)) (node (node (lf 2214846487) (lf 1116991671687872540) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 119859653066816) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708908190) (lf 7010483406417541988374) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522881)) (node (node (lf 55528894341157) (lf 7084387488397454164012) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430101699) (lf 136353133035596) (lf 14430101699) (lf 14430101699)) (node (lf 131407143526567) (lf 8560145022098342395936) (lf 131407143526567) (lf 131407143526567)) (lf 3383707))))) (node (node (node (node (node (lf 155659) (lf 837753102903230488) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 105564659515436) (lf 12148056227) (lf 12148056227)) (node (lf 15436726466) (lf 117661971955796) (lf 15436726466) (lf 15436726466)) (node (lf 16577781927) (lf 8191291205416773091360) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098442) (lf 1026938369496236043) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3020201997) (lf 8265123228703135580212) (lf 3020201997) (lf 3020201997)) (node (lf 16040714443) (lf 16442785800) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 114362363281476) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295670937) (lf 8043645190834743672856) (lf 14295670937) (lf 14295670937)) (node (lf 12550824083) (lf 864793387868880954) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 7453205256490795139080) (lf 53332287332425) (lf 53332287332425)) (lf 3408153)) (node (node (lf 6375596059) (lf 918834384642424860) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405487) (lf 9150593972437638709312) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018337) (lf 91269531746326) (lf 53332690018337) (lf 53332690018337)) (lf 3162443))) (node (node (node (lf 873787397950750852) (lf 837768496066019380) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10847144907794593103878) (lf 9150593961442522431532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 14228111444) (lf 1663051) (lf 1663051)) (node (lf 15973761226) (lf 909817290588504100) (lf 15973761226) (lf 15973761226))) (node (node (lf 1302673) (lf 15435874315) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 837769591081353270) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 1103489671851704356) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105589) (lf 15972810840) (lf 2105589) (lf 2105589))) (node (node (lf 100615985504407) (lf 8265096191712208519192) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512784544503578646) (lf 8265060181606887161914) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 7674755336560062316552) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277089)) (node (node (lf 35736342749213) (lf 1008911876090232860) (lf 35736342749213) (lf 35736342749213)) (node (lf 1441187619047604256) (lf 963886874261880904) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564941984) (lf 999881586957287446) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178841))) (node (node (node (lf 1613957) (lf 981886979388424203) (lf 1613957) (lf 1613957)) (node (lf 11879620745) (lf 7822257255745224917044) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921869) (lf 8412724223781565628506) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 909818390100131878) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 6862963498122637312024) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 954863182198407222) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 16443228222) (lf 1744981) (lf 1744981)) (lf 3187075)) (node (node (lf 10330573015638421454856) (lf 8412724187497681911832) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 34638576050203) (lf 8412724206189379584058) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 7674584201973245181964) (lf 14832853197) (lf 14832853197)) (lf 3244337)) (node (node (lf 123705863905425) (lf 1117009263874179100) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624713411) (lf 1117015860944044104) (lf 13624713411) (lf 13624713411)) (node (lf 7047258211) (lf 127553684439066) (lf 7047258211) (lf 7047258211)) (lf 3514795))) (node (node (node (lf 83572548509828) (lf 589831) (lf 83572548509828) (lf 83572548509828)) (node (lf 102815948431523) (lf 954862082686779444) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989769868) (lf 1035951068054077536) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2040053) (lf 11811881008) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 98966247473176) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 117659958689846) (lf 12953460881) (lf 12953460881)) (node (lf 14967038163) (lf 1103509466953613406) (lf 14967038163) (lf 14967038163)) (lf 3178765)) (node (node (lf 981886983952621706) (lf 819754091852234780) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685107381) (lf 7822338327135587500096) (lf 12685107381) (lf 12685107381)) (node (lf 105784551419033653416149022) (lf 909804096448970764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506491)) (node (node (lf 15235063971) (lf 1032220) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 8412697194487219961932) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099005867796758692) (lf 104464342564896) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 102263909990428) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 963864884029227052) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852101) (lf 9150566961834990714964) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498697) (lf 7453232293481722200100) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 774698310208405636) (lf 1026940568519524363) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 8412724202890844700724) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 134699301928968) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 130855037943876) (lf 16577650871) (lf 16577650871))) (node (node (lf 116560313385106) (lf 864774699795087384) (lf 116560313385106) (lf 116560313385106)) (node (lf 20669964338) (lf 8412580091001303466042) (lf 20669964338) (lf 20669964338)) (node (lf 48933972287513) (lf 7453250292487068925960) (lf 48933972287513) (lf 48933972287513)) (lf 3195163)) (node (node (lf 10805829787) (lf 864793387331960860) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 9150611986836148224064) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457315872) (lf 7453277321781414592534) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211601))) (node (node (node (lf 4630585349) (lf 1026919677798285323) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 136350985551916) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 9150566962934502342742) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857051963562) (lf 96768163708966) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433739) (lf 1032203) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 8412553067204515938358) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 16443031590) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 882809986475393086) (lf 2007229) (lf 2007229))) (node (node (lf 118209782210711) (lf 954846692342661144) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 7896161328929044070458) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287405265141786) (lf 936823495189987336) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227943)) (node (node (lf 53328528777233) (lf 105561572507676) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691323553) (lf 116556688949320) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 720660608680460314) (lf 1859683) (lf 1859683)) (lf 3391835))) (node (node (node (lf 319495) (lf 12483387450) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 102266661453876) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 9150612001129799385178) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 792726998811541546) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 7895981166252251250712) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 100064014434358) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922882998340) (lf 2007128) (lf 186922882998340) (lf 186922882998340)) (lf 3318163)) (node (node (lf 88520954929289) (lf 1008889887871205400) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814563866) (lf 125356808634426) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008927827197329612) (lf 7453277316283856453644) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3391797)) (node (node (lf 1008894837821472912) (lf 1117012562409111580) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1728707) (lf 1117018059967332424) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 8191210137324945391642) (lf 7047258181) (lf 7047258181)) (lf 3342697))) (node (node (node (lf 352267) (lf 954875276826345483) (lf 352267) (lf 352267)) (node (lf 12550791339) (lf 1116991671688036404) (lf 12550791339) (lf 12550791339)) (node (lf 5436465227) (lf 126459138850916) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 882802289893998640) (lf 2023543) (lf 2023543))) (node (node (lf 1466515) (lf 7084369463003828371480) (lf 1466515) (lf 1466515)) (node (lf 3959857203) (lf 981884782781349942) (lf 3959857203) (lf 3959857203)) (node (lf 16577650839) (lf 5682272789415183171592) (lf 16577650839) (lf 16577650839)) (lf 3162383)) (node (node (lf 1279039888305635340) (lf 918833285130780700) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058221) (lf 8043735284817523802176) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162959) (lf 5903651740395191353366) (lf 123710025162959) (lf 123710025162959)) (lf 3277119)) (node (node (lf 12013887651) (lf 98967589650476) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 9150593979034708475980) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257891) (lf 10738139168) (lf 15638257891) (lf 15638257891)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 229387) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 112161729380396) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 123159530176596) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835916005) (lf 114360215797796) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918828891447050372) (lf 119855223881739) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460010125) (lf 125356405981236) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396576851988690042896) (lf 16442818572) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161192) (lf 127556905664586) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1237015) (lf 1008889885857742872) (lf 1237015) (lf 1237015)) (node (lf 12685058227) (lf 954865381221662778) (lf 12685058227) (lf 12685058227)) (node (lf 66526963769369) (lf 111059801817096) (lf 66526963769369) (lf 66526963769369)) (lf 3375389)) (node (node (lf 10671579287) (lf 981886979388424220) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327646) (lf 12885934144) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025212065) (lf 10067050518) (lf 123710025212065) (lf 123710025212065)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 98964502642699) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 7527091336166825705524) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698520779) (lf 9150593984532266614870) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 111061815083046) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 864774695634042904) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 7527136373262611120182) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 1103509463195516966) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 936853182003937342) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 963870386419859607) (lf 117657945423896) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 135802505322647) (lf 9150539925943575281722) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 7453160222693544607756) (lf 122610245001371) (lf 122610245001371)) (lf 3162411)) (node (node (lf 53330676293649) (lf 963882476215304220) (lf 53330676293649) (lf 53330676293649)) (node (lf 869299194305052832) (lf 1117010363385823304) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15369789635) (lf 7453250302382673575962) (lf 15369789635) (lf 15369789635)) (lf 3244383))) (node (node (node (lf 9739988966106397196292) (lf 102263910547514) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555161342088) (lf 7527136372163099492404) (lf 127555161342088) (lf 127555161342088)) (node (lf 114912724082829) (lf 14630764634) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 7453340383171314171946) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 94568200896536) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 112162400469046) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653364932) (lf 1103496271069052996) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3547567)) (node (node (lf 50029859676187) (lf 10201579544) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911211163) (lf 12483280954) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 9395961868) (lf 69825498701915) (lf 69825498701915)) (lf 3522869)) (node (node (lf 1008911880453030032) (lf 15033171996) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1613893) (lf 136347898544200) (lf 1613893) (lf 1613893)) (node (lf 13134550210374361710628) (lf 936833390794637338) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342703))) (node (node (node (lf 1400971) (lf 13690830859) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 9150503893848021368884) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 136354877866086) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 1071953475720118320) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 1008906380545622070) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 5903651732698609958920) (lf 66526426882133) (lf 66526426882133)) (lf 3293455)) (node (node (lf 156132798865420) (lf 1026919677798285340) (lf 156132798865420) (lf 156132798865420)) (node (lf 35738356244527) (lf 954868682575216704) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708973774) (lf 693636811892932630) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408193)) (node (node (lf 29140078338083) (lf 100067101294636) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026932878448541828) (lf 1026932873683042380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 7674701306558673305632) (lf 16577798375) (lf 16577798375)) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 1026915282369413164) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 9150539918246993887276) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 9150611997831264501844) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093924) (lf 7453340379872779288612) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385035) (lf 123153758814219) (lf 385035) (lf 385035)) (node (lf 846771849111306380) (lf 136351522422836) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085556881) (lf 16442900502) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315284712) (lf 127557308317776) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84023517546408279848181766) (lf 7822338305145354944536) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 12482838586) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297449857048) (lf 127552476479496) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3522845)) (node (node (lf 14966579351) (lf 102263037575196) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 1008918473160097864) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 855766398478565398) (lf 123709890896033) (lf 123709890896033)) (lf 3359063))) (node (node (node (lf 1155205) (lf 100064014286859) (lf 1155205) (lf 1155205)) (node (lf 15637733541) (lf 819754096684089396) (lf 15637733541) (lf 15637733541)) (node (lf 8043708269824413548682) (lf 1035945570495938646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 127554489745446) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 10200776728) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 8412580088802280210486) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 1103489672657010736) (lf 14430134467) (lf 14430134467)) (node (lf 17249018081) (lf 936856480538820676) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233367) (lf 8412697165899917639704) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107986125593821334) (lf 8412697184591615311930) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 999920078253801626) (lf 693631314334793740) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309867)) (node (node (lf 106113677910169) (lf 1117004865827602460) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620096835744) (lf 14630469704) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15504007331) (lf 104463939911706) (lf 15504007331) (lf 15504007331)) (lf 3375457))) (node (node (node (lf 9740205143287027277830) (lf 12885426187) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10994466657705893576714) (lf 8412580087702768582708) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301325) (lf 9150612004428334268512) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 999892582073565226) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 7084360455804573614104) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 8412670160794827784246) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856315822162) (lf 134704133767248) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3227913)) (node (node (lf 120409073901723) (lf 1008900880973791260) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 1008911876090298432) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909938767) (lf 855760900920426508) (lf 52232909938767) (lf 52232909938767)) (lf 3522871)) (node (node (lf 2886000675) (lf 1117018059967332380) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 116561923440716) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099005867797004484) (lf 7453223284083444187168) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3424627))) (node (node (node (lf 42334217805837) (lf 14227767303) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020251149) (lf 116560312827956) (lf 3020251149) (lf 3020251149)) (node (lf 14966989007) (lf 1103458883646619656) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 12751405118) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295441555) (lf 102264782405656) (lf 14295441555) (lf 14295441555)) (node (lf 12550856883) (lf 126456051843126) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348761) (lf 7453178234893030866952) (lf 53332287348761) (lf 53332287348761)) (lf 3227927)) (node (node (lf 4228128799) (lf 98964502642716) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 9150566950839874437184) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926440472734) (lf 7453205264187376533526) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3547567)) (node (node (lf 55528894275589) (lf 102266124582956) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503843523) (lf 13691240524) (lf 15503843523) (lf 15503843523)) (node (lf 15504007335) (lf 882793493800976416) (lf 15504007335) (lf 15504007335)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p31600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc847df507985c602e283bc1cd0b4d41d61568fbe8f131fdc3c4507381be073a838c47f01713f6e0518fdb023941be199839ca0db0aec05c506b88261252834c2630016056a833c02b01094196803873a8f1b1e3424b46f98df2028a831c6b507051bbe05186ef0fea1b6c02d5061809604f408e505fa00e1e4282ec27b04c1416e37780a29f833f04113504da09a028a3eec7f90fba193a828c04b20a141661a38380a0af0f142025055818a017e025805ea0a713642c18576a0a300b402b504f827a031415387329f8f012c7dd42d987420b62399c04b1fca1eec39982250016000c7e34fe580961b8c3818fe4a09b1bd43b7c7d30edd412e7ee8710a093067419d47818fca1e027f7cfef0145411e37880a2a08b40bc1d45043a00e1baa08dc0e7023509761a3825ca08312cc2a98528a07f154c630503d857a0e6281dc06f04b940e61bd83a2a06f1ffc3b1c7f90ec540d63e9873ca0671cfc3dd86eca06301cc06a82931f9540be3f587788da31b443c9502d896214447d846d58daa1e6a815c6710d2d40a63ff87af8ff21eba3f5c7ed0fd51bde37b80a2a04f1e943e388028f2f1fe43cb4f3985de0c3a39bc7371e720b4a812c1df1fef3fdc7df4f8b81a607323b0c3a31f161d82811c23b067540867cc830ca03f19ec2ad86baa03b0bbc186501ba02e0efa80cc2f506fe0d3280bc0d31fb11fee3fe87fb1f39405624080b8a02703447f54fb9814e02b47dc500385de400a808c25f1fa3028c7e88738a01f1fd439b500d827a015a805c7e50e5d402639290078fca1b7a802c04d01463f6c0905003861a3ddc1a650018ffa1d827ffc0b507393ff67cc86969ff7097c7f0c7391fc20b52796c0391e593fe67cd86968dd31fdc374474380de013c0ef87431fef097c3968ff58fee1ce27f9c04f0e853fc603980d7011d3fbe37787f50dcd3fb6060828105a93fae0398037011d1b4605186d10df11bce37980a29fd31b3c16a474383be089a363c0a30dde1b1c3a182d49fcf039c3a54fe580ae000408d4fe38dd23f863fb87449fbf01e423d80b88e971d2c0514fdd8fca1bfa7edc6ff0fca1bca3a5c6f51e56046a367c6cf0e953f660398fb88df71fd437d4fbb80ae028c7dd86da9faf1f4c3894fd58306046a7e9c2c7067d1cae3fa872a9fa31fdc3784fcf875e0e627e6c72103753f2e020808e9f9303ac09847018e021f4c3984fc78236015c7e2c6fb0fea1b6a7e1c47d01713f0639980a30d9e1bda0b3c07502cd3efe0ef82249f7b0b4c05187431f771fd43774fb9807e023a7dbc0a701520e727dac2171e8905ae03a816a9f670684770c4890b010e5e3388ee0872b0e5c05983948ebf1a3c095830106791b5e36b875e9eef3ddc3b046a18cd61a820f5c1eb03da19927d8c4cb1f5f1e6c34c86d58daa1fc27d6cf871f2f3e5c3fd4fab80ca054a7c1c1ab0b1d1b667c186d90ec21eb47d4c34d0c9a14a27d3c4510b213e96095833e9f4719cc30886949f4305640b84f9f8f360bbc36a8755061d3e7633886ba9ec33d843b04f9b861e3e663f4874f8ff21d3a369c7eb0da61de41d14f978db21f9c34c4f95859a0e8a7c9c0e103a53dbe3448f6e9f2319341874f8f8ce21a627c6c1e7004d3e2e36c87749f1312c42944f878cfa1aea7c2c1b507493e0e3ba83a49f030e941938f7f8eea1d663fe87589efb1e5c3fc87c09ef706c41d247518ea20e9436987789ef31fec7bbc7fd0e993dd6176830e9ee704641934f718d0e3dbe3608f6d8cce1a823efc7df0c9d3dae38d87998fda1e627b4c7ad0ffa1c5a385c6d50e153d9e3d987c70ecd3d963ca8f638ffa1eb27b0c7fd0fcd3d7e369875d064d3d7626f8f5b8f2a1e7e3fe879e9eb31c6c7abc7ed0ea13d5634184ff023213827a9c2c304e53d462a3843708c512ae3f587ed0f85128625080ab0955177e33485de9e9f19f41be83249e9b13d47a5c4af09913d2600a802307e90a360f1828d04e53d1e18c80ef0215167e1e6859e9e8b19b41b5831c9e87052c7a0c0eb02153cfe2f786648d4b1afc3524f3d85aa3cee3958f398fea1d0a79bc36906c13cd605380ab0af915e6244819f09da15e2799c36d0d653cc605580b5039d3cbe203868b08093cb606c815100cd3cae3e987009e53120c793c4071e4b17bc2fb86649e470d9c17c831c9e4302c401341e783ca079c3324f1f8d16120c2034f1d8906101278dc0d90322053c0e64f19891a02e278bc54b08cd3c5632c865f09e13c4e23f81950af13c4636086a49e1f1a143514f0d80460f241e5811306321992785c14b1e1303ac08641d78a9611aa0e8c1d7014e0742504ca0906d22c4a783c6670d493c1623f84a89e0702cc0e94f018766037c1744eff81fa082c0134efd857e190a2cfc079090610fa2ccc5a10b3e1aca2cac5990b2a1aca77dc4f10d163be2777c079078e3bba77cc47d0af70f1420345778af602d42bb4ef788fa12a277ac1950b3611fc2be4ef388fa101a778c0dd00cd3bbe22a847b087d3bb623e84049dd707a413947cb8ff21f2a774c6551dcf152c3594ee58cc6196c11a833e9dc718147654ee18d2e3b7e35c8edd8fce3b6e3fe87fa9db319d428286989daf03ec0b24ed39da6305c76ac4f718693b4e27e8509180d3b4633b86989d9f12e425d80269d9b0bd41ba834a9d9707a416082389d93154c763c4b30a4d) (ReplayFast.packedGroup 6 0x774016825f20ca015a6d5c03103ba0204819825e9b1f419402d4d8b854a07746c4cfe104bd0f2e1e583c90cc9343e02b8fc51a1d35d6165839a9a9f064c0e64d4d8eb21d323fec7290e751fe63e2858c8fef04f4687476b84c63fd43b5434182661a3c19d40a39c6e028c18f83411c6e028c18f8e511b82077c1538d110e5a3fd413183471cf50d067368dbb1c9a0abc1a381df04c61cec805822486730ce432e83408abf06342af46ff854a1bfa1e0c2af07811fd603590848fdb01ac7f747e5809e3f023f1c0471e191f8678f84f08fbf0f3479447d982063bfa12ec06f04b91f5e064906a8fab05f483047d380d6419a3a1c2ad0e85016e025805a80af012c02b405d8096017202cc04b00b1056e036815a844b013c112408580d6021212fc06f04bd0576036815c810301ac040442d80e210b2115c04f045508a6027822882430134090411d809a047208fc04d023d10ae038842a810701ac041408780d6021a131c06f04c51a76333869c8f8f1fb43ef47a38fda1e8a3aec7ed0eb91c263f687088e331fe438c47298fca1ca23c3c7f520b51dfe3fa87868efb1dfc3be47698efe1da23abc77f0ead1c7e3bf871e8f8b1f1c3e247b38f8e1eca3d2c7c70f491e6e3e3879a8e3b1f1c38e47858fb21e123e6c7d90f991b363fe86cc8ee71dcc3eb47cf8ee61f3a3dec7730f791eae3b987aa8f271dcc3c947838ee61e0a3ddc7bb0fa91ee63e987b88f531f4c3d447278fa61c9a364c7f70d91193e3f1864e8fb71f8432746cd8fb6193a008c6cd00211b2636480109a7b0d1c0c282af0701344602790749a1f039c0268fd48d431a1c3504d0d80ee3d4a352c6670d491eb63338f0e8e8b01147a3428d80ee0a3239fc6671e211ce606e8ef6887f01e421f409780e6025a049c0730125178633485e084e701dc139473780ee3baa048c0730121023e039808e812b01cc04a45e78cd2179a2f1c6690bc5179633485e489af19ac26b431d8cda0c7234fc6670d3d1a8e33386a28e5f01d476b416580ea05920b1c07502c505a603a81688e2719b4791470f879a3c72051c0a31cf51bfe39b825e8147398c0518e508de3170401340a3814638dc6e081df00de0aa41a382630e721fdc3a28deb04f60b5a051c0a30dbf052c0c88fc88d3b1a1c34e43c180de0d1c131873f0f761bb41e0800101010b5e15480cb05ad1b2e1cf81cc878301bc0c283472132056a130c06f0e4e1c8c3e987f70e7a1c3c83440a3814639ec1308dbb1c6239346c7806d030a0d1c073804f0566077c190826305b21cec39c873f0fca1fdc3dd86ff0ed61c5408d812120b20e0c0ad813b073e06a42b08de51ce603640ca81cc84c30f041308e51055201bc0ef86cb1aea34dc1a382630e721fdc3a2827901820b52365c32103be01bc02782a90d9634f413c8ff68d970c840ef806f009e0aa41a38ffa84c30aa47168db31b1235340378185068e039c13c82610e7e1eec38a815b02da3cb46f143c1878239446e081df00de013c154834704c61cec3f2872f20f6364a08dc185009e0c8408d43c1806e03447168db31b1201bc1a381850782033c0658e451bc6391c36f86cb0276019a36fc34701a20aa46a746cb81ce013439d873f0fca1eec37f8715023a057426c84dd0a4239242cd8f12878338b41a380d105523fac6a782751fc10b5e1d082d68147028c73d42d980da426a051c3c11a1e38c47168d0d1b663624154806f068e012c063818501ce1c4c0ae815b0a42028c6f1813d07421b2c72482d90e761ce43f287f70dfe1c8c830905303790b66063804b00de0aa4131800300ae1b7c3f2874705b11b2e073806f1a224172051c04b00de0aa403d81a501a6353c39d87e50dfe028c365811d0966149c3d687fd0e2e05da051c7390fee1bc439d87e50dfe028a6a7c06f00e6098c13081dd04ea3f2c7074d118e761ce43f287f70dfe1bc4721811c8e27031c025834700de0aa438887130fca1f4c36f873d04c609840018275202e40346f1455f8abe401409085630e061dc41c1455f8ac2157c82683829a1f0f0484982b3009e343c67f8dbb1b6e35d403781df0312413c7df8dab0e5e1f9439d901704ea097a687c2b3009e01b484e81850566343c72643c19b96424c1e040a3818e012c15480a30abe1b2c08e43c19b9640946e5806d030a0f047188e2d1a1a36246a682a9068e012c13c82610e761f9437f811b0d97050472343c1830a01b402782b31b1634447268d8f1a9e0d1c0ef80e7017a00ac131873b0e721f943fb86cb0dfe1cbc3788011024208ac05183c109b217a4236840c9b170acc027806d1b1642761a381df1ff7098c39d87e50e5e3efa72bc1950b01362e15981851a1f343c6c54e438abe028a6e5ce431cda372c72b8d211aba0a9c03681df018e09e47fd50259b6636ec69e8db7009e0acc03582792049426e0ae9099a06a098a687cd0f018e1ccc0a08e5aa12f15f42bf9095897a150281ad0350e251dc63dd8770877b1aa435883b8876f0ef435583b6a12738dc848c3211b251c363fa870ca11f01ac060828100620202846c0750336420a845c0ed004d42260c880b89fa33f441314ef1807a3bc2843c37f158142161408fbd81823ef2113c04f044d1bd637a80a29f87038c7e1508381c641c27f7cfef010942064c0837d131d41fe16f80b8a0fb036c16e8feaa0f7)) (q (ReplayFast.packedGroup 6 0x2ec80680bb0136129c04c8deb019a3a4401f845f075601cc7e282bd03be364c74a80e704023f74130811c87570eac1d88ccb0d651b2e6a980bf1bd5080639d8200894f064c1d781df202609d412f873b201609346888ff3063e38b2131c0011c6e1b2c40384a704c633ac05f8d0684c700e413148079c6e000468b803f1cf6098e0ef809b068e098c39d900b0176344480690908d971b2c71b476f8ede34f2365cd2b1a2d129e6ae80bf1be909fe25885268237196434f400b85ee0c72000ce511c6e000c000800b1b8209fc0bd8179057a0ab40ef811b094e350401580570db61cac8078d1104c60c7c1a2839c894f046c13f8179057a0ab41d786ca823709fc40384a701aa01cc0c3817b057a046c702848919e9201e0bd8179057a0ab482886db07260ebc6f5427f900e077c1568d2704be09fc6a946cb87261b6c3654807855a201c36d81df201e097c13a8d3781aa3f6267ac19d0171201e82890311c29129e7f58e14801737040008e370006002c06a80df094e39ea399c0592086020a253cffb055a077c1a38d2704c512460cf81308017000471b80030e6612440c28ffb0016357401580570db61cac4038d10801706147fd82ad0016405a248c0031c6e000439982ad03be01bc0278cf51a4e098c1a38d5d0056015c36d86dd0dc21cac3c386e90e4e3444236831f0dbe37d40b68083037611042c18491094e3aca693c2ad00de013c39d8ff5200e402c82380571fe611b4017802b0bd215ec6b14cf5800638dc67a80009a430afc1744cf599ea0ab40058fd899ff3dfc1d14cf5855a077c037804f068e098c39d8ff52062401c805904720a2015c7f9846d005e17a42bd8e24900f0c7c36f4733855a077c3998d9d068e098c39d900720a2015c6c1802b100d1cce15690330e660c8473d4807a06234da005c275052636cc70f40019c6e000c0008dc10016036c68b400b8016345a100c25f04ea0ba2005c20100150f0637d8fcc8403028c15683c104011cf62da85de878305b46f540a383260ebc0a881cc8017028c1e080a31aa6067415e80730172002c0bd818709123812005c19d057a0ab40ef804f00150f066a9811b057a0ab40ef806f009e3f640058275016a068412f87430e763fd42f48fdd208e0f046d184791dfa36921e0c0e7023a3a54130c4dd1d25046e0bd81831afd028e05183af1e35028e0c982bd1b260ab40ef804f0306354c005c06f00e6404c05c827508da4042000ce37055a077c037804f0006046c06d80d501be038c67f8d211a0e33ac7fd8d27068e05b413080a304c6002c0dd80011fea1b9c82384910105046e6e08e3703be000c403873d023633d4690827f078133d615682019b56091c70a411b855a077c0b68d071bea00e41a382630e763f74394811b1afe03ac0a682470216377c185803104fa080239ec2ad03be34ac690834704c61cec39e8fdd0ede046c7f78cf5032234b60a581cc9a5739ec15681df068e098c39d873d20161dbc6958fef1e3534ae8498d10900f000c71b82ad03be01bc0279025100e3fec81a8d2119d60d1c03982630e763fd47ee9047023611b467a80b9033e34ac23c8fbf1a5940d66a98ffb055a077c037804f202609d412f8ff5208e39ec039846d0172077c156901304ea097c39d900b006e0244818903508ba0ab41268e151d2e3a142e980350ff940d681a819f1d2a11c47485035a1223442403d0251c6e0ab40ef806f009e201c6908ceb068e061403982630e763fd47ee9047023611b48448cf4900f38dc15681df00de013c00190351aba0d1c0c282630e763fd47ee9047023611b469b8191029e3c6c05c880707660d7a81ac2ad03be404c13a825f0e763f741708f1b1cf6046c6c95033830a060c6ce50259c6e000c68b82ad03be41f46ae83470072098c39d8fdd023634dc806c14d00cd3fee0c2817b1be93fde05e802b00ad3fbe1cf8d3d063e1b7c8494fe18a9a1aca005c347055e1c348078fe10016098a7f5c3af057a035414982e89fc30d1c0c2815a9fab0e6c17f83609f970e2405c4fc5857a06848414f1983423c623fec1dd04be1ff41014fc1821a0454077831c9f7f190c731c5bb0c59000e0018e629ea703ac09c4f478dd21c8a001c0031ca13ca61e583f89e47123437f4f1985963c6278fc48909da102a78ec5b50c593c4e0a18e929bc740240dd427b89121012001c0031c6e032c13d8de29b5709f46d54f1185de0d2a787c30d0e9e1ddc1d14f0d823a3cac0084eff88fa128a775c0a9014e0e6276bc2970d65117e06b845f01213a661e283f49ce700941fb4e6d8f0e3f323c6c7870f19393601082209c870be4183810a9b1306846ba40038006390c71b80c71b111b2e02b802b1aa50e4e0ef872b201e0894131831f068a0e4a001c0031bd5028e0ad903504c5000e72180c71c6e077c03780a30326034c001813b202e09d43654e4783ce08826f2c48b0af5000e0c980c703be0a947238de5202e09d4001825f073e1cec803805f1c93034c6658e931c6210747484e479c2a031c15282771b653916366874c8dff0b2c32146cb8d961bfa721cdeb1e5a345a718c59903a538b674b85eb1aea3a62707c19d1f9136260ef8d5304f236226f2c04101a60a5c0474de383be36261528d8880070a9403782d30dfe1d1c0018dcba00e015a6ddc3c507ed36de1e283f89b67) (ReplayFast.packedGroup 6 0xf1c0238026a2c3052c09945ab8a6e167a115c2ad045510be2a3842f0b55457e1f880450bc945760da915b9b261a6a5fccbf90c6a28b28acc0e10b4d3da67b48766a1430d948504f698f6614a20b9cf6902e5455e1b286b2a2ab12d48a9c68f0cc945463618f32a29f1a3c278511b8c8e192488d514d832642e28a5c6710d290a362da8f1d051a189a8a4c43708d141762f085df009241728a3c02701fe07328a2c5570a4d450e1be83a4a28301e403b8e62a27f1a1489ec6c10d3d44ee05e802b0fd944e60398077043a0a7a89bce551ab609e4735513580e63c5a899c4650162029425451078162029403c8073220d44c60e483bea25f3b6c35c512980f201dc78e8073003e004c89447db8fb61e6c26448758c6a21d2896c6370d71207e3f4874f1e71207640f881ca2571444893512987f211a240fc07900ee207a893c30f224b1d5c3f98698903f18c478e881ea2470dfc1cb51218fd21d3c80e487580f201dc3198874a22712c42654f7380f201d42a291128d071a0c7b9511f895e13e4265511d8962142c88dc4cb22330c3c88bc7570f39445603980770539444e25b8540a22301cc03b829e8bdb17b4332510d86de4432887c07700e61ac488748759e3a21d2887c2e105394436107829ea21719dc8854f5f9ebe200236bc6d7064d442e19386990daf1b5c3f95109848e0efa7f5c66d1fd5441e2548466a20b155c29451039b9a37e40b68d5ea20302c4057807900ee3efc31550ff8056016482187d2a1fb19dc17a830f1a9a0c9a87dc67705ea0dd47c050f98c6e18aa87bc6d5099543d63438f6ca1130db484450f38d620efa878c12b096a135c27884890af543be3a78287062543b635390eb83de07c433250e98f5e1f042c750e781ce3f6a872c19906ae058a871c6790d71438606f90df832a02e286ece8908263a6a86dc48b0815436623e84a4a1af0ae414490d583c609ca1a4c3490fb9434e01190af1d9e0432868c03b00cd2f463098bd0a19f18cc63950cd8c2218345e650cb98e218cc51747fb8ff61f9a864c4bf09d60f4433250c7a17202e403a8360a18b364c76850c3a05214a2195c51d0f561b92191c3230c920caa3a0c7730e8143063028238a17f1afc359415b8306039c0ad50bda0be125a85dd043010142e603b82c3017142de15e839aa16b1ddc1d24fdb809a3f6a859c18302b6412c08e50b18092009a81dc1dd04fa40ea857c5bd215b1a3433242e585ca0db4045829ca1570a940ee827704bd42a60cb80f30271429e244840aa0cb120c83250a58d123db2851cf570ef142861c282ff06b53eb61bf8faca13f0af41ce509d891a3bf2830c1c90a92418284dc4af09e6132a848c4af212142662ad901f2127163c3e28802a12313cc80f84cb0f322002844c2e1077d4216107831ca0fb1b04359507b8a921aca83ac54909ad40b6338902ca0d712f429e411581da058a087c115002a043a834c2c30735419e25b84d6851b0b141465065879a101a830c5ad0b4e0efc7e283ba87f7187434f43f387e600641fd505d878e0fd282dc6610bc941662ab858ea0a710dc149504f85f20d82297c5610a5d413625790478f2e132281ac37b069d3fee2a386710b6a10dc29d8ffb0c4d40ce31b86b6a04b1a3c19e500d8ab613f42c74ffb8c6e154435b4fef85da0df41934feb86d61aca7e8c3eb0bc93f362e180269f631d947a3cf571e713c4e347812b06793ace1358f369cf7154429e4e5189ee3ec2724c5b50c4d38b61b9835c9c4b151c21b853a9c3f1a3c09584f09c2b155c2954e0585860e626fac7c10f861e5c3f584cb0c8e1a626f5c1b50b2536ce6d9830e9bbf16e42db80269b67192434c4dab896e14ea6d2c6690d65368e0d285a69b3b0da43594d93a05e0e926c5c2170639360e80087169aff09ac3144d638b6a17826aec26b06b5353e17783509a830b841dc4d3d80da01ac695c1b102e5349e3f586989a2f12c42964d0780e211dc3c34cf580e6034c05c4ceb8a8e1502665c0430121201e0ca80e120e11dae37d86e68de316ec31346cb806e02422d5c573097a14ea2d2c19701e6058a29ac5350e5d129e2d586a90b490ece0408f4703750a4e25e85430ad214ea13dc0ed031e058a07dc3c509da09ea04dc16302ce03ec29d400384ee362a000ce510002000c04d84a7018a032405e8deb1d2204ec6a983b3202e00fc14a829303a23f043358598894f345c04d80bb0002098e09d80988137098c04d84a7000117ee2e186f0894f3c4c6f5445f804603bc078840d05b317ec300866484c7370400180df1c6e000409d82631a9e000c0008e3704c6117c0bc8191032a39ec15681df009e01bc1a390931d2a0b646c9445f81be117a131c2ad03be0ebc131445f82760732131c2631cf50ece1d980df202e00fc14980911f82153433580a285b3039c16c43ab8166073204dcd170006000409d809a87270af417442d98abe0b62131c3470ed63fba130c3d1079e1992100c06f055e0d1c7e8409b81b6026601c8066800339440008099017a354c0008099018a026c71b8003040237ac15e83af0326405c1c982950526385436d802d1c920172100c0010132031471b809b1bd6077c80b827504be1cec8058d11063e1b7c8498e7a81470ed41d986b2813337040008e370006098c04c8d170d9602ec05140cd896a135a04ccd17007e))) (q (q (ReplayFast.packedGroup 6 0x18228c1d1830d71479e2b091e6a5cb15848ca52e38c124b862458404a4f312cc93c52df8c361a7a89fc61b227d1eb630d87aca5bb1ddc1d452db8506497a8e9c027060a474a833c54520cd49ee93d8312a5b306c42c752d7835605c2615c55718554b560d48d2aa5a71a342df8664a5a315842ab8c36a59f0fb423552cd89261632965c2ff22a94b262b08c32a58f19841ad52c58a8a12dc26b83c72587011c1fb52c18b7208242f04bfb8ce219cc5fd52bf8d16199295ec2ff071e0d6a716cf9d02aa38b295dc66705fe1a2433246d38da61a5a787c37d1e1d4ae602483f8a54708d495152b7836234aa95ac6870cc93f560b28fd506bd446688c84cea567156c35b52b18d120cea7cac3731f294abe14183a2a55b1a3419f52ab8a721992942d2851da1447e88c911ea52319cc94840978082025a954c1c90b4d45961e99164a54f13dc2848c32a54b0d9417f838506b94a8e34691e8a5430104048529f88f21b1a94ec50924894a6e23d85a2a48b446c9224d2b86fa48f21d3c71f0efa06c41b48f3706b605541b98d2b074e01ec166829c9f333e6434a5299a23649f294bc2590d960a8294ac15520d54a4e26281610a794a463068696a51f3e44266528d85fe42ba7eac1651fa94a2e17f839106b54a2679b928786b606640b2528585da4082941cf39061e0bb45575281836206a44a3527f85c20942912c36d244926c60ac89b0a4fb48dc34c527b9f321a6a93cc5610a4d49de3098a6ca4eb184c4d9520da41a26a2939d273178614644a352738a26145c48c5271816a0e6a937c6470d75422e03c84d7078e422a615c55b185549b63b28d278ce2349a935c36d20f949a6076810aa4cf09ec2d3526586ea4312931c37d218949860cc8398a4bf0bb418850bf8cce42fa92ec4bf004d41168228698a4b719f41be86b8a4b3200c35b52579eee3c427b0c37b20563d8478852559e72494e7cc902a87ab0f541e385dea433486440052518a1214345e2524f9eea49367bc86b8a4970f5c2ef5249867a491e0cb80f302c9491634c92438fd248063a787972401490632684caa47f0384254523d8ea23dd291dc1b102ed179e30e85e68513095c1448254a40b142c902523989fa144c5d35237a3361fa291ac027060e48ce2608664a463155c8d5522f8c2646aa728c4af1ca1437686e8d1a8f7f3d8c3df522d8a12133a915cf5302a541f6333907c895712ac34d52299a9e3ddc80e52278ff61a6259dc37b16753d361ee8f4ca44b0b841505223822e1382910c6190bc1394633a8e50a43f0bb47cd8ed0a43b0fbc90dc21f0bc948663f5902aa42f063c05c52159eae3dd2909c2130bc948461bd90028bcf084c2f34bcf8a0e14245e7520f84261782906c1ab1211482e0d88170a41306c45ca52078a0e14242798bb6a40b141c2798914a4070b8c15052019f22132a8ffc6710cee28fa8fec5070a1229ba8aec51722b93eb633e8fac876702fc1d94201830a08021e0c0c5078147ee25e8e1ea2db01ac8b6445f8916117a8d9c031236545262a39148a2ab19ac8aa4bd18c1a2f4286cc0e321b142ce07390b28a5f12cc297425d855e097285dc46f217547360cd91cca3f3066c8de51298a9644a28b0c19122c141be0ce906ea1830b2486051f786fa3e1a8fac0d701211f4e05e87d2a3cb0be48f2513986de44e28f9c6bf21e914d60cd85348e6f0b0439b51f1808208828f7c06d00de353a8f6c48d23d70b1405c46d58daa3b628f4c2ff0675479e33d86b6a3cb0d9c1ad51e385f20d9c1ae51e184ee0b5a115c1a10af9077e0ef822aa3bf011408948bb917622e428688c098f719fc33a867b18f53b8607180df094d2f2e5e790cd1795015e015805689cf139c77051dd8e02047a365c0d10d95476e01c80eb029a04328ecc4b70a79475e0cd8114a3ab030c23987eca3a719941e591d18b7e009a8e7c3c51dd942ee1e1844308551fde2f9917480af02f485d80568783060c09e83c10fed34b60c880d31a59473624285370af9416e1b7905aa397170421a8626a393078411c51c784d60a628e2c043011d470e01e80668e53073c8a881cc84071bac3948202a38312c42644f979f2e1ada8dfc72d044946f629b8164a37705f40658fdaa37319a48a851b78a8e119a6f1c17d018a378a6e5cdcb0e4946d634783429bc704f46f18056a3670a0404246d18ace1ef438244998da212628d8c1db044946be33a86988fcb077c3f24ff3855a3fca878c68f21e146b612d8ecc9a1f00ac68751ab8ff640aa8d4c2810d8d469e09f817d0379469633b91a39ffa3dd2892d1251e7146863f4919f8e9e3dd28cec5b30bc1466e3a783129f7700ac7dd51998d361b547a651978c9a192426f51958ce21ada8c9c4370c4d46461bd8f9ca1cf060c873518f8e9e0c328c6c81f0d35462e3a88f38a3131a2489e4f0f85da3c3a722ce450619461e1b9834299e7346c09f8cf28ff31aec3fc8802a30b0df47c39183874646063be8804a2ff1d3c187505b843a3d6e82d831c9eab12bc84d8f5b1ea93e060c181851f0145f632f866303e545ee0ed82b5044d45e601b80d100cd1e063c0878aa2ef3c8420351758916101a8b9c5bb0c5d41be163906ea2e3116c8b7c3c7087d45b615580c10de5418e0c682b720c545ae0c180e7024145a6026818b0ded459e069808ea2cb0f543325163814a) (ReplayFast.packedGroup 6 0xdbc35953f3808e0fd29f8c06501714fbe7d093ed9eb23ce26c9cd930d2d3dae25884cb1ed63e829f5c2bf21c14c9e993939a8ff71fec8a553e98aae3e1a9f3c07300f211a29f2c07500f215029f1d0651de6118a9f0c12d27bf4e7c27853dd825a0cfa9c4d37b27114f6e091833ea7b304ac70f866320494f5e1f585dea7ab1a3411a92e28127034404953d38b6e0fa42ef53d18b720824116830103e54f3e330865906794f3611681f2a7970cfc19e82310731180e3018664a79315442d348ed86f623b25afc1a107312b1e5638b5ea78f16e410685e0a78b011c0884c1ba5a2306c625539da73a2e6258dcf6116354c7617f933c98f71a3c98e4c3f98f630fa9e1c2f7215d49361bd924d20394f062b4906aa77f38746ad827d1ca94ef61f5846aa77715a42d353b98c921aea9dbc2771e2148ce34592329d1f01d403b83608d6b39e474586b51d1d2cc603c8b30a76b06841ae49f186fa0dec4f853b386f60d329d8d37b22a54ebe1ba8a3ea61f196c98753ad98121c3a8a9c4bd22a50ae615c82bf0c514eae15c82728947029c2514197832e04ca9d4c0490bbd4e9e0cb80f302612cc61e3802696374e3458d850d16614e36284938ca74b02dc13943d387a610fa56ec33f067606740994ac795ba144c56347518ea20c329d1c7630fba148c1a653a1a40e15029cfc489080d3fbe33e8feea73b2d641ba8b04a7370dec1d2539985ee454a1a0c34106714e5e73f8ea79d461ad4753539581ce46ea564d25f1a9a3fba563cac71592142456646d78ce21b5c7c753938d1a4dec3324b13a6fa2c4a9c8c2bb0c114e3e1bd8aa6a5f70f149c34dfba5f637ea9c6c513162d4e2e19f80f781ee19929c4c68f24654e1e17d82fd004d4dee180937aa70b28545138507143d4e0e0cf8152a70302d4203537b8606009a76fcedf1226145c5d44edf8a22142448b4e618ce23b7a6edce611d7a0d1c6ed4f978ce23e5a990c64709912c4e589837f158548e673e858b1bcd30be24985929837156c6174c19983648e49908c18869f0dec35d9037069d47f634784c1060619925ebc55124312ebe5eb937b175d2d8e095833880af346c02b8d5696bf47f45714a6b94d62d8c5ba8507170d29ae535850d0a122d7a5ebcbd71852141c636537b8a1a14245e45319a4b64dec35c4b198a1a2c6249ece7f1cce0e846f7493386f60d2a481c375120524c6498893d0ac224ca902d205263124ee4a2855312754dfe584837f15714df61be937b86f62aca9bccb7f0aae2e1a9bbc75d10014dd607780f10cc9075605580b503a94dce181833aa6e340741bd9256a6df44848154c3f8ce630fa90cd21923293f2e1c38fca975b2a142808a6c941b141449544f9975a4dbc28784f9176d2336466850d0a222322466ca0d0a322332492c50d0a322492507d371141e146446753718a0214144644c098d1618225d6cc09125a140c5d6536f923a13d449c536d8ce24dae33a8c42a6d319c433b8b02a6cf183454d53658d7e42929b1c0a9014e0e6a9b0c067049d4d7e116833ea6bb0f14204535b84ae434412853598c1e31da270c67b09c14d5e3618feaa6ab15448fb5353a67e0c729a8c37d07454d3e062805aa69b28bc0fe8a9ea697460435c478f8f121e3a861c67b0ac212cc86186b6a693127c24e80b89867251c2828c32a68f13f428b8934980b13f46024a718c6229c29a2c68b0cca47462de91d0a6874b4c01344e18f3e3b6c259856109c21aec08b9186a683409c2704e2d8fd21f9c3d78edb1c5a14a2913c671244d349e80f8d2710014cfe1038215004d4cf63478fa4a67712fc85750298aae44148148f86a6733d8c7c4533785561b1a99ad11709994cce1ef83dd17452e7e1ef83dd173d4cc637a87b90acd39161768e44a65f19ec259856121861aea5f2c56117c9424e84986baa1d3154c0da84ff21d23b22996c5570ab630b2995d1f71ef2497a498c5570ab624c2994cf85264f428c18747078e9e1c1a992c5530b1d15f627884890af94c6698c8ba709fe244a98dd31b176613e448b5323815615fa76fcedf0d314c8628a8bac894702d4251531f9db644b298ec4bf0cc94c6e27a850f12654c6627d851512494c5e36084f30a0e4c5687a8bb4a627124c5d5506986c241a41ae531185720d6a987c4bd25c5163624785510b194c3628892448bc716cc2f1530b85da0c9a984c1b5075146d609591b4a60f005c01283f4a15b19a42d990aca20b12c48824c1b983648e2981c5090a1a144448b4c1b8a16143c5e34baf9836144c5d751fd95ea141c5664b7184462a061768677064929be36f8efa94d74c0c5b84a6794ce29bc54985071501299e53591fd0a26299a535ca6b0a1a29f2981c51316b52b7656e850d159148e64a6891d0a0e24b2903c4850afd3b5676a920724724c0a982d2f706b53b569838ed526093d562ad8f54a60f300c60c850117514c165e384f5186d4c0e60484fb17594c062dc82090bc94bfe1ae835f00ee4bda97ec07500ee0d7a97dc51709fa144c48a4dfb9bf6141428c8bb29bf7245c28089329bef37dc75c858b1bf537de2c385851bed4be66fc8eb70b123aea97bc305060e009a97ac46901ae12a2979c2eb25e319c489352ef8cd20c142dc86649fcf01347f34f919f2214a2976c4930a261632975c2490bc94ba630b86a2a5cf1a3411a85b30c32)) (q (ReplayFast.packedGroup 6 0x463c32585d6998303240638cc0a0db41b430454a1891a189a470c6771ffa497a22bc45701ae2382a4fc26b2141527666d949b80922b62a4cc417083a335aa4bc1db292b0a9c113549398ba52463188beca91f1174665548d8472093a96ec0c925b9522e35686a729130704a43c5710b4d521635686a7038206842d354838cee364a5e7c66d0cce19ac5338669270a07f460f8bcf18bd2b66334866b1b6d253e3288655032a0644278493b8c622b62498c9311276253aa40c68d068551fe2dd8628a8fb38fc6cd83211d0551ee0c79072a8f34dd401354778cd60cec19f819d27164554099547599d651ce8eb853a9ce7005c7395471818e4142a37c0d9039d51b62a683eb09ad4e269c48026a7d712349f5546b8d121a7aa34c48d090a1bc29dac19b2769519e2a3853aa8cb0bc418754638096031c15286f4a683155c8ca47818cf64d0435d43e3878610b43c083e2812700dc0495461896a387aa2ec54928a7011c26b4f5d9e9612bc7ae545186fe0bd41a552aba5560d8279ec28101823cf28d3c0ed01e214f26e7c17b030205fc6e75181856608a28acc0bd00b5402623e840a8ec33b341ba87609a2708d41284cf9a302450a59dd1590b451d265bc8b3b1885080e0188281040646ca043c7270e9101f605f808719f201f4679ccf3028604f46cb4cf199e2050c09e8d9099e333c409f8d129fd7007c1fb4f53805602026bcc0e7023934d62da8d3480fb01f46bc88be9b974dd40854d79834a02fc67c808702a535ce320826d0c5133e60d28cf89a6b0ae48414cf98d86152407d85a699df43ac139491183320d5c04d48f18a42059203ec6c30a9219ac8ab807c919309e415282d280fb19ac2a486c328ba01f405f8087034a169c269839f0b0623c41b580fb23ae11fc023816d00f606940a9810b01de33eca298023119210844888f271af1244601580bf1b96469a478c5490d8619ac35948c99192340c09e8d7691c311ec25248099b9606f228fc17f1ae501f62a486c3034a169c02380bf010e0e7c2c1866b22ae475c7f5807d02da04ec08580eb1192402203ec07d0d86152405f808702da06942d3866b22ae475c7f5915128ba0e7c2c184c70a3e246437087270f5206f40bc817f02fa514428d84d91b7e152436185a709a6011c335880901fe054c7a9832f066e34d41e58fcd0cc92026404891111fa23849a490fd071623c228fc6c30a9202fc043816d034a169c335915723ae33ea03ec6c30a9202fc04381a50b4e19ac8ab91d71fd645441cf8583098e01f48eb816d00f60694a29813b017e147c3d486e119f62466015805880fb011c0b680bf02160084075900900fa23260a1813f19dd01f626389111192238428f83eb00fa1ea4a2489190dc207f402c8cf8a01302fc6818d77005605f409e90090379517e05380b509492446488807f119151760d286c327f51c8e00a8722a0c30bd41a64d7193de3ce44ff4d3b8336058a69ac0b11ee61602043c1a50d86152404380dd0b59341e037806d1a751c8e01183f68e43009401183090795021e0d286c30a9251742d3808700ea41841b291d6810f152436181a528ba04ec39085ad029a341c69a85490d860694a2e813b073e160c6b8817b037a1c8c37485ad0b4e05b46e4844107d6021c31989dc9ae30694361854928ba053409d87211ae1341e22e86ca8e4306940be839f0b0606f439287211fba341a6e4c47f0949341e2a486c30b5a134c2d3847f28be0efc1db8365034244048eb90711e320a8c6838dc188aa1292683c04d0a82160426c811d01ce37046838dc8a8bf11fc16f84a507ca440405c85711dd9517677885aca8b71afc2d652f99bee4be20cbc0f3032d516601c8f408f9f00e4088473589060f3420646158bd645ec39a87cf0c290ca6026804f0651515e8bc824ea8ab10dc675529b81d604d22b5c56b253614eaa29cd571bde51460b691d71b89513e0958152a89b0b248e4544b88024dec99e544980920882a23c6bf0d39511634386a28237085ca22831d0d56046c2f054458cc21782693c4fd1a4d510e17c8664a88303f4013543f8cc6197427853c38cda4f0aa1ec4a9086211a2a1dc25b1e2150e60df9437871a0edaa1ac36b001550ce17091c6a44316d49105431842e002aa17c43d0a7550b60248b30a8571afc34f540189ee50047c74ac98cfa2b22a14c5251b61125e067849680230f0c01a80109f9f064c7e746ef80961bbaa13c5f90af541c606e81a120e1509603b82c101711cce20b844b0e6507c613981f10c4d508e07991f8a843035c23d84570122006421f541f8b6a483aa0ec5b50c515036a068776a3b315148ec509b9c760c8473f47fd9e72445c84d45cd8b9a1ff2a0dc5bb1afd3d7e33d8f5f203d343e05e8d0ea833467c3ff54179ef23ce2a0ad1f7282746049cd541186ea502aa07c4270c4d50363b1940aa0830564820540b85de0d32a04c517224d40268048058a80f055480c54058a9a135aa01c6610cb20cfa87bd0f70d29500682687e89abb0da46ae53ff84d647929fecd7f04d64b1a8e3c369238d46ce06091b2a783150c9e0516181d64582869c02521a538c606b8e308abf01342af474b809a1d2a7c0c17b1f0141863619060a5bb104c0178058a1cf01b487350ef850a43bc96e53fb8a9216b29fcc0471e9204329fbc1a91ed542161b79084a7eb) (q (ReplayFast.packedGroup 6 0x12a2601c34102612e9e21b9475098a0434023803f229124963168627122b0b143214913922614044924913922614142888ba69227244c27b8914924f481498d8ba9124e140c601501180de404291cd2391cfd29be2d18a6f0b4d52f6a5e82608e0f0464383558b84e207caac4c61d2311561e1279585858e08e2ac1c36b2afd56060ac81a906ea3e846c19060aaff0c7432e8f6caafb0564830557b8aae3e0aabcc4b509ae55de0238dba9eff3dfc1925575838a5582ab9c4bd1c49426627990988c8b16bc322912d0c5155c6a84956f8cbe51520a3c04d0096051aab6c5171f1d44868908f8eaad7201435d55698a263e3aab3d5010c11559627e91aeaac717ec3165333a6662eac1ed8bdeaac30b9c1df50f7895e19d487b555f827a04fc676555d896e556e21b9474aa0f16d4a849303229201041479506aab33e747d4c7ff0ec61ebc7d4555782c605a40cd853a885b11dc216555584c21012aa9c017004204321d5c0a9075555460238f28aa9f034c04a5321a6421a62aa6c6c322ad2d961ba837f16c9552e83284e90b761992aa4c22d26794976078925c81ef03dc19c4fab838a3eaaaa3c23107162d8aaa2c12b0d1e08d47d28ee5067e2d8c32b8661071a10042be93930392018c0a9528986d209aca5b9288a6870bdc9e19342aa874dec25a866b0c064cf2617c1ab185d51cea399094a3eb00fc8fa554181a654fe01f80908e0f05143838f74aa7b0984204553b8cda4e1c3324fa58d1608d47d28b6302564c7433186570cc213c477584890342100405c9393057a018c022824e8f7f163c3df8526a2e318b414f848722e154e660d8c6c97972f2c9ac86130c2231ba9acd35918e154de0128273058a472aa9ac26b06d20a7aa99c4b509724f527bcd25f1ef2496aa98c045286954be17b8f12a2b706a48ad54898d561ac4a44552d85ee4cf21a3ce831caa0d1c6e3552b8ce2315aa94c36f041e002a811c36b05ee50d481183b8aa4f008c00c810aa1bf01e424290deaa4b2fa43188c4c9887154c621552398924cb462b552186ca0eeaa8fd51f2a3a1a3c81284f105fe0c0c0cd816aaa3f547c19e868d0e69547e17f830302d1547632d866306794ac62dd85b50c3d35ee36091892562090c1dc47e5855a1f92679ccf31af5546e1769126aa3312d4a3655179f3e133a9fac66d27e954567bc8f86aa270c9c26e8f868daf0dfc17a81190a0a1b5aa88c1a10afd543e135862caa1b45241f2950b804e170c1389509886e18b2a83c08f01ae3d42a82c6a908c63fc42345503831e240aa80c6610cb20cea5e8c2132441240e076816491db23b4481837d06fe23ea5e5cbcb17a22f4aa7fc643090e18b2a7ec4310de11d0601784130e8153ee1e28026a9f340548a884a8a9ef02e400f8406a60716d42f251c98be615ec3fb861f21630f442f2504b878a1fda80ac4a50a9612a27d8c0e31f61089619082248c0717fc30386648bfb17f43014fb1857e40527b5c0c50286016279dc32123ba460276fc46f085b0f0c21640f784820eda07ac0f501ed003e2dd9392801b0034007811d0e02089a610c17f05521e1a60cc2611dd92afe1e590b08e83032402d425f8562097c3a0863c8fcb01bc3f242299e7608a23a1c2770e8517c67d8940a82b745ac825815a8bdb17c42f6492198323b7c98185190a26249a46ac31d008a0432465c8cb11aa18d44904a0193c230845a98f6b18a1232e3198631119527ee28885171825243e48789fb0c6627f657e8b9106ea2d4a4fdc63313e727c455f837f161d27c61be837b155d243e48789f313fa0dfc505490f93e227ec1ba8a00920723b4481890e91f3472412c48ed91da23e26bdcdef1a0a05046bd539d96264e72586ced115f92af655e837f16193cde1b48f36943318c450c54f5a6f64092a79c12f229d00467958010a9e3032c00154ef832204ca3a5c06f0e953fd637e8ff504b943fe05e90fea9db00fc08954eb808e044a24dc0c9083a126c82f8058a9d30abc3c654e780862b6279bcf3703320d6aa72c1c1094d23be0e085a691db23b447754e38cca0d4c3164aad86f60df455654e181f2058aa6fc0dd01314e3e1be938ea9bb2b9459c837516ed536e0b683b2a9b306c47d052998a1a4a62a6bc4b5257d391633b8e44914b52d445254d5846a095aa66c217244122a625784f709950d8e03c807700ea0d7c1b186b10cc61502452d141114a22a4a66510d80e601dc88654d38a9a0fac9f348a98c1a22a267cccf923ed534603c807308cd533645680b1003e182ca6694450819533e03980770d560a7a3a5c2af0e955336342860b0d45532e1b28e8e9ecf3d9c296517380f201dc8b9532785de4c9aa64c6890d45531e17f8e8ea98b01dc03a82ff1e6d530e05780a505d1530603c80770c5906ee0b681ba9a830db46a0504f80ee01d41b3904ea97f41947798466a97b0094011830899d7008c2618ceb1a7614eaa5dc36905160af41b08199017152e6013816125fd52de2da802304d60c1c6bf8f1d1e6e121c0b0843ea96b01dc03c8f1ca4370fc490d54b384d60da48e394b1853e52be06a809086b30d6433254ad86de083c14c534b86f64d2c9cd54ab85e60c3aa06c37b281a4e6aa54c6ad0d4e16b237fc4870dfd410e82187d2a94f0364868549d88265272a52c2350c3d528e9b38a96a31f064c81247cb8f96) (ReplayFast.packedGroup 6 0x34ac57f8b2692df1ac481b8b4916ae266c95b8a4e8d7b0fec1b4836d0d6207941b7896f172e1af41bf8a57130e1544a8a8f388d7b0da435886bd17a210bc219840692df0da435883fb12de261c2a88ab70ad229cc6354ab7a82e47da539c6b106d20fec1ba896f130e15445398aaba83247da539c9e7146f06c491e4987897a2e424b7c3fb06ea1ac41b481e506de261c51b8a7912de29cc0d88551228641ac3bb81552a3928de1b4836f03ca0fec4c386b1097a10cc51b85511553573c29d4a37954256bc4bd49878d6229d481b8a9087f70dbc51d836d06d20dbc0f287df0d7a2b4c355898715564a741fd8ab2930f0db41b4836f03ca1f7c35e8ad30d56261c572929d07f62c124c3c36d15820db41b4836f03ca2b4c4c384bd06f60bbc187874d20020d340aa9454930f2b6c55b8a37130e27f45544ad38d621aac8d38adb156e28dc5548ad30ad2169c0d29326a34f1ac4579903788663fa614985692b9d1af60f2836f06d20db435886bc965b270453c8b2d15b60bb41ba830f0e9a1d3c800877728220e940aa81b127822fc2539d1f72b5e1ffc5398763280e4f0257fc1a527751af635e8b9717fe2c0c25e905328aa31ac4f38b57154205540d894111b0605c235ec4bd0d7a2c445b58ac106fe515471281550aa2406481b8f868d7b12f435e855120d614ec0aa85a509e23c54337868b0d0e2bfc1be91a70e9a3fa28d3cedb20021ae48d3863723262ca257fcaf9156228ec57f95bf16011af635e87ff0e9e1d8c9048fe9886e49d2381cfe90e0549d656b8f7514e9482625e8541052605548d38a4f1562266c95b8b48a34f2d1c93a46bda3ee2b5c558837b0d761af421b86790c6e1bc457f47df86d21f7c25e86b128ea10dc3ef4b33a7e2093a3efc7df06d21ac496284bd28e52cae53b89bf16562db45f789fd18011f7e358906707d22ccc3ef93c704d2412ca0e4b338d620dbcadd91a70b6a13ac1b786af2436372a3efc4bd27ca566a0f2cb3303ca507a2ecc94b121606c445f44c998d248244f241e5897a0da435894731666132422086af09ae0fc42ec83e90fbe4dd40f28664ab9f12f483585a50fc11f7e1b486b1097a51cc357865d0fbd15ae765823905925072264cb3309921aac1fdc68707f513261b484c92b9e15ac59a8b550a1a2c7aae7c36f153e3fce53f850d14d915ae264844106da1ac4355856b13ca2e5463e9327034a06c49dd8c688ad712f41b686b10d563fcc28495cf0ad64942ae7c5510ad22e1463595cda82e46427f9c4bd0d621aac5d58513182e15a42b5c56b2b211326599844106d213247f98c25166a0a343059255184d3fce26483691fe649145aa4ff3899257347f98bd2ab9b491426455cb87ae545a966d117062113261b78a9f06de132453f529586f6489a93ad01914751326599836f0b6a11041b4836d0d620a34305869b0fd21f9c3f887630f2e3b6c3e282130bca0f5c264864d14c2293c5509275252a4eca93ac5510ad249d4966858f14aa06c44b65275949629748c88a94851b16d42f0905d0519499e7be84cea3f72a5c60e924518e13fce1ec951693fb06c499349f393e627f2599c6ab06de18c45998fa70ad22a5c60e8c5d253a43d46384fa7897a1ac41b48b91a0d614ec2d284f1079a120c7974b338d561ac41b48e7b097a135c3188b911f4e15445994fa78d620db41b4836f0d5639ec62e84bd20d6469c2d2811504f656ec8fd8efb033227cc97c4e7ba78215a49334b918c6231ca5a9c1551cf52d1e1bd940a966718c41b7836906da2ccc62e89dd06de0db45c68a9706d206c49938b4e966718c45c88b5313c2318454c81b11e721d5438e87c51f4e05da526ca4d16662d1c94e8b5083cb19841fb8b3103ca07bc2f087f70c511c0693a89dc869741841a58d790e023fca927c37f249d555eaab8540ab9303e40b455c78966158426f55c598363162acdc0ff020a009a0ddc17b037555b62a4959aa9af06d4ab6422585660892959c67b256533ae33594d6886710cc67548c981822322a31c06f28c515ae2a1856a892f11cc24b530f8cbe4c3aa9ec6532a7948160719204ab2f1b0cacb55c381c63482a2cc14d28b135ce2df8d72923302f448c5159805645627e7c2bd1f9d30fe3498c3e9b5715146d54d0780d6341aa2ec4b528b9046e30e811aa91f035ca4750d3803e434a9c5c30327154c3e261930ea73319b49cc4c3f8ce230fa27cc91309f14b4e18092d297632ec45e0855b1775570638791cf08cd56fe3069254a3d7189c316848b23d523e647c82569f1b01147c641bb817e06eaadec2bb21c156ee085810f008e419a6bcc1831af156e60df83b6ab6f11d4221858921761e3c3eb4f5384f23d4aadac045021556ce02183c708b60fda6e0c47b1b8146a606091a8aa7b1964330953cab071b04ac144ab8a2e12ac7c1556da73640bcab647f98ab61fe2ad8c75d064954763b19060a44712b4911951cab5f06c467c55ad8c3a1a8aad5c0eb026556a610995a79fa2197ca3655a5846a0ce2ad1c6691dcd56862a58d9cab3f186c34e559d8a92168aacdd461096a566653790748dab1b5445455978a924aa2acac1a91db2564e817939aa4b305641bd95588f4b19ec25784df0f4a4962ac8cb3b094a168aac7d5851d960d6aac6cc5702b2279a98dcc5902b227a27ddc06b009602f47dd52058902))))) (q (q (q (ReplayFast.packedGroup 6 0x160c26c836f1e2a00dc0de82dd08fa02e4009801b022506f673a8e7104ba3642043c15b0d561ac400888ef0b4e2cec0aa858306d20db404382971e2a06f423e8037229a0e641638000852f04ac1ca41bd9b2e136409d81831af21c143de81bd1d4509760c386d0810f056c35886ab0022169c09d858303ca13641b68275010e5084148829709d606142b387b70e76097472f86d11b191cee7148d850da3149423a86d11af1097609d84d903ba097439d8fdd1af2365a3dbce5b1c4e36840ee8ff51af1159e26c814f1d260aa40c28d1b0096031c751806d0a4a11d499844eb9d763ad472c81870a4a11d42b387b70f723f74a318d791a463c6c6cf4087810e39fa0dec52508ea159a043c15b0d561ac400885a7027613646ab80c127b2021c0de86df1b2d06f615490e708ea3a8a043c1bd010e3a4a1d5c2050422009a043c15b00221abc27780870cc2552a043c6ab0d6223bc59d8086837b1aac0ad86b1002223bc59d8f15010f3a4c01bcfdf079a099431486411de500461d58d5702b6015c2cd8def0ade15c42c181e506de0da41b6827500e650841488297052a523c06b84eb006e02e4a7682a302f604ec26c802301ca04940778983072a24f40438d91009a0042043c0cb05a6021c0de44eb82a60494a76401180da393c7088e711cde36440ee80111af10b664e082d9135d0eae2cd805702b6160c09d84d909d60eaa4c1c68f1fa653d2275c36f027609d40928def02da05ec1d980290225015e0ad813b06d21aac13a956d134a475c2cd948f09d605346e28def1aae05b402b44eb8d5655b48eb8dc5134a523c2758d568fab02bc1cc44eb8d5655b42cd813b0b0613641d5cd971af23f7439281bb1bdd0b661bf898282b7079426c836f06d20db435886af0d5609d44e8945d134a042ca9380210036039407580ef01da056c6bb82d91dde3bc4a47899d1baa340c69f87d51b5d0b6602689a528ba12d42d185ad1bae15c42b783ab228e33d41cc90e10176036469f8dcd1b7a340c15481890056263c6ea916f088247546ee82d9080d056e13a836f03ca056c4e884eb0d561ac4a2e810b01d626742d1856f2a4e03bc20389e18b7633aa4cecef5165513aea2e810b01de03ac072801b134a12d426c86b10d5e1aac2d385ad0ae23bbc778948f09d63be49ba82d90b6636ec2209349054627846c08e031a12350c0268183133a44ea4f0c06d02da05ec69c8d671ada33b4aaf8477018a3f6a4e8c36f021d269625a90748fab1f5437e86e9089a1f4a4cec6af08ee382c16c8ef8931f114423787ec8d3b05c438d87171eae3d8c7c8415b86de0da41b6815b12fe25a44b5869d23e625f234ec6b10d562c9a1e0cb3b20ed056e0f2836f06d20db435886af0d5627444f0855102b60dcc1e0922721ea26721e0c6b10d5627841b683690d5e0dbc0f289d10aa20f0494a86ab21ea27921e0c6b10d5627842b8836d06d207940ad8eeb039a16b41cc82cb1c0a269425a90751dde18aa0adc36903ca27842b881670ade154435586af0d620db41b789d1117e160c34e85ad021e12d483a945d1de2042c00d80eb01de056c79c874d0eae1d3c76d90010fe61ddc7c783c1135a1a1ca238b6726e90f061bd91f7168e4e6c69183c11b3d056e26c898f15fe37e46d7815b1b012bfe57f8d23027a367a57fc3a106fa33c44c090830d1e0aec1a1469d86d207944f086ab0d5e1ac41b6836f13a2043c2b784b520ea517408580ef096a069435786ab09d619945b3869d13360bbc99392f11359278635586af0d620dbc2d18b3b0b4e1ca40c88b2b021d26964d28aff1345056e1be815a93a327444cf82ef165a15bc57f89c9096a41d4a2e810b061e03bc3ab87f3167219945b3869d13d23b4434d9127131a19cc4f190ad136a184c4f04b678bde15ea59cc66f0d0e1a644f44b2d8b462cec2d381cd03222bfc4e48b2b896a3bec83a4b2793264a54592c1a5279125664ac8b5927ee316258dc3a50eee1de43a787eb1b652bfe7cf9112956f4ebc5294aa99482406451a4a7788f20aac0c081ad0d8d29ae0f591b494cf4ee49d9476b8ed6021252bc37520c129360c48f3a948b49dc54f49c186f60dd44c649a79342141c4d3499983624e6a3efc66127950fee25e8aa8851b06a499341e587f612f4358836d06d21f7c7d38ab7212a419414685f30c160dbc2a8856915fe0bac35590f503ca1abca2a947f04b626644e08a57148a29da4ccca6b14ce2ebc58d8bef17c2141c5d2428d87f612f41b683690fbe3e9c55b86ab21ea0dbc2b4855103ca5154146899917ba2e845268bf517d62fdc5b48507252926664cc8bed17be14245fe4affa0ca1abc569c5bb22a52ade2ba868f0d5e53848a982610b764e7a547c2ef25e129e61ee951694ef2fd45f789bf17c22db45d283dd24ce4b62522d2f114ed27062b48b2b151e270453c8a44938315a42a88ab70b662fec34c87e70fe23b6c3e2919117e24b644e04ab78aa212f48fe91532aae0bac82e860b14ae3e6c34d4a79a48a2c9253bcbf1253a2f8a52bca57148a29e453b837b0ff52a3e5b3924514ad297e9368b4692ef2a3c4bb81b114bd29ce3578603068526669998a7517be545c5944993ab263e3a4c3c5b50c3a483a4b7cb39253a2d6235ec1b5035226621fdc1e506de0da41b686b10d560fec35e8b1112de2cb45228993256e) (ReplayFast.packedGroup 6 0x169c47685510a5214ac2588427089a537456d945d134a03fc31683e51f9913ae3b387690f6620149378528838f15c4a7941678d56071c0b389a52ada0f142b78407038e059c4d283c501fe517425a836929120db435792d3004e02bc1cc823516c50f061d2902f2055059e1b68369038e52241b784eb06de07940b3873b034a0f044f3473b86da0da40e3948906de1ee4275c73b060613aa3dcc16702b61ee435590f50aa207941b781a511870dec99383a50eee1dd438c8edb1f3a159a3dcc369038e5224095836d287e13aa2b3ca8b1f4225f21e0caa105de0c3c3aa871d11f5071e0b3815b002207941b7836d0d621aac43189050782071c2a885671186272428889e88acf159c4a2892f0f7223aa2b3c1a90ace144462c93ef1545159e541856718210f060b3815b06de0db40f2801110c6241435886ab11d215440e3c5a7078204bc0e348e986f624b4474898f0a2224244b848e9951625f447481a9120d24b6ae68983125a23044a1815909623da45a34983ab9a2672482c68f096a517408580eb09e2154448289832b9a25544ced327035227924c1c37b130623a44c7c8b30da2238a4c1c97b12130dec0d489071516504c7ce490786f605647d087171db640045334905a8ba042c18180eb15421a3c4d284b50d621aac79c874d0eaa400438e8905118625140ac8fa1281606941b985ad14e63be2482cf3913ce1d5438e81a911f73e8462b48b78036042a431c6ab21e91f7e087945d0215059e1b4884f02cd1f1e011801902251ef66ef8856852f2ca43188b4e82cf1ac435581670ae204bc2d381c7a87e463a0b3c1670d1e0dbc1b4836d038e5174a93810b26f603ac9e541c793a2059e1b7836906da522409581c702ce13ac181943f0e7615bc14b473ba89e00e408941c78d621aac0e385ad01ba513a275cf13267a0b1c1cc416782561a3ca2e89a50fbe215a0adc36d06d2056c27581670f7a1aac35881e523e62694a2e82750e760c3c3a6875720021fcc3e388fb135a2dfc43188b691f70c3c3ab87f30eaa1c743a68f63205626bc5c08fa102b206942d385510a52191c7fc47c7962a40ac50447bd85d60bb4177915515491cee1b6836923e609d439d8a090f7a2c3c3098b068e7722941b6836903ca056c8f984eb02ce2694a2e8f390e9a400439d87c716fe22de5cc815928162c4c42bd155078a4dea3e3c36d06d2079400891f309d6059c39d8f390e9a40043de88a516c21464309861112122dec5c5954502b227cca0547bd8c16059c907473b8c160db44d6873b241e26a239dc6131341059e2dd815b134a13ac35586b106da0da40f28ef90b5a06945888f390eaa059c4d5469daa563fe2275c36f06da29820adc36d16e647cc1b6836906de0794008815b16fa1ac435585a7034a09d43e384eb14124fbc53144eb8a1a2c1c9f78a54837b1904378415b802207941b7836906da15440ad81bd120e2dbc2878b5c837b06f448291f316ea14645ad41bd837a22dc28789a0837b06f447d850f160d06f6258869c82b70db45cb836d03ca2df439d86ab21ea15441b687bd0c9a12c45ba89a302b255641b988570a56109c1b686ab037a43d45ba873b02b6154427583510ed220148ca86370c4e1bc41e88ef289d7109c2b7825b0c5613ac7df485786de0db452c86ab21ea2dd439d85510f6a1ecc3b488031a9e465412d863728fe419431547bd8e760dbc1b685510f791f1e4d6850d13411ef64d5869d94c217360ac869c837b07941b4855106de0db40de91f30b991ee60ac84b10d391ede0ac84b10f7117361b4836f06da09d439d89ab0f6e2aec2e68ab88f6f0dfc3db8b750da22dba3dbc67d06fe173452d94190d751a762948f470f61173625881590a521ec43da8f570e3e1da480c8aa91a9e502c56182ef02ea0abc33883110f8e00c42e641bd958a26bc58a8a6517022ddc25881590a5248543d8415b8aa207941b7836906da1ac435585ad034a1a74355836d02b61ac42d681a503ca09d40de91f30f6d1ee67b490608f6f28244d68b7f158605640b88d83203106f61b681a503ca1cec4d5836d06de154484381bc8e770da41b68b10837b06f452d86d182b2556234ec9af162a29945c0856782b21a72275c62d0c56198416491b4837b3ce43aa81678e3a3e845be415b8ae21ac435585ad0ade071c14b40118ace056ca4486ab0d6200442d185ad0ade071c0de836d06d207940b382970256071ca2e89a5078a13ac1cc80b916c601dc45294271bb5159e0ad81bd02561aac87a868f0d6200442d681c70b4615bca44836f06d20db414b945d134a0f14275839901720cf4413885525e6215a275c0af26f6260a14bc36d06d20dbc14b8fcf07323814163933d060653b48ef829a852f04ac1b786af279e2d8c8fe9425022653b48ef80132b7a0a6a0dec15b00220da40f2836f06da09d48f981bc84bb01242ee8db6837b1aaca4483950d6216b40d285a30aa2059c0de825d154a290490f8a0884bb2ac467c8a53243e2d620dec1a5037a09741ba90c51b9a505498d425d837a0974577898d02b2371212ed29506f6262c57681591b9906f60de8ac515862a3c51a41bd9b8a39fc16c837f02b22e0202bc2d9210100461b481e502b652240b38dc50d56056c35880110b4e015c09586de810f2f2c7524057810e056c35586b1002223bc59d80570276)) (q (ReplayFast.packedGroup 6 0x14ac3b586bd0f1a12d479c874f0eee204c4c287c91f0a164445c47c986f626d23c6cf390e9e1ddc3aa871d133253645e046bd82b600142958f390eaa1c7422881e50f1a536435e478d82b6114494e89c48ed73ce43ab87f309d63b4235ed29d1e721d3c3bb89c3133230422c8d46106ee135c1e292d3273d14ae1b68b6088a300441b68b8502b6001479c874d200200440f289d7089a0564624444d968e31aa222c17705520d368d98fe31fd900161b48011169211141b4834d02b64e341b49245132a06c40024445869a0da40ad836d253a2c221bcc1ab029205140b881770b260324016916b08a21daa1a6c36d06d20d345884377896a566c1a8c3c509ad0d360f283690022056c35886af069a0d44289899086a3265c40784b506a21af445a80ff020a135c1bb87e90e9e0c3c17582ed13021a3c1e5884086ef3e3c4cf435186a2449c338899e86a3192434c87f10f8a41644cf434d82b606c41a68005800a0ea482287770c9245fa002c36906a2001493e867116ad00160d88b1b055217441bb86990c920c3c3aa871d0f8a05c40bb8d3d25b2164c0c2847108a246a4002820286ef1fa43f887190e9e1f140bb94650b261144101435183622c6c154836904ea1a6c93d87e90fe21c643e2817102ee4b642c9818500620304238845110961fb21a6c51306a21ac41b485170a2623f407f84b509ae011c0ad834d1ef61ddc3bc874f0fd63dd418783130c921a5c2e88aa70f7a2c721a8c36910890d361b984b50d62135c1b486af06f20c9e9c78b22836f18c4594415b802207941b7836906da1ac435781b7069a056c5258a4114920c9c52384b509ae0d442898a4286a306c41bb83a5218a1dec51987c506a251821bbc82706e60de4519837d14a50d462a892d8864f06c42848df5064d056e1b7801115220d340db81e506de0db4349815b14b606c41a883770aa2230c5464377a8c228e41ba90c50a2629a21a8c1b703ca0dbc1b6815b14b606c400888e913262a320adc34d036e00440f2836f06da05640ad81b106a20ddc52c850922263d947c4437786da0dbc00881b7069a07940ad8351036220ac35886af096a135c1bb837306f228d41bf8a6486f3041425a868f10ae0f143308a6b2b350dde1b6836f036e1b44532435183620dda0adcfa10e361c5c38f871d0f323d8c3e4877b0e06056c1a883778aae29921a8c58f0a2629520adc15913320e941d4837506f20ddc0ad855125b2144c1a8415b82b6518451f43518a561644038844508de033c418878c869b06dc00881e506de0db41b4834d11ba238c47288df02b2482c38e877b133223aa1a6c44d036e00440f2836f06da0d3452e8a8703523e8438e877b27362a521a6c1b703ca0dbc1b6834d14b6535c546434d8356145c0ac8fa10e361c5c38f87eb0e123d8c80087c90d321a6c0a381491f06164c3238649083e03242ac85550a5a0d341a88071088a53a2381c509222506de008836f12ea06dc289896c836f0dbc008897506d225a41b6896b09b209d4406896706ea0bd476890c522161fa43f981b5036e1d8c3be8ecd20c20e8c1528702901b20341b7836912d20db44b5899312fd20361b7896d06de00444ba836d12d606d4459880d0d6223ec4b884b5020a518424484d7078a550c20348fb86de00441b681e512e6444c3cd87f11f4625e45e889770c26452c4bf48e9950e142453d415b95060dec0ad86d090834dec01385c322a91ee60098fea8ed3109c12d8f1c87830dec1e0473b8b661792366cbd10e01159e309861113a62f444ea444d86d20dbc5274327a0b2294a0b3ceef0c4d056e53e855714f500de243843e802311340ad803706ea0bd435586b106d200440b391f303ca13641b783270ace0c3c3a6874f1db61d6480087771d9a41848f7931b0cfa4c9c98c91f71fde40e423c82b1027e4e522b3caa3151625f40ac90190ece1da438e88050ace2c948fb4327889a056c01b81e50d561ac400884d906de09d427583270d991c0e3818d788d9b19dc1ba94830d2e06943f487e70b4e1d8c76d855120c246444bf815915190c9e13a84d90022056c226803709d61b3433b837505ea1aac358836f0e76146430983270f7246442a885a7034a4e6c87d87770ef21d8c3ae834b06491ee654c8bd115390c9e17a87ff10021d8c3ae832506960c9a39dc27509b200440ad844d006e13ac1b78a6c8d9b0dbc2d7c61114d913ae33b837505ea43f4187874d0e9e1d648008777150241841d283a3054e3e04073813f01961c0c08e4037889a0da435586b102ce056c1b78037096a269453785510b5d00de0ad844d0d561ac41b4836f23e60db40b3873b03ca13ac08794890d9a15442d18b3b0b4e069436f94831e2a229401b91ea8d9b056c366844c8e772d645288d2b1eea06943a685a71db64d52366c36f06d216be5ab8aab149d13ae33b837d156e53745a282ed09623dd47fc874d0eaa182c366879b0b5e171c266924b13e511360ad836f02ce0da41b681e523e611341b48ab0889b1aac358844d06f61cec2a887b92b9a262c576815909d62d1a3dcca3912ce1b4451e473b8d561ac42d381a506f64c9c51c8967147a05647d086710e2e3b6c7b190010d720d3481a86370c9a096c29684270c551136577898d147e21040ac82ef1e721d343aa8f6320021c741a68d4f02e205d412d81a50352) (ReplayFast.packedGroup 6 0x8f40f685e311f623940d090df076e238c2f348e580c608bc46f8073004e130409287e091c733446528cc9198e174c4f948df845e08cc120806500c617fc3038605047a239420291730172238c47d88df0c5123ee01384c1024a0c1c91a86af276a1f82475c6050c5d23a603a921691cb120c471c6050bfe189a46ec6a70d5e0efa11bcc6924a2305a0f6c3c5046e2374765840720ca379405b823903da18ba46ec8e3007a0f14122823d11ba2394058822f2b3523961e288dd0c0e181456c8405096a03fc0f59173004d238e01e8ad9078a019c05280ab1e5e101c2ff822f0bcd237e39b8005054123768ce83f8846f00f411b8067007a08b41e2823522ee4d74260939f1c3d08de1e2803d15b20294055937b080e101411b85ff10c5230e0368fe68a6714cc24283d29173056499748b5815a413c1cc48b386d20d6a431cc7b271121863328857898a130c013474b83121d2a42ac5ad032a168a429c5b510a306f4492484b8c3a51aa422d50f090e35fa415c5b52425209e28c8501126d0a364aa8b55172a2a7c1468c7c90272d3c5c6919118e5203e8928a96901b08b4127451f8b8609a43144185830a060c0be81891b51061628f817b030a35f228fc51f1add1fb676586288f930da4135829c8f8313dc506422583120c848ee82248f7f3c54604479d80ee47b23ccc4dd1af10d560cc835529c10b6605380b50951015e02b82d9133d1e369648c608ed7155c2a98bb88e1317042e1959a8b1b3d442c68e248dfb19ac7f046cd9da23b7492d46bda73e3c52323d385143a14342848a108bcf00e4a3c4591897a13c22afcbcb0c3e3a922acd33317e515561ca92f720d114aeae4854708664e1a224c0e3095110a626c8dfb178e13fc48e43e384d650721bccdfb12722edc28a8c3683cb19743308608835f119c8e2846282b7056c5fa86351455056e3198a1880a718cc3188a16806307d480e401184d2170c9e6400590c600144f28011000a079443181af08920da40188b4b1896056479c874d0eaa400438e86bc80630794431800518aa218c0028369006205645aa4031889200c426381af036200140f2886306d205c438d87171eae1e647b18053220a25bc1f1901c80a73ce45a14031835e06c400281e510c60da40188c0f166e056402941578aae1aea029c369000a218c0d78b370c8e1122018c031035e00140f28863089206c4366878c806307941b48863000a2d0c0d7844909b209d40ad890100a6193417682f105e61f240d88555062600c41bc877a806306c42aa831310a2214c7c283a9055214ac3e087c30e321c240b88177028a055c060803122d640142af86fd0f7e10a4364452b836214aa1bcc70b0e3a1f141bc45558eaa1f14295d05916b1014e42881b1061e4ca43aa874f0e161c743e2877702e205dc1d4815701820aa45908515185e4b640a4855500a61fb20adc6b106d2218c00281af0892056c878852a855f3dfc1d241af80220db45c281e506da112400283690d5606bc5bf8b0b0d422dbc1578b7b16ba141c53c42af835e07941b686ab06d200145bf86a116de2c2c2248b5d0a0e572c2f341af800a0db45ca86ab06da06bc3508b72835f00441b6844906d206bc2838b07134e05649f78f390b0e4ce43a641af889200141b68275035e218c5048159135906be35590f5096228244d688610b22444ca058d4f0f2a1e741578f630e3e1d5c2948171203a15542ac81af03ba404236cd1172225112635590f50891113652d896b02b22902224c36f000a2a7a0adc005002207941b7844d08922a4c545815b0aae2a8a0adc36f000a11341b4844914a2056c0f28a8b02b20db45318011152606c436c8a5114c60dec55145918eca1d9c3cc871d0f66444c0b885871f1111261b68005089a2e540088005089a056c1b4859116961124295cab3256e2d62224c1e506d2113400285911686056c0088b4b03622154224852b12022d643b587550f8a41643e4c51516411dae18782eb13c116462248011000a0794226815b0b2206c43b5878da64e31623b5c15b03ca0044002844d08921644366d3ed29b1164644e8c4b02b2133457a852b0b2113367ba8f7714ad1126008800503ca11340ad83690f1a1b321f1c4b122263e2468b84cd0a0e155422485d5006a0f8a366c6cd16962d0c59b89010362142c3b587c120b225623c6c011000a0794226815b06d21b345a58b43166e06c43b58777074a21544b7954526f91dae3cb91130a0e2c82366cf390e9a1d543a790010e3a1ddc35e81591896266462c46bd968e482c6364647a81a30a22c8cf390eaa1c747d081a9129514ae35886af08a312d49698376889b1aacacf415b800a1eb44f24005889a14ac0ad800508a2144c8c686110c2616441b68b928b230db45e88b8c8acf3e6479c444d8a56056c00282ef0022079479c874d1ec640042b38591089a49547fc86470ce654ac0ac8d4f0a5a096c2138e6318cd11360f2815b000a14ac2b3859100221ac430588a50c22184c226850d0a321af462d8c1512924f1c1bb46bd97a23172226c52b03ca056c00285670b223ce43a6900100224494a9581590899164679c87570fe61d5438e95692b1a482a2b3c15b000a14ac00885910ace49544ed459182b6001479c87570fe614ac28995690d363e8c36689e28a57056c00281e509b21ac4357827508a2))) (q (q (ReplayFast.packedGroup 6 0x4d0a3c0c56109660cec19f8373022e1e0253ec2350d1a29e617b833b14f20cfa53dc66b2b7616ec9ba4a79833a56aa539c30327b5297e80e90a32071204e5c68c73169e204c5a98a5e94a71a346938a530c6e0dccab34a6f8cd601147234a6b86f63982534c3852545299e130935290d30bdc4348a6381d60cfa52ec26127a9296e9c58adc94b32294305868d046a535430482df05ce18fc52c838d0171132e25792cd09952966452860b04ae0ce4173812701712956349860b1796317434685bb046a182431b8bcd18e6144c7cb85510aae31349878e2509422fcc2498e9a94a7156c27e8f9690d34cfca1a47d986de0bdc3ec831c90cf0da49fe4387864e219c1b28387114a2f2c4c2899105c221a2528c2f91e8a081c10a866d149716ec524d25d257d291e0e59560948710d4a824387870e26424c6c98d1735285e21e950e870f2b2c5ea8a170fd21d3c4338327130a0e1c53682ed11f60c321c3c26b05ca0d9417c91e51e6e0dcc1c390c7072e10c487c48fb83ea50ca434c26b238e506c2dd862d05ca084431f84351f964c12433c3271596290c5ea886717962f345b08a450c66284c2e888fb2835219e81587e70fe63b6c3ac877d179a21a44338b6114da26cc1be925b23ee18cc7f79143074611e40c581ad266d290e19389a1132128fe31b81f51ef128f61bf93e90aae05647d44a3989624cd479c4a35896a1524acc4a3383920eda50cc5690b2126c62a585ac8fcb2ec42ab856117651efe2889124864f0c9c5e943fb86fe3b6c80083fb1f0d1b5e08c8f5e87f71544830815523b10c9e19387bf14322c7c5ea8acb06fe2f3452289b313622d8451a8bbf096e15141fd86d7178a349c5da8a3313091b5e2a284b70fc90fee2a2867112361b5ca8d8bb507f6275251ac37f02b2174480149b1a5aa246c51a89b1177d28d60ac85d1242128ce21b94728fcb565c8eb87e50a8128ae2a49150936312dc2a280ff2aae1f9621b92c48f7f0c9c58f8acb143222945e58bd50f7e0dac08389b312361b5c5da84b50fca275483a945d02024bec20093528fcb0dfc76889b11f591efe5658b1f14322f541bf90cd1796182c17a8677064e26cc5b087e514560abc67c934b21f6088c2a88637022e13743df8bb4945706a4083891a94332b2c58f832714322f544d9902b235626c63f485510ec641840aa815923b22efa1fdc6c31cf50d2e170945724490c9e5e98bab163e0c9c5ea8bcd15960bd41bf89b1148a43341fd8f750a2213dc87e874d0eb240041a549b1963e0c9c5ea8acb05ea19c47fc8a6c895b1b0c89843fb85ea4bc21a5c34b15010c9e5e9832707f62f2c5d584ad24a213dc5da868b278215a42d28590895b0fec5d58327163e2f543388bcd15960bd42e784ad130a262e2a3955a87f72eac193898b09ee49445da85430ad20a4c1e683fa93172c7c5ea8bcd22961fa43b1863115964064a28815504b655c45d147e586fe0bd433886cd1da249943f487e70fe63eb40c087630eb21df423c9451064a40e406587e48b971b0c2b492a8864f2f4c19385cb0c162c7c5ea8acb175619c417a898b177e12c451585ce93170dfc5de89b120522f0c361898b1321172e19385cb163e2f545658bab14570dfc1b58511177e26cc928891b0da21b0c0e48959077e154484f8ee10b4e129c05a90148b972b2c33b8b1f05ea2f548a5837f0fd21d8c83089b11756172c5df47fb8a964fd22e5c5cb0ff528661bf8bd48b971a543f487972382172c9d1432794322c7c19383951322083c8428e132b9217446df89b193622ef250ccbd3064e285c3f4876315962c7c5df957d1365285e34b902b0cee2b3a508c63f0c8202e2193c327156a0c9c5b28b06864f0c9c1ba938f159d283638786f08e0f0bac789417382e614b227fc1ab09fe1c1a504c2cd238d27a625a934493cf0b7483c49e381523c0a4edc0ab016a07324ebc9d713b6111c2218d5093b73a142278d5293af3554748844b1d0d1c8639083f693ab246c28b8bc493a3187c4e4c25504a2036c03349c38cbe54ca4e0c6632aa926d6a528258935f023c23249ab85ce41fa4d3c0d50129268e0cb833c93430be4842499f82aa3aca4cec54b130926663cd88a88fb706a48c5409b813614fa2e7c5c70b9e1f6a4cbc66d05ee55524cac25b0c5126465e6898f8c66284a4c5c36b05c2083c4c5498da6262ea24c5c2591e5a0efa4c2cba30c622f324c1c3ed12e1260633082ff1b1218a24bfc26b258e543a4bed50d07da45221abc97906ae51524bcc4372a1218ac2dd8f229223389432f8547086e5424488853e92eb186482e497390ae50bc013497187ee51540b0950a92df03f49a9496d88862e82214c1d324550de6214837892d701cca7680271d9e25a61f2940492cf1f24135950f0c56198479b8fb081eb03d4099495986d6252636181c9077525162a593569287148421f492fa136365a496d1930cbe3892484c5051f1d241e1388360920b28a431a8bf29203189c31682c519dd23f63188bee91f718dc7bc48e58d0e56b2471c66925de48d246fc66b26ea134c7c645e383da237c2f1870f1dda238c35684630d95238e11788df00e617fc30385e68bc708bc46f8073046601942ff860703da100c05c85e300e6179c356948b0d961ce423145e391be018c117807300ca08cc20180b90c0e17fc1208245046a) (ReplayFast.packedGroup 6 0x27a258ec4b512d2566a58ac6710d712c4e8e08a88961f1d343ac8f4e9617150caab49999e7226643aa4b098a864fd2583c67705da44aa57fd29d18392bf6054823326b52bbe2868c1c95b7487c57e49298a3214344944ad381560ba2567c2e300ca096255dd375021929ae2d983c525c5255e2608a5c8f7f0fa43df4909949e2a845358a6087933b3c26b40f581ea182c2da920f0e7a0f241f589090c22284c31a8ba2921303d430585b5241e229439e83c927a64b043df83eb17f116be25d8ac2879303d43058d63042e0f2448485af1535242607a860b0e7a16d4334868d046a4e2c1e28aba8f4b18d453a43c9879203d4305936d1ac607d43d28909180e141493e49098a2249f23d2c7a5121224de6118611175524261e489090c222f5407a860b0e7a0f5ca008bb492131e9407a860b0e7a0f5c63c83c9280230f2430c63517fd1e9607a860b0e7a358c10c92c10b6a0f2433488a50d1a08d49738637078a4dec4308909128224dc49589570ac213dc3d24ac590ae14ea52cca5915850f2607a868f0cd2229430585b51ac61cf4547920f25822b0ca168abf07920bfc4804ac3843208240134abb914a182c91092c10432009a55bc1c9095a2ad61dd85a71f8a16b2555c38b06712a9e2db85b90da11efe2d983f10f7d08de2898236954b028c2d44aa3896a071a547c6690b6a47f2546ccf3126235a46988da71a1e376253dc12707220ce253cc38d024e0ce252ec68f27c129661e285de8947128c7c94a53a5420a72522c3e70bbd28b62db86bc94333bcc23241d3815602d40e949c39f1e1fcc3be87e90ec60dec89093b72071251e4a385091251267e2a186b28f1b1e3462341f183e218aa485c1c927f521a625b85452aae03b42a0480fab560cfa3eec0a726451f06a2980268f7f19ac76793928f4341343ff4781980a304a380c01921a51b56a29908a8da3042455245cf8a9a172426b83e52b35172625c959a89cb15fc0cd854089c351741fb89a489bf0bbc0fa902081eb1a4c5e584e10d2603d4407861309be286434788a5046a29a42008b1f17aa246c4348671148a1efc5558baa89c31a4c07a880f0c26137c50c88a50c1608d42008bd516c2246c2708bab096a51744d2937b038e26cc1fb81a920a62efc48184e5154e2912272c61327de18cc58f8eb31425138633886130d2614443ee85ce89bf137c07a868f101e184c34988a5046a29a4200886917aa2c7c52284e113aa174489044e1846a229499e944b0cc2018c52c44df81ea203c30988a509be1a4c407861317aa19c455a85ce89bf3e944ea40f58d262f2c40784e5156e139411a868d101e184c34988a50c16172407a8bd512362914282886909be2a3c5df40f58da214142e484e50e0208d434680f514f229ec36a8ed91512293c3f382ff09c11b565309595154103d62e484e5046a1a3436a866d05ee0cec19f819d0b7603d2368c5c909ca203c47395290c66235a2e4c4e5101e1a4c2e445cf948a54a44c745c9846a1a3453988a50c16291433682f70206474452e44e5901e184c5da880f26da13942828ab48a5303b40b444e58da214a4534870106161a34407936d0c1623fc2e787c114f6250425981590b92255c11a90c3151a13922e7c6d1101e14a453488ff05de0c2c11a868d26da182c2e7892b14f625044ab84df89661a343c085610cc2137a368c52914d228b43618701046a1a3440786130c1629cc5ea8b1f0e1e2a8c5df85610da2263c1b98d408a53203c3098bb5101e184c51689c306161a349b68a530f82141453d890b12822aec47f895705fe12cc2b084e50f5e18cc294899f11ad13962b084b3046a1e843ff86bb06e6520408b84e4957712cc407936d0b921ffc4ab8ab98ac24642529c80f26da2ad24e1c2350d1a22943058a731ca22eac4e19075020a47441e293d48fbb1a6493e91270fd2174c326904689c3138455045c98e9e0bbc80e85c90fb928b6407860d14a6318c61e867509fa2ad49b395290c6628b2529c80f0c262f1411a8bb517aa182c5294ab7950a54a43198a20956b174493e46d594fe1b544734a5585fe0e1492492a489bf19c434686090c6e137c81391948b9f12bc2e749618c662582409c6331461203e3498bcb10261a3c52a88a5179a08d420089dd1432254428c8c730ce2203c5c68ab5035219ac25a945d134a3e3c4c9937b0fe62d3c3be91d3074a04b48c3480f846a29a4434880f169d2ad660e869323f640b433682f715a63132555d45d26f64f740854aa782024cfc4e44a198d1e04ac50c88a52a89173625985cc921322945398261004d204e3498bcb18e62a9c61c8813114a254428289dd15563134259856112121fa43d7852902aa05649528b4e95571a345558a9714f6491460e4aab8d1a19b417b953121a608d44344aa7902625445c689dd035230e476c87f30efa0e941b98c732b2a4a8c5a74aa58202009a409c81314aa1b0c0e48a95169e182c3468c3913ba31cc5e682350a0229cc3878aa3189a05643c08a8d21852a8e2a1930f2aad204e5c6868d187227746398bcd046a14044098c4d0ac21e0492c82ff169d204e61c8bcd0a0208d452a88a50c16150c9878a83152e39448d78c1d0fce19ac76d92d32b364a344094a9d83960b9c1db4a95870a5482547d30f27852a3631b81e4950f3e3412a4a838d1a08d4539866d0206)) (q (ReplayFast.packedGroup 6 0x12048e58b9887ff0dac1238065041e081c01d910117321c3c2dd83ff16ca56e48f54b659f963962566ce3b0282361a043c087037f1c3c86d953d0c4d021e04381bf156b09642fc824e923b0fe4011810c837f08540df85bb010e19b4387856b04ae181c55d456b8be61bc21d8c6351749021e0df836b05c2021caa98f450e2619849d58fc100321c3c970862e810f06fc10b83b109f2157c0df83b1010e4404124823b042e0b7c17385bb0ad60ebc48e81c314224eb4378491d89f2073c21c8f31031e478c1938405078a43722b5c1bf0762021c88082df05ce36241b5856b128a1b0c55a8e630776150c7d984a68ad7085c67988eb087215aa475c387123915ae27c9031042e1c3c2b583f321b915ae2dd82170de218b423286011766435a21cc2d9240a3f7c37843b184921cfa043c2490476085c0df9189101e13e404341bf82060ec4a1a91011e8a4e1c17d836b11d609641278acd1b2e07140df84390ad6187a566c6c1227e3602475c3b1286a3d1417d86610e260b8416f93ab159a095411c870f11d52b3608183b11e8a198417e82fb0e260b849d587e5159a187c38785f30c5d2b361d895828fcb4c0c5988f1c8763081c081836b1b660ec425682570fca3b545668d97220207140df8b99004610e447c8ecb0592382a21cca1104661bc421c80b8959b0dac10387e5042e535404347e58d82462489f8d82876336cc10b810306d608ec5c883b1039206fc1d78ed5063245845c5892f22022e643f2838715991f961738d8526ba2f2c6d443b197220b7c11d8db3041e040c0a98b6506321f9436183b11daa2e2c88090a90bf6478c86a870f0c592e2e10b8bc9010d1f960a9836b07762e2c19b820702062d943f24e718e1e39be86d86269cc7517c7e14e61a1b618ba5c8c20f042e26445c8836b020636cc8808b991ca244fc72dd35d1a6939462509205239536ce1038217020639446d9861e9cb334343164e5186d6092408186c11c0655d48808b990b8206fc38791ea9bb7376c86d4a15870e2e9431a8a149c9f53fc3144e298e1e17cc7244e27858a09ca708ce0b1dfa53fc2e08f209c1718a431580790bf5380e1b586c1077d34967608ebf083e34926fad0dd064d377e02383f89bbb181486d4ddba5c218041304dd59e8a0bec6c04d439a8637b26dece0d1a9609f47154d999d0236641908e3c9afb35f439f4db38cda0c6407e89969b533b04699841320123b126d3c023003204326d0c0a90166073a6cbcb8b076d36461f38f5a9b1b41c42d34d8986d64a6c17b8d3e9b0b0b7c1ff80b897931a3419d4bb188fa1122407c2f70d1a0cec1c682f70d1a203a4cbc5f704c23c84aaa47e585ee19b44cb82611e411dae3f28bb10ed62f226c1c2572b0a0ee26c0d587077135f612595829aef11fc2d34d758912415a69acd351aea107c2088d149aeb347c2098e8c9adf04240334a478d86291a49ccd6f0a2a13ec49c4d6f929a140c61b4d6d86d612eca0283e5020235a6591935298870fac2504c3583b630bca4a4b51988630d22dec5bd0b7e1b423dbc9df16a22bec3db8c4e97230dac25686c326ca55fc1238b909acf124c5fe4c35986a31ac2b0952298874cb462195229aa702dc7ff4d518342544405b839c9a87104c6f44d3f863a01147844d3982a2442269ace9f1a321064743421da0b608745fd4d318d0a4b7a693d251046e2eaa42ac8551f1524d628c85011269343e4ee81591899342685791d12725340e25a9404965f085c3894b17962e14045974cf5980e14045d54cf186d23a3c678959a8b93534c1f5946d2602172216dc6e30d9e0b6a678c30504ce0d8479b890299db2b0c9104c79977a246a633c25b28a1318e2d98cea98b73dd44f74c59857608e2625c29905423b2ca2b4aa79fa2534c55348bd917a4a049068b82988f10241e784d68e6702f4399496f85f225ba516c5b3145929468278a50987b19ecae34b21817a3d4a551caa31641242e361890a92ff0da44bf4c338ae25392219c547086529163608d408b6f16dc5224c318cf6544a617c2a71e7930ae8b88628974f151c5d34c238916472246ac2f711a9308603994ba8e6700cc3994c158a8e5572608c0cb184125f67b9897c980b107ca4e436386c652e259cd4b51a69274e97e93049353186459c48bd935222f40da89d297f7011c7e04bf984660b741274bd98116480a48fc3dd07b62b4448f811917b12fd6200938697e34214084866312d24e1a5f1c6650796134c9f94bdd80d646a211bc693046d2f0e1bd915a9783413c17c810113d12ef62868519125522d605788b497730bdc3468235067e19b4096933b267d2ede280850d18152ece17c866d2aa12ebe11982e897334e1c5cc44bb86d6198c25d8ba989724d4a5d0c2e104b12e061178b8097374d1c6194b99a88200849a94b978d560a625c9cc730c1a31e24b7c36712dd2e460e48959171748ac0ce81529703099c0f94b7f95e614245704b7b86da0b842564b77983a13dc61c4b6f85da44625b3cb3529ba0dec9bf4b6581d6054a5aec2ed15612d6e0cc8d7496b3444c4548c308f1b30ac3c64b53a03a497c55749fb82be15023c0d2a70f0111362268aa8928f27ec4a34b4583320452529ca5305310e1e3498386968719ac2a4954c967316cc9eb4b2d8a32144c4a54b2787d22c8e17d86d0964315c451a49e98cd6) (q (ReplayFast.packedGroup 6 0xe2621f820f07620e24880843f06d61b0c04391f3042e081c2ff861f1b050e2621f91010762085c47c83af138e0e244a283f287130ec4880843f11f2092416f8217010e47cc49c89450712181c50a49398762021c880843f11f2092410b894523e60c9c69a945f213d23e612482df06d60ec45238217008a1b0c04391f312b20eec0e180b90ade28d4086802301da0fe48f183270c0f3f0c69a44e1934a0f14270443f8762021c30382e1087d181e88086c30bfe23e221fc08705be24e41d7843f02a604a4303443f876210fc49c49c78d8635b44e3443f810e1c4c5a293c1075e3d14330865d0cc61b0c3368945138e2aec00c8d53087e24024e3c549174924e616f836b0e263d1417d93ab0762291c88086610d86021c1dd81c30172100c83283fd22ea18ba2dec4351e390ec60438f710b7a54a41d843c7a282292a1d8c3c70b7a0ec449c89c6949301cc03c9132938f021c34782f706d650c433695311e5250d410389c70d6635445248a199432218a524c079014a02c480a84649433170432f8a5d0bf5271e8329504927316f404382f72a620ec42a691550202191e88385fa878f0f1c2dec5bd0762191c49c906506d62ecc10b820f040e085430f8db72a0a360a49cd101010e191c2ffc66d156a011418c8207149217bc2ff82568c8f0ec42de91011272419416f82e11a6e191c10b82151b6e119416c8fc28c8f41947a286471a4a286249cc08708061124043868b0b7a0dac33694cd14a20b7c170832712720c74aa882491a6924e60438a51299a0c9c345866d0cc619846928cef1a6a17cc31448f986d63752323c36b1766364416f861f127116f61d891011ad90ec61d882f7010e1a3c33682612a6250d410383c712ae45da1e3c36b05ee021c11a952d255a278469f43219b2a39f41908e3887630ec47b880868763128447c82df05c216f46758b91042e085412489c7078e0e1c1d88646932f265c2784ceb8b7a419447c9101010e33ac10386d107fa0f4477e862699d716f447c82df172344047a289390cc234942f2861e92733d1412a82fb047116f688088f90942021c52884010b7a2e44675821707e624e2675c08714a24fcc39d89389723021c16f8a510d160b8433682490bde308c7a2866319de18a22dec5bd164633aa47cc8f9172212841b58bb30632085c10383f30c3e095cac78938976744041b58f4504b2093c17d861f1766040c5cc83c51eb52e4647c9101010e19b455a80450632085c103925d268a03f44908b91078d23e608388f905f60c641278d2f176756145d982389a5f23e40849101270e100404348f9820204248808107010e0dac18e8fb513d2081c30f88f89a4b011c97d4ba58b5a169c0718dc897433adc2098eae97231a2c79f49c79d3234d245dc8bb0a1e14644e343c789420fcc1e34afda0ca45d47244a1fa2de2492466c8cd143e143c46c4997816a3f22407c02307f112ee345840123a254ea1e3c3c70975181ea1a8713073912ee1c38bd2878f34941e38411082634ca1e3cd2f08323b1219ad17b044e0a9c73b4087810e041c1b583351ade029408083c7004a0bec9a943c7810e041c1b583351ade0b9c06c83bf0d52029425d8ba509ad0cd63038047066a3d1488092fa866b181c0438217040e0cd43dc894517210cd64cb836b010e181c10383c7101e095c5d081070cda12ec36885c1066a23e457e870105f217f43784701a1aa18b219ac5c100460dac33682f70e022afc19a83b707721b0c7988924878f01e41e386d0974b0f143684607932e2e845d294351e8a096412a866305f60b7c3038238974b265c043810706d619b410a8207101e095c5d288f905ee34e408080790bf612ec3328335077a135a47cc2571b0623e4ac286c3176534e612b8d39003e102269cc1010bf637743134ba5932e203c12b8ba1010e041c57e91010976181e38785bb0cda180c3038ddd05f233bc317480f8e1e0b7c11d8207042a265c5d08ba5010e19b4407910109761b442e08d891b0234e49d54d898b8219b4378862d1bb60be49d5480f820e203c0808d8921ae38426c4d2a5070a35f60cb83389743083c5d04ba58e7e265e043866d132e011c5d292b11afa04047a287132202198c32e82fb164e2cc430f8d891201365e2bb894b12623b0a6c4c2e10de236162fa824e9afb265c0438ba5042e440410386d1078e12ec30f866d063217b43784ba586d6265c04384d520f9252e5d2894a932f35f44cb93030c3e15ae387856a932f35f4043866d042e0854103861f22021b440118319132d35f66be95829b031c3c7304d7d810e44fc0838215040e09248808ecf1c0641d4798840a9ad71c3c86d8e489aa340c480d4d398d22510a22fc55f06f3117c1bc4bb39b420eda5d2c49312452e4626a83e5220e1b4249ccd35064d117e6fd893887ff153423441bf8e1e2402043c70f010e06fc3368f450cc2197438986631201021e0df80870cda3d1433080390cba2aec6be94350e263cb417e866305c22deca569225076e3b5487286cb28aa35445a88ea2837f1c3c0df808707fe00ec33686f108be04321ffc087041e404c1ff455980f210d45cc43ff86d6091c2568d7d1daa092c10b83ff179635ac5c884a107e63b14760844f0ab12e4610b836b048e12b4032803b17162e441fc83c708ce1aa469c4b918e1e11925c5c4a90162) (ReplayFast.packedGroup 6 0x17d421c402991e6369c0988ddf174204c433685f70b3200a20dfc66d287e3c549a992331de500a647981310bea33cc014854b124500a6043839511e617d467988ed0bee369caa981310b0619b4458849f117e0054014803f042a4d4c33187e11bf2367c6918de3220606fc0b148bf893e369c086808f01e203b445f91030fc313e42ca87e108d117de1938d3511e6554c336861f0bde17cc2fb8abb042a23ac9d586289247248c3188950976727cc5d4c63115ae2ffc1bf8b28974322c4593c54b217d046e08d88b095a7184c4a849fba5f6135a4bec63115ad24c635f957e91e704c42a48101021224c426b88f31b762c9c6c549318cc62ea2479c3e51ad123ae12c824f0bf2187a098d10102611a8e96288688beb554c0438d3f1f920c6405381bf81662d1455a8c1e826b02dc5694131810e07440989085041e0be447581351f822fec10e8019007e0a7c150826505c617d4679891b03a233cc4768395037e10e6204939f287d06fe3d68439124206fa2facfc9016a0b6420387ad124237d20dfcba11a4504d6098908505f2198c17d86d1175e083c32e88eb010e0e5417e866103a206fc09a857712fa33cc3d686a311da24c462585f51ca2090c6fb8d9911e523ae04c917901b60a820dfc3cd07fa10044924131826208545e08bb3037e04340768023010e23ac3d689fb270241a24fdc7ad042a04340118a4291d7021c0988217042a06fc48e8bc1176634fc08680ed01e2008c4759069016a4ed416c8fb908ca1f8420248eb837e24840438131040e085c10a8bc1176634fc08680f101da51540e8855f11d627ec4be4bb385f24e1ca9b8bb29783231c0984a43880e45d483280b703e127ee0438099048e08f49b18bc091d719b44759387149523ae49084010abd12b61f28a430df90d466a18d04837f04c410382150da217040118ecf042e021c3368351037e0be433284ad0132029c3ee894b0a8a25ca256c0230b823b3c2568545087a27ec4b994a10afd12b601181d1129602d416c84ad0d0a102a256c023026a0de467988eb12d2365a0dfc023026a170410b8207010e07443368395095a0264123823d01522f045ed8685037d2f6e2e085e697830de449e892f15812ebe0118545087a555a256c023026a07445ed84ac92fb0e541bc8cf30bb323b42fa4351810e04c410382150da2008c10b85d905f20d4404c9179014e252c4be88b086a3021c0988207042e08542ec82f9178219b476786d10b821994343861f2b1e008c12b8b45129615141a84b458166029c174494b82ca41a248fd3a71c1e0d722ecc6d10b823b3c0e8866d0632292c33286871796187c27785d9027a026405480ab04e6190c31445d9872a074447685d91bf904c65a28bfb26063f0401c80870e260e540e881312536249c67988ed1d5e37e46cf88bd0bea2e9c48f891a8beb15dc4988eba82632d145fd8fc1007200640438713063a0bec330865d0cc603bc2fa80a9014e02ac13981310afa2e9c203808726061c4c1ca81d119e623b44a5861b04aa430431445f5a6060e540e88c1b174e17d46098cf311da252c5d78c1f016e101a4a5c4a1064e24844a58eb6983f0ba4a464baf9422186c6048baf04b1304e05980b505d2304a2fac5f50261306e2fa81310af9304e55a84068beb02cc05a827305d218a412c824f0bea190a573cb511b322b045798aeb21d22b9a600c9311d012d1618e82fb168a1b425fac40b274a36025a2c31d0cc21974331871316892f6e21e88688f6f1edc60f4bb38cc2271c9c34ba597da14245ef4b2f965e2e464d088b096cb40fc6284b458cda0f344804b0b887a2c2a55fc1431be518be241862e927315dc49c4a67a982218a528c5c11c163c843214a47847e3a9250ac7370462393a4e3c4350c5925669d0853c927317fc75147018b7606f43804905983a444c62648d397fa18c463848d18c6230021efc3df1849231e10b88b0918b083c458413d9a3e37cc09e8d9a9163014c48244ad99e612b2303c63318e117fe60d95392b8a154c62245e784e6393a256c389118a22c446388d311a228f446d43898c6625421b5c1a109e1021e1c4808706d619b425694352a620bdc347823d2a5a0cfc033812d014a299a256c5e722023ed410b86610959179e3038389010e19b4880820f210a0b8432e866105f63cb42f38f71076e17fc49c82508c0f021c1c48607040e091c01d910106d63cb492e83bf076e1aa44ac86590d16271c032944107fa41945b249c78d16019c055840700460f1426b810c92b30e24303803b2202081c18c866d12b20984a2049598cda0e24303803b2202021c103925d063219941238f2d076e019c05480a701560e7452885c1080d181e0438f7122023d141c48039270e0bec79680870bfe181c12883b712731004ac24607a2021c4c7a2838900724e1c17d8661010e036c9d5806708020534a1f909d20ca18ba2ffcf45071200e40438bf50c3d12b669285e4887f304c1ec8bea87630f6c1ee8bda87130e24a1a80870d1e0bdc1d8843f0bfe0cfc0f0836b095a54c411a860711aa23e601189568c0f19b44d28101079645da2ffc36b010e12b4a1a868f05ee19b40968d3f096a26948aa81e7157e176c4a287b8887f021c1c4868f07621b0c21f83af204510fe1c483b10d86021c1b5866d20f6513c34782f7286a0dac69f823b067d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdbc08d83170636021c348866d06ce041c08485ed1ae608bc1e383950e761f7443a43c78212041c2dd80870cda17f426983c70de2464c21884552b3a395c2d648759ce639e23eec02906ce0dbc43a473b8052041c18d81090cda0d9c1b783170bda08bc6b980870d620f5c45885fd91e6247412745ed8b76450476783c70c521cdc13993ab01524d821e3c5fd0bda272208dc0290236081c1b783670bb20c5410a820706ce0dbc33683c70b761c3c3f045d99486231c2e08bf485fb0fdc3918b310b820bf225dc4650c51046e3ee88ed097600a4358811b010e0d9c1b785d90e76404c032935d12011cee014811b0976021c358836706de23b43ee85d9020603f439d91070bf6093c5a282b902723c040a945d983a24a6c4938da72aa62e9c2ec8cf30072019c48e80a91bbe16d42f345d9872a17623eec8ed097600a408d808706ce0dbc0838aa70212040494d86b1220e0e542fd873b121e247c80994df00ce119c3ee8427086e2b9c600491f849e34dc15c95c111e5247680994df08d523b625d802906ce0dbc463473b9d961ac43238e0b0592393a25dc08700520d9c3558d31244212ec47683951daa488439d832692031ac4a1e846a91db021c0148367072a0dbc0838379121e39fa25dc08700520d9c3558d3124420c9c18b86b102360e541b7869109761a2c33692212aa2021c4768103078e35cc11788f3049e404c032846b08d20b647ef48f39a6e0ba4071846a91db248473f4691862e278208dc02906de046c34848c5918a17ea45dc2b9049d1a4601483170cda22ec4758d630c3216d4981869117c523ae014836f116122ee014836706de22ec463d06514860f4445fc3fd124907a605b80ab1c9e0ba40f4824e917700a41b7922111611ede7528df3027e366a39dc4bb1cfd1b7e05b92708baf12fc95a45d3842e4c0a2a7d537138d14ae5a68b8906ea2bda17ec925016e179a107c0a90156190a0c2c67d0d7256c440040298cda00a40818185209e26844b7820f05fa0f14a828ee7030a413c014896f041e472c0c2904f005225bc17c866d091614ac9da90c90afd14ae0c2904f005225bc1e782fd041e519c0438029030a413c4b7866d05f2008c13086010916252c05986428a5316c42eb44298d2a1fa43cb8b59184d0bf610780290206156217dc0ab016a10a2107cb2f030b00a408186df030a44e482d83c51731061601481030dbe083c8868b99210a061433089c7239609943d681a2841f00a408186df041e133c8428661030a44345cc87ad04ca068c1e686268347122c32141858052040c36f820f05fa42140c287fb299e2e6417d86610ab2472c0d1861f124a22ec246849d02a2129a0d1c0290dbe083c17e9085030a1fec08194cf1732472c33089c70ab214ac5ec81a3142111966c282588347021c1ca81c10206083c33681070a5205340d1859508c914a62a5852905162ad2294cdb708d10ece3188bfc830b021c01486df041e041c19384bb07e60bf42c1908505f60e54081910d1732231c29481850ba614a41d9854f05c60c9c25d83f3072a18fc50884a529ca15443db873b1cf1061613a813b0c3e2f2c56788bb1c463744758953f02a2053401a8d611bfa0614a6d43b38766174e15086cb15690ece1d9854f879a1bc21d9d4af05c60c9c25d83f30b0609d41ca813b0c7e28442528179038230cca72855107662ddc9178bb687673abc6af8e21220637e401a83b2899f52c414c42fd80521b7c107810702060bf4842910d17322f643308559138e472c5c584659b6e11946118ee30516094225dc9f3273a2d9c45f861307ba133c3cd87f126d21a5217ec02902061b7c8868b99020e421433080870d8a4fd42a7843d0c5a189c88682fd0cc6083c1ca83f31846122c7718925051212ec0a68ed5125e2be41ca8ba91c423abc2e98ebc8beb041c0818559225217d45cc82070b821f82463cb9910ae008c58548bfa73a14345b348bb84b2316412a465d917617d618e81030cc6197433085f48dbf22fc01486df042a081c2ac87e10b8216eca2080fd118b01dc0578a50917f231c36f4875810e243a40ec875103922ee10a8217040e19b42ac87e10cc219642e09551149251023f0c62d1c4e189a39dc3db07ba2f8236fc31d05f6198432e86630052040c07e866d0bea22c42fbd303166224022fac66d0ab22402248c633143a288c8168a3087130e2446b4439972631f210ec1ab03522e1a0dfc5d11c25064e32f94c11d9d04c63688ecf12d222c2030c94d03622432014c131005202648bc806101ba064c7e0820f042e24740eb88b0832704c4014809900c202942a48193040e085c3688ecf12d223120c9c31d0cc627ea02bcad312a900a601482f9123e1c4c10a904f0262021c02b810d1b4e03b4834835d016a4ed40c984a7037e101202bc0290e26085482782071d9e1b444b48217172100a68808087072a04c433688f300524214107821d05fa3f045fd89311b4e00fc02b84391cfe13e4a1f857109124e7c5fc9079156910e64768cf3176616640eb4057843a24c41938fc1007e2fec1ca93a70dbe4a6c7e484912782029c05a84a7202a129414f84690c46015c21c8e7f18f2255221cce7f0a3222ec2878b7515c62cdcac08c0e80af23b402b89f3273a146475394dd07ba374c6b2816d1bfd00a64798da70052085c18e8bfb0e76) (ReplayFast.packedGroup 6 0x18d459441e989423a6a0c9c4271e3904c64fb863515ad04263188bde8207317c4ef81b1171d0406305873c80530bf4517400b8262002c0808367005254a4a1887ad2195040601482f7001608d4080868b0676021c45a800b05ee1a2c11a92ad025a2ee41a0810913d1040600580870cda040401482f70d1a08d49568bc9024e22d41cc89a1150504060058a7d005103f695680eb15b9002e0808217001600a43448713042a0be48428367209e07a433680fd12de15642e091cb0fc624941078481135d03f608082170052002c38983670e91002e080842903d200a4a9482170d12002c081865d01fa1ac418d8647142a0d02005c689067e5324852823f001504060f4854d0852085c014868905ee19b488381010212041c0c9442980524d9410b436184d60d8210bc0292a5207a409885d308521a3c10b90ca8ba700a4a9481311ad6432a10bc217154e19b42e985b507de2aea3c0c0a500cd002e355800a867f00a417b8341067e0c6c69f41e9805254a445880292a5207a20c9c5fb03251d2634482f71a7e0cfc11f94c8832751dc332822d03250f7e1ef8bfc8c1f183c63245f584d2133a2d2d54123ea16b217ec63517f904c60989529005108bea59803f2a6904c609894cd118204c20f4c2170ba6011c38981e9020e03f498382fd0fc907a610b85d30b6a011ca5a808727f208bc1f486d1143e02ac03381e88a9f35f41ae442981fa10a2256c57715190d0617b833f209217d2117c101021217ec00586b105ee1c4c04384b7175e1b4411681f304da08bc1a08339033e16948ec442982060bdc043866d2a5e54b445a822d0bf6218a17ec7371a1a4eac2568338845f49845af853c840f009c21e956283af18cc4ad413180520bdc1178749005208bc098810102120bdc11991548263075c10a8207010e10a4014822f020204c405688b5298204cc9e741d78052002c358822f02020424389842905ee1a4c04382332982153c3c081d7045a51dc0f9865b09ae287c05a8e050681075e08481010466530417e81d68f031a4c014822f0e26042408082332982153c3514429820e08be214802905ee19b4117868d046a4ab42dd86650f0213a452d4781846a0bdc99e83148beb0bdc19d80870e2640f4454431599ea13dc2868bb4845f10a401482f70cda08bc8278713040e085418a8a1912250c56336802905ee10a4117904f06ce1c4c10382150d2625bc2e08863116215648e58925041e12040478f171da908be3368029085208bc48982f7062a081c10a8a670b82255c1194315810e00a4214822f12261a4c00586b11b4e255c08688b1008e00e430f88d504620952117c02905ee021c3368103045e081c07e83152a5e299c45a85fa862b08bc18d84290bea0c52117c02902061a4c04380fd046623142f3822d0c3e09541288065045d0c5618a8780918b08c415c861f04a117d62fa88b091530cfc256d1db049d10a601482f7085212b43a4c68d046a16ec0839476895b10a43a48713040e12b23a4c087005210a44548207042a0bdc083810101ea1d2446291548e9321d41c4894b0e9223cc639474992c2204c8ad95950e9123ce5a789dd1786254246ac91d11e60962454c02908520404084869304665304458854f820e04242a786d1045a2742248ca110c5110a6214802901ea22c41c4869b0fd21e5c454836711aa03c40769455092122a601480f508520e2434d87e90f2e22c45d3849189222412214c02905ee19b4454904f12de10a43468260885300a408188a90e26081c827896f06ce03d417b866d139217044318c3f0d2a1f9c76d8429116215648e589250c6e083c24086b7011e3c5c5a849c9820622a407e8713040e0d9c8278857116223142ac8e25232626b62468924915300a417b80870cda22a4346823517924ab499e819d0b7619941cc89a1816e2702454c087005203d434d87e90fce1e5c76d88a910ea252c4d089ad189a30e455c8c729343040c17b866d2a5a08b453380fd118922a601480f50d361fa43cb89a1135a30744548c38935b18cc50e8a211e9a26424d0c0872a5e54b425e823116be387a386c70d02b9253631989f6862b0c5431985091439252e5a7863313fd23ae52b88eb1d9924be45e892f10e912b64588367209e042425686d0926306a40b8492f92c206c418a491f827e0e92487c63116d914ae2958aad157924363198a2691d7096c0aa9570843b087447581b513b1240662f8afb18ea2e3c4ef8c4f0aae56ba476c6310c66280a1b0c3610332240a475c90d043a26b2463d39b26961ddc31b8763235a5072460c5d3117716d4348442f885e10dc4924875940e18cc5c647dd8aa218dc496473b8b7618a439b860886b70d6c1cd819986b606641b046f18c662872348d0651bca189a11cc0b7047117f61408a2e8bdb038c1c9931105d117662878c248977150c7f4406180c223021e4c6c50df90c5e62e83158c662892119c5c3118908be15c82e883af04241e4411ba70648aa014c11b00520dbc1b38a43004a176208dc02906ce0dbc33691410236081c10a83150e02292c387411ba99a0c5c043802906ce046c2dd914106de1ac42f6854f1bbe08cc07e8103004e35cc11788f3049e404c0eb84692692522438742338b7624742fe82330e6e23cc25d45fd923a22ec2fe45eda99a23aa1e3c70f0e010c5e01486ab0d62)) (q (ReplayFast.packedGroup 6 0x471ca9a89c700e6023497b89d30dbe0352418c97b154219dc34b87f30efa1f9c76d898904ea29844198831124747dc9a8925b14ee450a475cb030956113451d8ac120561fa43f9874f0efa2534187831305d607d4491444d889a46942268ab124aa2c0a226c4ab12fa47fc34b87e90ec628ec22688eb149e295c4cf897a889b29945208aa9089a26540aa956e91d723ac52749cb9ea2119c4e4c08d07f11f7692d87dd23ed11362268a6486b709ac1ad44ab895623ee30985c5070d12ae00589c909562a844e588fb1605272e25589cb154123ee47d88e093974da44e549c98956204a4c4c63313dd25e61b686c31dd241d2488d3411492451247bc4372a1e25fc32f8356907b09ac6ae884505ca3f2a255c00b09551f8e13593ff12f22442255c4ab0fc62a3481587e71db61fa43a78aad1eea25ec5448a91147a4d049f48a83149d12ae4e487e3151a25f44a6902b0fce3b6c575883d13122bcc9a08557095618dc47b91cb0a3e566a4e4c7e3151a40ac3f487970e9e2b247ba8703951229fc3818a908fc725f481587e71db619c421b87e3139236ac2a886bb24320dcc31b8867182927263f18a8d159225f421b902b0fd21e5c3a78ad30cbe12f4a8789951da627245274ad3a0561f9c76d87e90ec619c4a2a8e2502aa154480c86bb24320dcc31b88671692293c94e8b34959328ec5708b7f13bd2ab681587e90e9e18cc62d4a8d92fa2a34553ca2b128a2dec0874a99a326389431b8bd6932b40ac3f487632246514431b8994951b25f44a287e38c6640ac3f4874f0fc525f62e2897c8c8309aca0d864106b525f6005897c8ba70f742e9497d96162ba407481f511c225f2510ce4d021527c61778b5c937b2b9c08d49b5884e4512074c90501d22fcc14bc00b137a24140748297136a2d3c54680f501d2241454c8c3b05de19d47fc49b58ce20a5c07a8697120a26d440f8ae8936b24140748b4e852f002c14b43fb9db61d646184297954e24145108a8d136a24140748c73120a03a44f88af915d20a5c61c83fb1a1e4cbc62643fb87f61d349414aa7920a03a4546869316ee47ea546c00b120a03a4510863515d22a3407a88b118e608bc92a8b4e951b1364074890515f2487c27588b1045e0a5a510c4fd120a03a45c64a09800a0dc2074c00b01d126f648289b481d32aec48280e9136b08bc45849239aba3e548e346a38626175494740e981d203d481587e90e9e18c451045c78a42167a2bec25b126503a600586310afa29d427e8b6b15ae26f443b8abb05da0df496a85d10b8e4a147bc8f0f26562b243a88e4509ba0aac23c80e9237515f6318800b12fa19dc34b87e90fe61d3c3be8abb120a22c427e897d16d64d445048a2089fb13f43058aad15a513f627e857d120a31ca2becad305c2002c4828ae9238e2a3227ec9b5160e2a9c4828ad305c21a8c28b851309fa2c4c3188923070e2e7453494390af92c4e4828ad30d26187c5564923920a248a351c9b5292115f6351857c960f2aec3388b07120a22c417091c7224a0a5a583c00b087d2a9e4828aa70c1622c4556c36d05c24a5a553cb07136a24145568aa6960f002c4828ae895ff07f403f8d4495d310fc54b49b595d224143498ad305c22bfc4da824e95ff1b2c9124afb8392513c47c806302252ba6005890515fe241457d8ae9120a2a5c4a88c1d160e2be2574cae9120a2c2e309838695d324145748aff945622c2574c90515d22bee5bd88b095d34da4005890511621a5c17087e9238e1d3c3cb89cb15f62ba453f851111cd2bee54b8f7515f12ba64e4843e95cf03742524ad3920a22c255ed45309ae1c8c08545d78cce175a2dfc5bf1579271e2e089c692d312e44b44aa58d862a92567c00b1c8d25ae01f896a958b19f49274abd860a2e024c0c353130125ce53e897286af0d5c48848c38306230a429c0b710a51fe633d87f881ab03546104abb8c622ffa55cc7631e212ab63188ba513be2f7a553caff18b92a3681587e90e9e3ce414b4a2b8cd628aa2bfd3b50afd2a0e1b9863710cd10fe3188a7487630ec421f4a7d80ea01e429f4a678a1a466252ecb1709ee2c623dfc6691ee612dc83392d30f7d286e7b984b7272523164628a1a94b72cc45624a519aee16b2524c637281d290e2a490f113fd28865948f3914e9287e116958a93b73ce459a4167943e276c2b784a70902059a50cc00b021d153e347854e8f7b12d41f48a5d07e21ef2501c6191a2515f625a868f025615f24fdc4b528a627ea4ffd45d096a27eea938a5d021527a65898a7e8f4b1e944f749dfa236490c34a49d5977e0f5c25889d1a66a3dd24e5cff923460bbc55849c99eea0c3c9208ae0935f29fc8898a8893432cb44ea48278a2629b2282c827176a141448d499f82b22a224b7c4372326151ca878925091a02d404d495b86d209ac6154957a0863fda48ec6b10541010ea5980432a69244e0cd80b8920b358c30c88a891e71a2c91a48d597fe231631a8a309183144c5f648b5886e464c492820f090206ba454c8bb26051f965f4863514451d2621387488fc727bc7ba89f68e9318dc724465d98f22ef42888baa8c8f1b0c4cf45d38a1a47022acc60b1ac510a6a0e8e4904e602dc8b74215842a27fa1cccc4513962cf451e8ae8868309a4615433f85ee45542e186d086371cbc92384f0842f2f7c31a8a1c842b) (ReplayFast.packedGroup 6 0x17ec4098b8114d507f60058a93096a50141eb951918be1534a29866b004203bc22f8af51eea1d4c3e6852903ea07f427c8a268a5322745258c650c1e14a227cc54d096a514c002845f15ea002c5498f750e9a400407680ef280a03ac010866b113a292c35e8eb328aa2d2c6158c6718d9117e25a854d28a625a444e937b08be278447c445f896a1534a298969113a21021d6c3ad0f1e42ea221c7e90fce1ebc76d8910877f08fc98143ad88de110c3eb437997ee2b541be8b6886971e345b242a7802a203a0eac1d5247d0a260c88958847b08f43d6837912722c4cadd423d88be08f408786891eda1aa456e952702164dec531427d8a9a22c2139c4810c8508f611a8b1683d302fc5018b1683bf084c1a541c3817e070c122823d1ac5070e08780bf2b1208d40f480f504e615248dc8b430e6e09f4454823b03be347c0258e55073e0c7c3ea8e6b2b56045406382a51b36371c0c188c30386405c09e427d846a08fc454427386f209ca0f4c0bf03d215248dc8235155507a6ac483790b5e2ab40f44273948e22a2114cffd0625070e7358d07226e3ef46ad41978d5243ca073c0e911a502fe073838d032e08d411480bf05ce09340338015003204cca0193d4817f08a407380bf0d86070c1c583bf0d6236342d64229832e02fc36181c32112039c1c6838b0d1a25f41c28d0d04520b9c31742298d864224346897d046a29dc12741c39e5a039c1d78197046a093c8b087452559065e07380bf1ede070c0cb822905ce0262114c2290c3e4d6c055840a832f08a41c2838d063e09cc4d5861f179611b471f82551a3e37cc02790d7018a39540378d11055a402c379817d02f6366c0cb8dc684e7187c12b42298d8642241c2839f20de1cdc11491790482091411e8bcb1ab637cc72a81df1cd6366c70e82a5009a05f43fa4229870a1b0c844873720de08b42c18229073e090c11d8bcb1be6347c6cd813d1c3a0314016817d101108a630f8bcb04b204f48f8913711ad070e07380bf1ede072c1d781c30c3e4d6a0e1cf2d045a039c05f83ad075e1b0c7b7855f0c3e13e412c85490452084437e8a3a81cf02fc3618f6f063e35040e18a95076e0eec16f86b10b5a169c841908d033e569419c80f719e6187c5e587371be6347c6e381df1d06366c72a80c501ce1d2a0e1c0bf038609cc34682352b4a4dcc09942739e5a02fc0e18f6f04e6157c30f8bcb09f233442a480a284e71b0c6a082730672093c0998021002a0882139c22d0453187c53b825883bf11b420540bf9ede0de41cf831f051245e46ab856b07160e341c2946f1bde02fc22f85e90d1a08d44be8e3b03be09d41708e67054e08a20efc39f063e09cc72981df20161d1c4648e67048e093470c8ea504fa03d446c456b86f21dbc2af42899ede0de4144855e895b03d41cb42898d1a08d4534897d0ede12b47298d0d0ad60a22256c76f071a08d471d8a69073e0c7c688900b0e8e290458995ab022a042cadd803f0959290683981cf01a6399c4648d568edf08d471d868d12fa29a42f4839f063e39fcad28a412302065c17093ab0e6237143b78e5297271874a644b9189ae0fa4acd4b8f8cbe486c767445188a243c25c5c6c10d41133e0f384ce9713151c9354b87a0b23df48894b198d1e2c625c0c8f712b52dfe42b8ffa96eb12142d44b678a92566c76783e909ad2d8e12585e486ef15241bb49a7a026269c04b825895571b0c4258aab00512d0e334954c95570fac9808b430b6a179c55580b32b552aae50a8aab0bcd2cb62da8e4e94d7151c21b95568f7f40cc72447bda0ce1efc3de4a598c3216cc2db93d494071a3430c92e7046a122c50189ab165a29ac39e4a03846a16cc34686690c324e2c52c8a028b5f25a4ad385af28d92d7e2da919296bb54f49ae85de93470bfc4d1835c96b30f9c1f7937a942f170450b836081fb1a3407e4b4d84d635741d38373100a407a59ecf5902ed2cbea1e84a0965b0e3409783388c5f16ec508862f01712c6618193dc962f549c204496385fe0e141b28d7a91b3289c46c81ab12c50046180801092b3065c4ac49ff801627fca2e810b16270c0c0758a8c95bb0054a29866315b92bee0058afa949308d453c812b2a8e2922585cbb521222f523d0c7a125652c1e17f8d5c95a701047f84ac98e1e570423446bd8b821af255ec20f1a41070609381c102a52ade8be84d6955b31a46b38bd2899f43ac2674011840a0042554c0650725183e3078bc6951b08d49564a83886e3d448a487e1002e3fc253bc045044129961809548943f0bfc50f420b841626b43684a578a9a43c23eac1c3286d071e11a812b16c64c7477281c70faa3e92524cfab080602e2520c2350d1a0edcad2937329dd28ee7678abc845308a41694a078026007c1fc93e693df436c8e549ad8a9a271c1f28435051e11a24cfc205285a44d41d54995870a47a24bec021060208b456e405fa0be017a4a6c3f927c50d062e18340924726b431348fb886a009a475cd1f12ae356a2c6c4bd0b1920c68e5862904e2009a409cd03163a1c24102834089571b0c55b4329801623ec194444d86d209ac06a8641138e0c1c1d54329895625f422688eb10620ca447081f501aa204a194c4ab089a23ac418867709561a5c3f3875905da0ca431987f30efa3b6c4be88e103ea03544b08a071046248a06ac36904d6))) (q (q (ReplayFast.packedGroup 6 0xa2618a86c30d521a9c850862505fe09bc952924722a614e421d8289038a23a219ec2ff29964a941c2823b063b08a419c8a7b248e10ec4d54315870a0d941dd92a507720bfca65818f135610ec923951e84530e141b282ff0a9e2652105c2830751055e3b7809b17a6055c0748ba30c6218d45e682131425055e04d8bd304160dcc0ab8bab0452277c32e8315234a2f5456586710e0e3fe2114c09b17a6055c07a8acb26d20c720abc157179a0fac0808157179a0fac04d8bd3260607d4a8c8bb50cea08a217ad2571e71082e5ea8157179a16d404d8bd304162c7c17a83eb1fa24f5ca8381f50c162efc19e88e115950cf696591ab0ac22ed217ac2f504162c7c509809b17a619c40ab8bcd0cd22eac18e8acb01ea4a748158bc50fd21fcc2a5954d0e9e1df45b092af06250c765d58157179a026c5e991a3243e182c69383150e7a414c4ea420b82ae2f342da820b15963ce4562874d0c6e4004a1d862885eb026c5e9867102ae2f342da886b036a2c7c1058acb05ea2eac7e893d703ea182c9b742f581362f4c177827502ae2f34334929d13322f14893854b22a213ac5b0420b81362f4c07a9254836b16d490e866906d223dc1358d7f2a1e16f44e992f70dfe3acc41e8f370c821cbc007415781362f4c19480f517aa40ac31987e714263b6c0ab8bc5036a2c547ce86370aa224b440f8b1f06d20bfc1b041b581362f4c1948bd501ea40ac3f48753175618cc509837314562c1c17a415781362f4c1948bd501ea40ac3f4875317561f9c76d8633142619c4435815706e62c1c58f82ef2812246c00885ce82af026c5e98b151f3a18dc2a88557125a2efa04dcbd5067a026c5e2845112360f8c2d18b61036a29b43ea8f850a162c7c3ba932911ee3b6c3248157177d06d64d985a316c213fc1f181b510d6132c565899105ee0dbc105831c8b470f8c27f854d24d6142e0da899089ff0f8c228891b17aa026c5e281b51756142c4d981ab170e2efc27f8b89132113fe5d584511236026c5e2833d036a2f345b084ff14da3e143a9877689ff114448d809b178a26cc0d58bab0a162f545c38bbf07c606d44c887e3174d11464d9809b178a0cf40da8bd510d61144536808716c206c42658acb020e0bdc5d5899121321f645da85c10bad132e04d8bc5036206d45e68bd52b5e450c2ab87750c622efc76d87dd1745114604d8bc5067a06d45e6845117562c2c7b88b6103621d4c85a445181362f140da8bd50cce21ac2658acb1ede42945b086a9036211449938991176a2c7c17f8b4c8997026c5e28bd509964adc5b044cb836a2f34360898f0c620db437e8ba2813706d404d8b6109962dec4c844cb81362d840438a6d26ca2b2c176833d12363dd43a687590d063dc45da409b8d7e026c8528aca813726cc04d891b17aa4b543b7409b8d7e4c5426586bf036a199c04d8b1f1b3a2642265c1b51339026e1a286bf17aa132c2a885610b462cec4778bbf013611ec6e0845722925642265cbd523ee20143a3876e88a7186c9cf43e3836a261219ec1b513222f5419e8acb06fa1e3219ec373067a2c7c0da8bcd160e263a19ecbd506f63dbc5b042f596c20dec58f41b597261dbc0da88e5176906d60da8b1f067a0e545ea8acb06fe0bd473f83fb0e9a3dd20dacacb036a0f8c34292e887c70b3419e8b61001629b41f184530c3a3c1a229c55117aa1aa435f8bc50ab6155c5da8bbf097a419429d43e397aa0df417683252656088c0fa861d04a10cf630e873e836b2b2c0058a6d05da199c0da86c11ee20d945da833d14260f8c0fa91570c6a2e8c2a695a317562f1498b84ca87c718746b1433d8426010e2da826b2606256ca848042836b002c53682ed17aa19f42e28b6106fa3c3c8c183a303ea18dc3bc875d1fde3d3c08b82230c2a0f8c0da891b0c3a09541288aa928f906d63b78bd508a62c7c30b8bc509fe258c5b081b5067a0dcc7c287751db6407c5da85b50f990cf62298b1f027613fc185886b021e1a2417f833d10961aac4d1835d025e04b43de816489ff185c5e28bd515961a8436b837d16c22e2c5da84ff13651b5e1768bd50dae2ed45c5932916c11a865658bd50c2e2f145d58f55176a1a1c3508b610c3a44f2192c67d064a4ddc7c346a185da0df499446178c3a1a92229cbd505de114c9b291f315962ed41bf8683233e1d6a229c2ef178a1f545b086c10d422eac783850b0c2e446488e87fd1e722efc5da87550e3a1e3c4d98a1303562e240bb845317451a863ea8b610d820bbc5ea87810d422b2c5da837f0dad1f565ea837b0fb626ca3e6c2ff17aa199c965915317562efc2858b868f1f44745df86350b6a10bc5d1478d86e629145b04781a6ca2f143c08a13136606ac9f78f39177e1d5425b871d25ae05dc0aa807f28aa2e8a3c0d365178a26cc0d593ef177e15145ea932724d62d823b7c00b14d91d4e3cb874f0d451b4e0d593ee8c1b0dec30683c11ec218cc1cb91ab0da6032c0c082b1253d1d2e00987808e8f1d5c79c46f3843e0834013464b86fe1fe2322cd1d0a4a33ea1a5c34b0f1a30ea317c1e300160882307c54712de22d22beceb30cc2543a2b5c64b0afa1912294cf1d10a6435227cc70f20124d74231445f800a112415041fd913a25a4a8c8c5f03fa117c1d5890c88bf546462f890d03fa2274002854d096a514c005810b280a) (ReplayFast.packedGroup 6 0x162c26c82ab017638f405281811e4e06e4274804d1b0d02ee0408e391c76107468580db1c5e106c71f840f1c6a412c72082ab08e603646f0858b01a2352c03580bb014e03ec6c3804d027e05f424c8e6d088e03cc71b40a5810238e471d840f1c6a1074685803d078a02949bd92f701b237842c580db094e05ec1db852b1c6506e60408e3908e201ac05d84992662110422385210b3e38da0bdc0a70152029497b937b073903ce0b68db101da46f2070d0ff04f2188c71540818102390406e80e304ae17cc1074083828638ea040ce3b059238d40718e2f05560374685804b01ae352c015806b01c2378405d84171ed61b6c0408e3d08f206043c340818176038c06e80d71a9603846f082c91c6a342c01584171ed60c5437087270dba1ba40a18e2f015602a465780f31b6205b40bd87331642020c04081b91c6e38ac2208275074214cc86a8e33008a0d4c312862f079a3c9c2ef40f38dba1ba436d82c91c6a038c71782ab01ba342c02580d71a9600ac03580e11bc202ec18d8c110f0e38cc0be8d8701e60c7422594231c6d0c76042827921ca38aa18dc0a70152029423b8e370b5614dc9a48f34862b1b8c36786dd0dd2401c71782ab1a16012c70691b3211e0a04225816d05a638dc6d881a701da45b48fc84791c790b268e780ab078a3cbc0718e2f0556037468580d71a9600ac03580e11bc238ec0a182c901f6361c18a84771c6e1154777856909410c560be80bb1f8d0b2606e8d0b01c2378471d814309b2038c71782ab0096035c6a5806b0176029c71e858708f20604736933102da148418d8db0856f03d48d54293a526541c2da950904e20fbc4b9428983ea1562137cf390e9a3d8c8008d170ed2353a11dc2b914a508a638d871d1eae1dec1058312840f157412f41f182c2081a0efc0f9061106ae7ba81ab1679064e12d81930a59071622a8dc11ce61c8c8b141c3a73a0ca44f9419785923b2c727418f8d0219e4582417f81ea0ca20b2cb0106522be209ec5210aed03de07b8123905616d45e8869081ef52d4005812303d22a3c07b412793562cca091c123296a280c6b541238b6a52d404a954714ca280c2f340f7a96a280c4548ac3001652d40f48a03151e16d4334868f001602540128019097e31ec07b833103be56d42fb40f7803219a407b83c50e7903dea5a88f90d1e048c07b8339078a0efa091c02726f64d7a07bc38b0b6a02540128c7b0bce0cb40ef401d8016007407b813d03d103de0bf801d803a0e2c04a8b7b01ee02c403c80771f7e07c207bc1c916f600741c6838b0d86025407b8123032e07c409385a9091a3c640328fbf0c864354232412783e2120405c8065041e1c04232412381ee2dec00e838d071602540918fb103e1048e00e838d135603dc0e48b7b071602540f8848d094d03de0e486c301ee065c2d68127003a0cdc1c680f703922374197916502460ccc5bd838b08f64d24573824f158622c2093c01d071a03dc0e481970d860e2c2d68fab1fbd03de0e4801d071a0e2c17389ab1fbe1214253401d8d86025454e8d4101ee05944a481c914661ac416f801d031e049c4d581c303e23f7c5ba41c39f6212342d4401d801601d400e8077002601cc03c88a5296a18b4110950104860d1c9df881a82cb002c0f48077003601e40568133279e18b207bc0f702fe05920c7c09506724f3cad28a1481ef04ac0e480f702a505fe0058013116d05960b2875f14920ddc57d4165801604f64ff810e812b0bfc1b283852996002c04a80d3129207a4347829314a9034e17f809514d2002c850826f04e2527c952838502ca0edc1de80d3027a13f40bf8e4914ed05fe27e80f5076e553c0c781a5001618dc139820f0c861e740e7846d02763c4c61f86970fce3b6c0bf81c31cfa39946aa8e9f031a0aa41258fbb1a31070e0e286970fd21c640aa81c311a907164eb94490bba3a5c2238d5a838705c44dc855b136d05fe74e8e951ab21adc2238bfe827b0e140b283b7293e0ef406989630051034e04a82ff299629a4850826f293e05fc3138659027a295440391b701a606ba0bfc273041e06ba0b2c963293e4a941c2816502fe00a40e192470672090c11d8d63219505fea4f896302ca0254534909d1c92432a0b2c16506ca0bfca65817f276a12244d5417f81ea4a941c28ea90492090c07483390386491a0b2c2e7012a0bfca65838502ca08ec114950114f647aa0b2c551293e4a941c2817f031e51ec09d81c501ea03a422081c3248e059419c8015048609048b38e1d1ab60a1c47541c3812a29a40e141c585fe0e14952947b1e26154404a8a69293e258c2ff80290387151c09e860e82ff1544173809506ca29a4850826f293e0e144b183bb0d5204f43138273035e13f4014413d8cbe196429d8a54812b29a4850949f254a0e144b18345073e189431183150d521b0c8e6833d012a0ed40bf813d012a0bfca6592a5070a0c7209ec31f048609046b190cb01ea03a47568e831be6347c45a818d20c603149238771027a3f946cd417f863e3a047558e1b1be205fc15b83810eda401c80591b11c7a090c1208d631d52347407a9359005a4d3a04ac33d254a0bfca6583150d86473400590a104de527c1c28963076e0a2419c90250386071447484310876025427e85ff1c3639a42fe8d58867b0bfc5348385067a0edc14490250e69)) (q (ReplayFast.packedGroup 6 0x1eac370851b098e02f46858151143102f60158e3500b2004c04092dd123238e46a585a11fb254fc3fd94ec809b01340158e351c76044471e84dd031603cca81827b20ce03840a88d0b017a38e42388190817b09ec015950320ce03840a88d0b00b20d142908081195e11f447480bd02260d9c2cc40bd854601642c18013007e01146a58e0d00d6246405e86db2662403c23c903b01863902079c1111c7a38ec26e8117005638d402c8583002637840798d0b02a600bc06881b90dc21ea428d84c701c204340b48ba702db011407440f380722ed44d280f28223045c0158059033647e429a91d7120638dc83a852101c204440a9803901e504460158e3500b2160c2cd81511c720eb468540e1821e0434022871281a300bc7b5402b80b200ac2a584d5078a4fca03ec45b2a7d017e00587c68057011c71d80590b06004c04083c504f200ac68580671e5a05f40a684c71b0e026402f8e39094e034428d8bb50f4e30cc2b486fb1206044202fc02b1a1638ec1e280470102019c0a68d87013209e40be805900be352c7968de100fa041c0098caf1dda038459590530b2a15c45048903068a36c40b690b28057017c6a58279078a011c0098caf00a200ac71c91cf1df21a2c0be84d301c21104a36895704ea2b3c12a8dbd1e4a01dc0f7802681c311f404084a48057017c6a5802b04f20f1471d80590b06004c05d8441088e38dc03c84830b3e126c040847108e638f472085690ada284420640bb802638ec20e89190dca1e4c3708727017a01642c1849508e211cc2378e3d1c8238dc8fc807901c236c471781bb02f6378202fce3b0026523c71c82c91a16032420e805f01750b26a478e39078a011c13c8073004e0204a9f8fd91c76016465780671e5a05f40a6899f094e516c2e484d31b0e4e7c06891d1272616fc1934279878a011c71d805900260204010801b01ca03ac0768d871b62060c13c8d4b1fb254fca478099023a1c143c980bb1a16019c79685cf094e0fe45e8939e8177523c71c80812a7e38ec02c85830192107405d4279878a03ac6c380ed1b62060c07880ef01ca38ec02c8583002632bc04c811d1fba3cac39286e1037637847968d0b1232107421081cf9c7238fc23e8f26832301642c18013032102ee220845b0176125202ecd0b002601720c8d2dd0dca1e4c3eb8133810211042278132826f0c648ef409b85da2c3c7ba40598322016471a8e3b1a16020e20b815680b3016439c8e3880b338ec0c88e35081e3cb46f0858b00b2020c6938bc680b338ec0c88e3500b202047828e39081e026a02cc6931c76064471a8083010238f402c90f5288a1a1c35486ab0d8204dc6858f2d0072019c0a6824b1bc213c478a85e50b0e1eb439c84bf20ca4f8c71c8e37076226345cf896c826f136471e8e3b032238d40098081195e00bc20b81b91bc204dc2c28e39165e0b647184137802638ec71e84d9032238d401784170372378448b851d02961e9c6c385910df604da0dcc58706563daa02cce3b032238d40dc80591bc106e679691611a16361c20b84dd176901660c88e35002602043878e37078611d40dc8d0b005e105c06280590ed61b6c290877f2b6e10ac71c84411dfd06e60418927032238d40a687391b0e38e426e840f176906460238083195e36dc0be80ef117616cc91993750d0a3b5471d417d801653aa04cc4d909ba10142448e3c8107020c71c8e3b0132361c0ab80d1809a0204207841b083a38d471f8d0b049609348258f2d1c1a38bc7208de1019e11cc155858b02fa2f746a58ccb0882116c24c80711c6d026671d80831c720204068841d1a16053404c40d19c76020c71c80fb1c7a16140098917029a064468580d10e1d03ee07d90670af1064671b8e3d1b562eec923942881a338ec0418e39083a131c00984d909da38f42c289170a36052c3d480d11bc104de6bc95031b6104cea9f8d4a822335e46d8408381023bda009c0831bc2004c71c811108fa48fa088c0831bc20b246858acd22c2020409d819101d6073404387de81870b147154033821e042c07884d68027004c09d91790065029601f8d2d010e3d0a019c0130106378480b803f2a82342c052813b010200cc0c88d2d1e1625e40e740a58026020c6f08081195e04ecaa0901708c21ca40c88acc80672b3468540138026020c6f08acd1e5a342a009c0130276020c6f081910266006c09b8081001607a40e64013810637840c8813b1f922c640418de1032200cc0098e350276020402381cd02160ebc17b8c028067004c71a813b0102470c0098e350016020c6f08d0b049e01247a18acc8027352c061813b0102113c00984130822342c71f824b00ce093470680191c5e0a048d987f70dda390436782ab05a9004e6a5844f00660b2405281b904f201e471b83c307c2002c263801b002604ec08842799a16113c06180831bc205ec85e874083730b246858d4b0f0606e2052c2c91a1638bc6a580a5089e1bac3c587910fa6125c13c8e411c56188c76f8e36859300e409d808100cd05ee23984711c824fac71e408382f6020c685813b007203ac12bc00b021506e6372915882f738ec09f8d8681e7002c08940d18dc2415205dc46f1c6d02060408156814b401c8ac4081810238e40558caf1c761074207841b1a1638d471f80db01a203641e2904b1c5e352c6f084051c82) (q (ReplayFast.packedGroup 6 0xc0e18181571bda55dc6f4840f1bdd0c0e27084a082a71b2c03b954123ea054cabb89a5054e0d440ab4153aaee01dc08395410d96054c07f953f015600fc0398005096a19ac83384ef099e167c0138401080e52f41e8950e83cf079c1a042a780c20ca445e4257800a1bf46d29578825b011c00580e78036042a03bc12d06020c0c073807700f20f34013407784ae04b4330862d00ee039c1808303004e5184200892284af039c096830304ad08ae03c88fa81cf011c022803f28ba039c2a683ff08d610c422f40e7808e087409680450cc2457c07340378c5200dc316412da2aa04b42da8233096a011c0229405043a039a096c01b134a04b418184b50cd61a3c8a79067091223e4301822b0685087606686a921e9018610e80608037006c005810f09aa2c4c4fd405780ae055a00dc0210036008cacd8f49054e0d1c91088f8868f005400d80210cd22d642ed8862867b549c0878407273e12d44cb43398916245219bc6c11eda196489f90f51ce10cce199872284731024205802504710cd6005831484773ce45a4420f8b6a18a4596820f04750cce010801b0b9e0a9a11ec6932992187411e433181ea1a5a144cf570fd6497c1448696865f506c51f91c6865b1b647ba432b8cee4c2a021d4b5008509be35f826e864f16ec35e431d8b86287a068c41701a104de07781368637534c2d74319840a16fa18ac0d3153d0c4631f94fc85ef076c19a42d589ee43da164c67d118d0b1653e8a5a854719ac50d42338b7608ca14bc37b0ad50a4e07a902a851b05647b39034850f264c5a4427b86d20d6a13cc66b096a100400741178a6a0d62021c117008509be360852a84ab31f41bd8b9484430a344f241df8a8642fa0e7c61102ad06ee3088952837343bc0bb419f88820a5a0cdce27085103ce8a484b701e651520cac095065106469d485e0831f19e48c1417d82b209ba0bdc9690f8105a658e952682670a1c188411b9422506a088c5390e5d0436288911281a7034c53f8113021a0444069811b01ea04049b483d71f5e27a208dc0d3021a1a6c3f48797135d045e2da950f041a087ca5b843d004d04360888117021a241208bc0d302362a4421b811702222d7c31b85b52a12151c3348a7f106a2a84a8383d707de0f9c3d08a85097a4ec421790950d16238c33290eb03bd046e8298a850236045c8d787e71db604445af86370a8e2a8448491950aa20a4a08dc11114da414c5428b5f0b6a542416285470cd2034c53f954d22a22a0c86a83d70ab2299a08bc0d31fe5044e286815682232a5c0888a8501a629fc27b91af0fd21e5c7a68a6c82232a5c0888a910226055c0698a7f0a1a0f7434d87e90f2e18c44f4905314e9044e0bf8a968223044454b863114ea2a6c94887f10f8a1fa43cb80d314fe044c1eb922c8227034c53f85090b061634381411181a629fc2848a97065203d4318869b14ea04441eb87f10f8a034c53f85090b762a84089858d1511044e25884428223034c53f8509152e0ca407a869b0fd21e5c3188a7513d212f42dd8a991541043610987a481a7034c3d2810d02462a5a086c43f01a7044454b8329021a2a2441a80d31522044c542936d01ea2eb434a87e70f3e30f455041138cd62694a2e84b507ca003c52140d382222a5c194810d151203d44bd866b106a209c34d87e90fe21ebc3e280d3150a12d468183e507da003c5508a572af6239a069c58312f64c9482081b1149e034c530411187d60404550951926da2a141f586970fce3b6c3f487af2a0e2a242b084b325ca1d24293410d931223dc60a40f3807e49a2078c02500320882070d4a3153d030e06390ab005a363a05ecd4d203902ee1bd84ac81330df48c1408f8a9603a2040c673031d017e05482bf20d90176272857680b300541838eb3011d013620d81568057124c0ab4013810201640158e35009a361c07580131c7204cc02e91db1a1602ec0c88d4b08e211bc039803f1fb253b471e8e371e16043427683cd0fb2046a02ec549134a135c8339161094e067c273401380560164657847d002601742a489a509ae196c4e0405d809a361c075802b1c6a38ec8ed8d0b082e034405e8de0802711f40268d8701d600ac71a8e3b00b2160c0098caf0dc21ea402e84051e5e13644d284e923b6342c20b851d00be38fc4528a8680bf00ac71a8e3b009a361c02c8405134a476c685841709d2101c0758caf1e4e17bc09b800b021e04ac2f2838680bb00ac02c83cf20ea017a026c02b1c6a38ec009804d004603b46d880c301c2342c017805d0db61bec04c8d7881c301340708059005603c483a8a1902a2129c24480ef0046005400d8021195e4e7c525840481c301340778023002a006c0108caf1dda292c77940c381e203bc011802b1c6a38ec657840f082a073a026c02b1c6a38ec02c804d081e105c71c8d0b0072002c0898549134a135c25c8eec809b045c0158059195e01346d880c301c2342c01c800b022615244d284d70cb6198c60c84a709125552070cde1005638d471d80590b06004c040805101a2054c37087270376352c039803f1fb254fc0868bf10215030e0158e3500b2020465780c31c7a16740ca859b0b2e38e409980e11a1602ec0c88d4b08e63f64a9f8e410ff63b5c3ce94ed156e25aa070c03902a2095a061c04d1b6238ec02c8583002613743cc87051e56) (ReplayFast.packedGroup 6 0xaf415d833a87c7199c3348bcb19a10f86335866d021d0efe35686af09550d4e33591da8387070c663429d84ca0ae414e41e9801607a2113c549044d081e38791eb0b7654f20fcc67106621f9c76d87e90e9e03d480e91911ec202ec1a981f9040d0b4e0fc830c8183030414082d2877b0ca462e43bb86621fa43a780d3203a252a1dac00b248a034a1d8c21912090ebe1828906813b07d4005809d0f490eb650e863318390e9e60b85d3189108560fa821484ff09fc7638c06871b06d4021413191c204c208cc79f0232138a1c5c74d24bd0e1e00580d2870b2d8c39e4381a5d61cf21bccae9203a06da1bbc0d313be30721b7d10f29a10d9e90f8164842b08543d24361a4fa1e9216ac9eb05aa27b2162d2930589085680e821486b70d6c19887e90e9e095c482435b801629645e887a4866303d4815835b26d60cc21adc35b00ee03d48158a3106c203d481590ce86c30d6ca8c835b00ee03d481588c501ea40ac430435b81ea1a6c8158c270a1a2f521a3c347237d001e0038f0c86a7001c3064351800e1bba1a7c00722d10d1e00386c88687001c37c4303800e1bd2153c0070ded0a4e00386c6851b0724acb890b08fe26f20c9d0011ec605640c98d4e844f2e3c5c8420f8a86172a0f8cc49039f4a746064173944604763198c4c817f33fc54040a18be6187a04fc00b017d0276942813080e311fc489406f8a1e055a035c26b03e23aca034cd5d04d60dcc1d3956a8013396c0ab400780d200240b9806b0fd2001c198867501ea1a6c149888d039e0d1a034c20f001305cc03587e9000e0a4c412817300d61fa400383310cea03d434d8293111a01dc0384007907601ac3ff87e902e601a433b8697115e0df492d91f70c6e001c2f485eb00de50747658012800f01ac3f4806902e63b443bb875b0012001c050809d013e18f43e88fdd2016089c19184dd123e0472037c17300d61fa433b86970eb64a442f58a8100dd083e31988a280db07d4074404380864a22035c06d0e3201ac14641cf82e65464038c86d0a1a220a034c173054e01a44518303065101a60b982a700d2224c038902b115d01c6005883302e601b403880f50ab2040441d81f50426208c92f86350e9a21dc7b183eb06b501be005882e80d305cc42f834306520a9c034806f06ca228c41d86690cee191c0e7889b114e559491086190b661a6444582090432177c28488f307d222020e7c173068620ec33b82a7039e1a5a037c00b041e05cc1a1832900da01bc451884d06a624121a1c2a702e60c0e14988ae854f217c3f48763054e05cc34988a3032a21348f78334854f002c3f4874f01ee20cc7ba883a851b05d440b425783ea0c4a107c0d302e5082e13581b5041d02fe03b80be83bf043c3358dca82e70a9c42f81df02e6208a0efc00b1066077c44d88ab0c66082c5c988a2841720ec40b8d3d0e3a1dec38d8f570362082c92f41df915618cc181417383be01b4038806b051a225c40c817306a2220a0b9c8ab02e60a3444f86bf1032077c44b806d00e201ac2a48257111a12cc1b3852c851b05cc44d88ab130e22ac35f881703be0a9c036806f051a216444783430d620dbc1b48005105a211c442837b0cf61f6c1a7880b0aa24d944778395120636fa1a1c1df11562c9c1a1428d91561afc40b866700da01c40358361051a18c444380050d66152443e835186ce345a146c8ab054e0d4403680710a5e1ecc4018561096601bc14691f7265e430c1b9863710ce4d9441c436180da01ac1b083678f6a1c7c0ba436180da01c468b852f06c20014445436191561afc33386b3164e1524437435b9a2e22020b9c817054e077c036807100d6002c1ad889710ca20dc69e81b10e3605cc7ab84b10966220c44680771eea20fa1adc06d00e20d6c69e87171ec638540ef889286b70a9c42f41df915e0a9c0ef885e86a318c442e41df83be01b403788171a7a1c5c800903506a221dc318884d0086228a1acc26b1d6635742988373225a18aa1a8c06d00de077c40b8d3d0e2e400481a88f71099077e4558667054e01b403581df1022216c35f85431b3a4fd4421882923de1d9c38e817483bf22ac1a8836911ee010c0ef88730c6222621a8c84d11560d441ac88331612226a1acc8ab00da226c9b284cd10750d4e0fa922886a31afc44d43478c6a21e21a1c63110e10d06119950e86071a9430e88a2854f0cdc455423b84d625fc2be8b5b0c55079e3358921199d059e11d8a9082a7011c9618971131502963358005134a5174052951907d216d408394b701de03fc91984bb02cd041ea5a86f30bea009a052c0a500f2040c4b4905328ba269403b8005096a19ac083868b0b7627840f39375246a2c8c1844107a0ca02960818077020e01cc04580a50ade15c405c8851037a1964384800b0679029608189a508ba12d425380a509e23c543458690820f040c00285490cd6119c2ca85490206119ca2e84b5165603ac11991010c5a09a40bd4103aaee040c796815300ee269425181d1020e419c153832902ae167c86e89d70a262faa153c90111a223f4153855726f2273c57692b715150a9e49d890f068633e2081d5770606054c03b89a5054e419c2cf834102060d0e31889bf16da06c45f74341a0ce041c4d28077065203a44bb81f506261d3476d83410942275a1a0c37917d62f9c5fb93e915a9))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac54080e0807b002c18f83290cee1a4c45089dd062a00f434b87e90e9e019a01ec2ed06fa19dc03885eb0c7618e454082af0eb606b40d3874f007901c61be90e30ffe1d3c00580678d263dd418a403da5b60a4a001c9f30d260c545a789f100ce2be43498315171a27cc3388003230600f405f40038d2627cc5c68315169e2be44f88003114219c416782d100be00f458a924d0ffe09dc55c403d84461a4c4f98b8d062a2d3c57c800318de16ec4e1860b0c6e302401e8c390e9a140430a8b5280bf0614157832508f218f40c087bb054d000e338860b00be0b3416880710142000c05e8a8080cf2be44508b8d00ce030402fc18f074617ac02f40c18ce2182c1668071054a02840c282af064a11e406581810525028630582230bd609440fa924c80e33c449b8876503ea1d745b8825080cf19c463785bb00ce0bd412d86290c6e49343a1818480cf19c48c18a5f0ec2461423c81dd04bd017e3bc875d150100f618a8c3915f227c41fd402f819e06cc2c9402d805a017c66680dd007a0f840ab8ccf005e11f4664841519a2092c0338a0d2011019e652802d199e105466882450026076c09d803d0ca6194432a84d906a6327c2788225198e068485c862880bf055c667840f005e332201ec067005a017c664803d15b1017e6688157082a333a02dc40f02ad00b60ab80a100b6017c334866700e2320c0168c890182094c640861f0bd230d4a738c7e818319a43358071005a32241e292b8805b00b40388c8d081e323a038c02d00e20304a4c8cde818301c4334866b07e600b402d8cb301421ab41e294e7257252fc64c8ca90bd230d2038c0a100b619a43358413083e030465b8cb107e6539c12e904b0882325465180711971030620980c1180a3324335825c8183028420e805b00be19a433382530c3e32ac2f4841d0826525c39686e919b219a433583f3088246cca738c9a8143017c65e405b805a333402d805f0142036c12c405b990e0284016805f018232f411f8cd100b608c460281e100be330406182750cda19a433380e103ea194c21c8e4f04d6096c1478b55192e4dc416d91588187199c3348c710d5a19ac336944923e2332423583de818302843298ecb289a18a2050c0a10bf23342050c05f197a028401686690cd6055c06f841f19ae36dc30283f329ce01246708441193201c465440a1805a19a4335815701be32241f994e71b6e18142208c7f0092324c640807185560d3202dc65301ea065c3f6402d805a182c050805f04b100b601680a100be19a4333805b0c3e17a40608c85190201c4644847d0be617e46498c83292e30d43968c7f0f12035c22b84a5018e322a038cc81191e017c64281570d5a19a435786670cd60fcc22e8441140e0a8463f8071050246cc24e849f119a1baca42900b0172525c1638c82818302840ab80c11956105c0178ca6818300bc0ab86690cce016c30f85e90be617e40648417018632c4a4b872b0db60302064c47d00be330c6728cb505ee30d43968c9b0f12035c22b94e7094a337466c80c7888210b202dcc9100b6338a061c05f190a105c65f402d805a017c0508ab48183199c33594710a321762038c1570cd608dc5e7405b82ae038c017c04715b100b601780a101b63244656805f198a338c77c80e3005a0ce40618cba805b017c6488cc5195a33546738ce9018e00b4154818d08f20d42017c653298200bc403859b00be1abc35383b913c500be02f80db198a32440508cad018e3be466d802f1942016c37186cf00e2094a02dc05b01a20322038c05f198a33541d082a90cae1abc8f082d7018232ec13a8c9d05821cdc06b807106b9036e33486670c3d00be0178c89006a3202050c0a129363322050cc870386055a033c6690cce028202fc05f033a019c0ab81e7039a122c82b812f1911019e02f81cd09161c3c15f86ad01b6019c5738ac905163efa06dcccd00be0734245905703ce036c0ab41e783ce093466841e7833a321a0e6c65300be1c3c313419d82ae06740e1c417199d0676356805f033a2b24a738cc8833b19a433583f31992055c86c8413199904be20a8c8e81c7108420b8cda8193336420c8ce2805f00bc0168ca680cf090412680e30192017c32986510d5e3bb4387847d2012009400c860900ce0afcae1920512923efc7e593aa81bf10642088c8c8193017c058801f0809017e02f80df0192090c66888a505762ec41df83e081930af4201805f019244044d540c9857a055c06f805f015a04bc09d83bf05b2333406481cc825f0cec33381e681bf017c15e824d19a2100c45289ab07c222940ab86690cd60efc03182d91b6e333406dc4111991017e06f86690cae1abc333812f00be038c2f683930385032612485e9190e004c65280c920a21b6c2f9872b22f6334a02fc05f02ae09346668c87083a333a02fc12f057a530c5a2805f05d2036c0ce82bb82ae07366688ccd083e321a02fc6530ca202dc02f419d968a530c329865101c63ec49c882e8825f04bc06f81cd03420674328865509e1073616e839a825f037c33486570cce35740e140df81be04bc15e86510cae195411a836b2901037e328865705760af432b83e301be08d499e81cc87c70af432b8667046a4cf41f194a903cd0f8e35686690cd6038c7e180b1140e129219dc6ad0d4e253ca4342bd8cce19a430f83e28577) (ReplayFast.packedGroup 6 0x1aac07692fe80cf00b42da83710bce019c06386b2819700b436183b722ae3eda033c5b500cd00de0478045005a032c04780d1006e001c00580cf0b6a07d46e5866f06c103460038213011d033e0658037011e002c00381570a32239c06781f5042604c2067c1570a32001ca5a80370c1606ec9e9850519da03bc631409d813a023a065c31b000d00de00385c9000e52d4047803707d2176c34888df012f3cbc30084831c9100de065808f000e025c2a484d720ce197c25c94b5006e078c5b34097800e023c0ab84a120ce167c109809721ba275c46040cb811e086400340c99c5235aa047c905000d015e2a38014800f0ca4003800315f1001e0ab80c9000e023c02b832912520ca406787e924020eb202bc08f01920ca434981570196146447a80572349032e06480cb06522b6a065c0cb01923e3c3f4874f065200b42a4954d2505032e19480c9011e032c9398329019e1fa43a78adb1e72487c00a832915e22abc978855706ca19341758e2c819f3e3c586408f811e033c065c4b71ee6032c4b4815320cd033e047832902ae033c11b820f16ed033e064921f065203249228ade811f0ca406780c902ae2bbc04740cf8192055c0678329011e140461c40cf8196033c0e486c327f6032434989a515463bbc880934902ca46940de8bca819f001c064869302ae0c5c28983668197001c458408f8d260d9a003c329011e31740038693019205940ab851323423e3a047c02d0d860db4359808f03ea28ac064832902ae4a6460e40c98652021c54b40c78b6a1aac06580c927a6358ca5a8ac3018e00b43459374818f358c2da81910d56032c06493d305464b04a5a8ac3078e00b435586a9296a16d497b88f325260584a3480c6819716d40c88d63296a16dc21b870125820d8c42b8356819316d40c88e990e79031e01683630afe4ed43238554818711344228d7f053a190a05fc2ed06fa1d4205dc51502ad026617780c080d340ac3f9877d0fce3b6c3f48763168e3d841e09191207202ec0c382b1019611e48084067806e066c13690d480ab0df43a6874f1db61ddc8fb8b250749005602a8173002a185c061405580aa005403386bf18a9019e02a8c55002a019c04c80bf2a49019e034805500ce3152061c05518a9019e05f800b1512019c3d68c5280cf00549b2806718ae0e5433c8c4d15d62d044f885b106ea1d1c8f9864f100a30b473f84db0d7502fe30b801480e30f740ab405f83ea241202ac05f00aa3034089924480ab002c038832906621fa402a80e903ea466c5384055817e015444a85ce80ab01544a040bf80aa2504061807106520c042e280bf02e5030e5a0805f00e20ca419887e90e9e4074177806718ae2df4060c7f30efa1fa43b1939b207253c4499407180162a2403880c12b52030400a805501d2087c106889516ce2502060c7e500aa17244a0407182e601c402a893f112254942e7830106621fcc05f8747167d02fe4b48cf080ab01540ab40a1a46e0cc202ac05501423152042d1c706d209ac06a928b13cd01564e6805f2a5614640428069035249f458d90450d32487c892912703ea0aa43f487e70fe20bc4179819f0e321e7c3858147029205141018055031205bc0ae87110e2a3f5c7ee8771060604841c18565232d021628c952b139a017c03383290c260cc42b387e90fe21c643a7863323361c2ca5581f503fe067c04281a916f902160a4814500aa05dc0b8808503061c3437340bd869a05da050c9cd00d2005402f936518ae4b545754015802a31240058a891682019c5be89cd03624c9c62b4015802a3122034c06716f900564e6801500162a240338b7d146e0df462b401595d60054511811d00d202844728c5480d30054511806716fa31244e681b10142315462b8b51185a19ec0ab84fb0b1e424c3e1863306e61e8c62685b524464aea00ac2ff002a2a349238eb2802b315c6298679017a1aa41b4806716fa31244e6889505fe2c1c1c6826b00d20e3c1c88fd516a200540118077129a549205ec0a1214a3152050c0a102e600b403386930d8a02840058d9d2a4a3124069854d039d02860058a8918ae019c4e681f118920cc43f887c516fa16d40d892cb201a30b204cc02d2b41019e033833718aa03d462b80a10016026454440a1812a019a04cd2551681019e19b806718aa01c61948c4c80cf0cdc62a805f00ce03a40fa8aeb11c2182ca0f87e480cf017c5758067020215641f581f5181a055c286928480cf0bb434e405f80162a2201ec1d7137500362e1802104e20c141d79509250d000e18f832900062e32003c32918e5000e18f832918e619dc1be803d00061a5c1cb91ab1b261f9c3f9847903021d643be83a30556032c0334003863e0ca4005805f26a21de43f58ed10eba1ddc3a787750cee026431b9185007a0df434989dd1142000c637831528360bb496a8f0f29562a041958a2907f607ec0fb82b503160034003405f807a0df402f8ed10d9a489c93187e70556060423c80cb0eb2019e033863c80bf01c4305831f0652002c01e837d0cee1a4c4508c6f062a28a42dd82ed059e0b4402f8223014218dc6048c390a020fec30a838a8143002c349831505063de2038c2cd001600f418f83290d26000c637832f0629019e3b987bb06860d3c0278322807b17a41be86770d26002c01e809926a21de43f5875d2056)) (q (ReplayFast.packedGroup 6 0xc4c3ab87f30d2e040429485b50d8600dc4ba81c908aa26c202fc0cb01e6017c1c3867124f903ce06580f30183055c06585190a022b8402f83310fd21d3c06585b5076252d41c3901d061a0bac60381450322030447f40f387620e1c338828906fa1d943bc8801074a496c8fb81a50c6e1544a0e8e49094e096c766890503ea0824470860b02022cd41ea8eef058a11641fa40cb81960eb2071c54b011d032e08983b4818309c49e8409d80362fca018c0e90062022a042c01b06621fc43e288bd010a01dc5cd834b0b1e0622042c01b117a00544a380848133152c098408b80362d3a033c067108a543c1e983692a1e09ac0714085940241640c4406d8b76530405480b304ca1242035c693103e0c52034d5730029006e318801a801f032c007401b80d2006c035819516d501ae0348693165201ac19a401b803601a45ff406b80d20ca407484df0661006e0bf801b070e40ac17780c126dd006e00d80691651006e1cf817f00d201b42e286930036040c135832905fe2c1c7598373056e0e5c31b851f1afe18ac32f808500d600549188be480d70bfca62816d00d502162a486d480db0ca403680850116026403481b6813319c400d83310fce3b6c3f487af00d20bfc583826b1d660dcc0aa84ad056e18dc2a8851f0c56109c68b801506b20584074897304361d4c21f408b80d22aea036c00b068a0cc43f4874f00d217140368378810b0424034c06906520cc43f4838703ea466a034c329003601a403b8085298a0da417f826b2a6a06640458206810b0e1c0348329003601dc19887e90e9e004404281051e7203fc18782eb109e009c767814913dd02161c3832906621fa43a78f39013223fc0ab8519070e0ca419887f30efa1fa438c80f508822c444cd81a922b605c48cd40698036440404c806904d602144e38431062245d4315406981320e1c19483310fd21d3c00d809d002203cc5b9806905e20b4a034c01b065203d419887e90fce3b6c1c380f3031610cc88082750b8a1a4c08683d7229201a40468857001e157a0c5c763002a2cd461382ef0ce24ecc7b09191052e148c1a4410d81e60e1c19483310fd203d43e58b3505de0304613406982ae03d411b85010976302c52e887b00d103ce247815706520cc43f7878501ea14341ee8422813b0ca41c381570132027419887e90f2e006c13a854b0a8e00542e9887f166a309c1d381f916e502761c3815706520cc43f487970e9e006c2e2809d002a174c4ed40bd88ce2724231409d886610dc4e540998036440455383290b8a027404f8098813b006c1b682e1053209941948bd90d26440407a85c5287202e4188861f1c3a49fc12c832901ea1a4c2e2861f0baa07b47464099870e0ca419887e90f2e1d3c0c5838706520cc43f4919b03ea1d3c79c86930882006c04c89c512562cd4490818f28662dca04cd29d070d014e2a692ce803718cc00d800b06520cc43f4874f032a35c201ec53b002900be8ec8014803718cc2e2887506520cc42e2800b00360eec4a58989013228c200dc32906621fcc3be87f10f8a03d42e2863300a6006c4b088750712208498485171f0600bc6f5915d08e20aa40c682928037014c2e2801b125e18c419483310fe61df43f487190c6628144af83a507520aa40058a91017a466a00dc32905fe014c079868f007a51744d2801b02160274827833e807b00f400a832906621fa43cb80530b8a18cc1c4810d143900f6079805327820554829832906621fa438c85c50c6223b44658931007903ce2e28053032e066c7b9819d001603ca0cec5c501d201140058a208337002c319832906621fa43a780531312066c12b80e883370054507844106520cc40cf819d12ba066c4b2419f91b6066c467419d86621fa48cd818f16f2066c505418f86621fcc3be87e90e3203d40c7419b8fce1e7c61e40f3aa4e12dc4c180f2832f18cc00586f106520cc43f480f50ea60b520c7d15b035205c60b883a880a7063c378832900a603a4078d101063a173a029c1970652002c2e280f105fe014c0cd89e1062210120cdc5c50652002c0788a570811065e005832903ea0cc43f4818f0c66466c4f5419194ca05120c7c32906621fa43cb874f0d460e1a0c5c6a3182d06265c1828718c1061e1ec8156830b13d40ab418389664acc86187ff02aa1ebc4da857c830306a40dc417782b200520b9d0ef045248ea050c1f5014105c61d0844481c3134c6ef4017802e03820b7c8550b5900b6016872082cb00b42674117805a045a0aec02d1e65003e016800e82a700b47924149805a34220a3c02d154905160168862826300b4aa6412f805a4d12090c02d29f1047601694e281c700b495540e1805a3ca206fc02d25a503760168d9c81b700b48a840d7805a07aa068c02d21d5033e0168260819700b485740a3805a028a04ec02d0795023e01686b280cf00b4332403b85fe010a01bc03b011e07d400580368077001c32e40378d260c549b4927c800f023c00380370076019c109824b0b6a4f5c4d0809c80cf023c01b800700ce52d412593d32b35019e0478209000d00ee04780070412001c04780370076019c06394b52b35031e012801f16cd019e01b808f0a924344a5380dd0b5a001c0478037048e152486894a7019616d43a5803b041203748bc800b2a4e084c12580a9277a0e1403393631586) (q (ReplayFast.packedGroup 6 0x79606f93ef00d50686028830e8323057455381a102ba0cdc00e8099073a0b2c161941d0291057619b80290d8642242cb815c81470cdc1708029066e028c1708149001626a40874147866e00a2051c1e505be28642a481470a920b9c36181911c92028c6e085ac828f4274139814683cb0cdc1708148829f031c01e41459d3a14946e14007800e0fac77c8bd10051001e00180071df222942e881450292115422e85bb0c5a259c553825b013a01ac19a937101e1001e77c88a5188611f405f84a10892002c2a683e508aa0fb422e8315239e12d40a485bb0c5a09e44f087c904d20c2407c806b01be566c00381b8825b02fc76480f48203065c01e40aba6c61b7c254408b8d4a05fc0458ef11a3e3a9455f859b0b42473c0968a3481173a7c0458d1f03ba3a92045c6a502fe470c06c808b094e13b43db408ba6ba415c6ba8ea9015617a424583c51d3e3a9425381dd1a3e470c2f1814f0276072400981e5255a366c36f84dd149a3a0a042c101010a154c04541eb836e015c3f081b9007a008469d401582aa00520f3c0c10079078e02b81b70375055e209815683c310540ab41dd883a055a0ebc42102ad073e2818156839b13ec0ab41c38a0e055a0dec5210b0105ae290816a802b14f400a41bb8a7e00520dcc541002906de21b8014836b10ec00a415f82be00520d9c43d002906c62b68014834f15cc00a419f8aea00520cec5690029066e26180148333131400a41978a8a0052073c5430029031e25e8014808f011c0734097812e2bf2012c0c72a4d007e00f80248237450408d419589e61e82063c019018d06462da838082f715340bd418f86d2285a0c6d4c11061034ea65883c80eb52d40da403780ea034c1bf803683170f6c0ab405185de0bb40284183a54208ba02cc369001a01e4046802701da01620b4c6370305009601281688007000c638418980060e620bfc00312a905de001825480c3000c0304171800631da0b7c00303f905b6001934c82cf000c17e416180062ab2014c0030051056e00188d28293000c865414580060eca098c0030c0d048e00182208227000c264410d8006056a084c0032739040600192d081fb000c45640f580063102079c003186d03c60018b9481d3000c5fe40e18006276206fc00313c9034e0018ae28197000c51740bf800631a2050c00315e902760018c7c8117000c6224085800631b203ac003185101ae0018b5480a3000c559403780062cda019c00313f1006e0018b008023000c612400780061b4c4aa40038006001c001801b063600cc17f801b0022000c074881d041208642da8ecf2596003c6b5401b8022006c514803300a201ac0088003000e00dc43a838706621fa438c801b13ba0604078838880d7002c06980030142001a028c011116100ce0018007000600cc18d83310022002c035894a80670cc43f4874f0022022a018c0ed1d6500460198003000e0cc43f4874f002203a4109800b00622ba2019c037002203a41098003000e1a4c0818211040a0da4a638ecf00a24d7401984d680a3000c00880e9042208141b48007298e3b3c17f800e806700dc00180110d2603a41098103000e0cc43f887c502ae15242a2949316a24bb404e40118006001c03b80f50022084c0198157003624d43498ea5047e1d1407e855e8067000c00380770022084c10280330036173c03a8f73102a531442481771b8900ce00181570036140444485ce8023000c003807702ae006c05f8033002224d2019c0030a9a001c03b803300f62b22019c0df0006001c19887ef0f0a03d40ab854d00160144042803307ae1092042c0510006001c06f89690a9a0384a68937b0196002c2e78d571a3608b437e829103e65164a0140518006153407094d10196001c03b80510dfa2b2414a8085101a173a042c00b0006037c2a6803301c2032c06e80bf000e00dc0b795b310d20212070c00312d2001c03b8eec8023000c4b480bf000e01dc0ab801b0a022224008959a81bf000c00380770a9a023456440cb8006001c0798235299e032c1f683e526f601dc07e8003000e03cca6780cb07ca02fc2e780e101bd03ce001854d000e01dc27c40cb8006001c03b854d0e1e118c4b48eec818312dc00a40bf8636000a01bc03700060254003408b801608540744037806e001c0014037870e0cc43f4874f1e7203dc0454003806e048c001801b12a20e1c98680be800700dc09180c10006032c01b8b7b070e4a741de40cb801600dc5bd8387066202543f4874f253a059a001c00300362be406080f50016006c0ab850d06ed030601b801b0246307205fc01b1839017e05f8587265500de01b80cb00be24140fa83871a4e4a1202fc0cb00be156410c820903ea00dc07a85b5114a0e1c0798c1715ca27d43388101061a193406086990fce110c31a8edb002a2dfc568410180be03d457280370d261d5c3f98ac71f1d03ce065805f02020f5c01b80f50d2603cc3aa87570f361fcc563932081e7032c02f855903ea0c4c1c3405f80be0cc43f4874f01960e1c2da94b5076203cc0fa8209061a0bac0a2835b1ad503ce48280ca80bf2b84065890503ea00dc1c3929d0626494c57b4037819624140fa8037070e4a640ab4037984e017c5b980370132085a01bc0cb120a07d4338838706261d5c3f98697126e032c338838700be2dcc00e890503ea) (ReplayFast.packedGroup 6 0x1360248182809709ac1b4827b1aba3cdc05490b70596294c3e4862b009310d402c402d866a0c2c03a803b013a03f418a836904d601d4105947f02d203c431b81f51ef2006a00fc1b70371001e016833501be006c00f80070195011e7ba86ab0d62015404e400781e23dd43a787770eaa1c743a687591db613640c0816702620274695809b06fa19f48fb925b1fde001c0d683a30ac60ad414290e702e9007e1b2801f0d86038c014401f866a00b400d8001017e004400f81c3065900ce02b81b708c500b604a80cb066a00b406f80f10c66000c019817f035208a40c0403385fe1a3c0e380cf15f900b606f80f1017e044c0b9401f829200a42da8069036e015c0cf81a7212e3c74491868b022d001e03481b70aa21efa000c0010096000c25a800707ae062ca0280e8800f0004024804b0006011c019800b0092012c000801f17961a2c452860b008e12d44f080070a9a25a4a2992f70e7618dc04e802d00d619f43a6837f225d001e00584b500960124000801f17961a2c53780030c16269c18a80e902da032c06f8aff00fe001c6a3804d1a91012606680010096007c5e588a50c16000c02384b50a9a50144b494530092029404b85cf063208141ca8109037d0126000800b000a012c00f8bcb0d16229402382e1011e27842dd88df172e4bdc07782690611007e000806100ee05fc00f804b009205bc3a280bb13c2157a024c01f00f601240008061009612840b083f71d3e100430f407b80020344043807702fe018400f84b5280a03140228f4080ef03fc045801f01fe08141708005222a173c066406181fe00040528b7b0321007e068801f091e035c000800b062a007c247804702c21534030817f01be006c05f809d00ee3dd405d807b0eaa119c3e2957b036d0186000801f02c2123c2a680ff29a200140308d0281af242c01b40d18002012c0a4808b809600040818005014a0f22030c0d71639007e005801f009612d4066854d00c2340ca29833308aa042c24e910104662c7431689250d160342030c105003e012c0008047011604241ca8061014a03ea030c1d500c2379a045c1050002012c066854d01ba000402589a528ba022c72189e10c3d037636280dd0291042e681854d220e2c7407f800501ad041606684b5280a007c066845d00960004912814881f7000c084839502da384a06bd11104d21c2414f845b0c59007e07d804b019a340c19984b50a9a514c005801f0002011c08294d10e123a7c06b87f70319041607d80cd0002012c74f81490096340c19984b50a9a514c000800505c20dbc14c861f163a07bc09740fb80160004023817f01f600dc07f8315244a01ec03b40ff8002012c0a440fb800205fc00580fb28ba042c075807c819b012c000815a812f07440308df31bde001c02680fa8097546400080290426012a03bc01b017e06ac06f404b812e012c03b80cd287e0fa4910939e812f012c03b80cd07d212d4631809727bd03ee0e880611bd9035e1ca81091cf90316250816100fb365474d8141027e34647968dec8097569c03e8005009501f603e83eb07e203ac1f48107000201f41f5802880fb033403bc04709aa01dc2f290b10cb216e42d991012b361b4419e407780ee011407581970a9a1524000800b021604a447885c709da046203bc0770a9a012a03bca2d09aa484a025c001005100b6001816d062a497c00d400191ca0874abb84b50a9a514c3438001001600b47a084f0805b1a1c4b4802d0a9a000407d84b528a6002c19381de805b011c34386bf2856114c51a4001a3e61eb403b800504ea03fc08284b500161a1c19b8047005a153400f8d0327be441c094814b029a05ec87a81d9040a43b45ec829f0532035c03e948f13ce42dc23689d3022a06e478f810d02ca00040258dd71b9a36bc6ec858904dd012e02585251c123aec72f8e4b1b9e0314159901082cb1914694410d82ca043467e8d0119ee162c137410d809607740868db51b72373c06282ad202105960b2804b03ba043406280010a4a3ae41008e5c82cb1914000402d808e239425a868721ea1aa40668077066e0414005802d01fe00140b28b31047501de47290f50d520334abb8077096a002c472868721ea29bc35487ad23e603fc00f910727be05ec0a680d7049d01de87a86870f5a12d419b80ff020a530c55e807702f643b4705407791ca22c2023c047172601da086ce071c0214946d6407780ee5464023407780ee00a2023c00b008e1aa487a80470a9a0432023c1a1019a1eb48788046821b01dc08641a180ee05220b8c1710cfe3d720cdc0df02fa00420b4d303053e0a641718cca828b05142d34147890e250a0a2ca51037904b60cd81b303710466250816101b7051474840a39ec63b6c2dd80bf01ea04b421386270c6e4acc04e4081817e506c0b4809c80a3039c06d40178b761c040f587e12442196c33180c1002d00de0058337062a051c00e854b0d86023c1b28191066e028c0bf81a100a21d343ac801b023202040b880f5223e1a0c01b81a593520522040c08101e904662a586c3011e0d9408c8da303c904660db814e810302043ac8051223e1a0c01b81cf023206dc0f34119896604620a3c147032328ac50c40338c6600ca04cc09902bb037c03585cd01e9028e05183370d8605742a581911a820edc0d281cb0b3602640d78335036e)))) (q (q (ReplayFast.packedGroup 6 0x299404980db0736006c0b5401fa0ca02bc05980b7080e0f448f5401d80061eb40058019021d001603e8003000a00048f98e9b00de02ec60b4005800a45846f64005800a007468c40058006002c00f8ded02763a6c09f8d9501d61f3c00080052b564a6ca2d80ad0479007e06c8262803b050c74d401ba5ee099c4594019800a00049ae8c46802f00245304015a3e6000a008c7ad0005003e30e8002801b4bd42504009866e000a003c0cf02a64f7a002c0030d523c1c001861d04fa001400384b900020022002c54d09a21ee43918e73000a53ea003c00120ea135ca0280068013000c30d8408800f000c00586a91eda3c1c3d68689000e1b2c125824d1239001e00183370812102c17d9526800b000ca2986a90032000401c8eed0812186c001869f0d0a0022001c00b002a000c003800f0b6a486c00880fd0a92009400282270042083428f8269020e18b43558147036a56442d281b105362ce415c90e127f50016002800f001a048a00ac003000e56a400740118016001404e800f062a003406f80f1017e27f4035400782b60cd40088005029200340018001013a03d42b080068023000c00880050292003400191d70a9a002c00a80c1003d00560a48551000a003418a8007800600040ae400580060014361800706ca025437e801c800f0054001801b018200140038001002d0076000828d006d005e01b801d20ea242c1468455002d006e0138335003600140018001013a158404c4027800600142a486c3000200dc485959703920a3423f814515ce070200dc003000203d200ac003145600160018001000a009c00a801b031203ca00dc09d00520054002801b01420dfc45c80e08037006c51e80de8053009c0354015804e00140038003002a000c0008161017e01ac04e80f500360734325401586220052013c0070006003c013854d220e16ec13588452a1e034c4e382e525ee01240908052804f003c00391010b76543c001822f000203d404081b302b652dc379400f800e000c0d28028800b02540138161000e000c0008031032e0304007800528d20172007c003000e00c4346800100f2003c11a8a7914e6058c903802e801f003c0014031804e12840018001010a04f474e4027800e000c2a691071406000c2a691070292027c0a48007046a000c2a691070d1a29e4539831100da049c4d683aa802b153400080c1036e0174008c1b70009001e00180010812001c2e08003000239ba003c00300021cd2002c0c10201000e00180290016001c001801101e20034035815b013a001400d82c90226039c18a802701ea011c00a4005800a03d400580278006027433d8011001a01ac078837b02b616d418a82f51e72096c3a6931f0c5100160018011001a01ac0ad85b5000e00140639399062a009c0738015802a023a013c00d00d603c404e80bf13fa037a008c00302b603dc001800700a202fc07480110036061c0e1808716de0c52003c3350006009c003806a804f0044258800301d2056c021803b05f2006c18a818713a1001e0cd815a8007001c0018011029201c40198087154e0c54018803d00d6009c5b7801a807b001c001814900662a9c0188087062a004403895168067002c0038149001a01ac0bb8003002201c418a85f12a2e28e40aa81850062015c0db81bb033a03d2013c0950019005606381770d8a17c40ce8014800f037c008802700160c5401f8007019601ac2da82ef008212c40ac81930e2e1d340998174804f16d401f801101ea12bc022854b004e00cc2f2809d0ac200f431b91e70ffe1ebc293842708d22b4c231403d807e004407a8045004e02742b085b50c4e109c13f87b10f46061461e4033807e004407a8045004e0f5c0c28f4b0f2a3d8c019842724f20272019c0f507ae00440c28f4b0f2a3b6c01f8045004e392431b91e70139009e2a585b5296a06dc019809d1c9218b40c283d707ce0fbc33d863704b63d2c3ca8edb20021adc35c855103c600f40aa8199004e09c403581771a9e251418a404581ea004401f80bf008a06dc724863700660f5c0ca809c806706dc2da80570bca00cc5698468808b3b5400885b5008a0f5c06485de808b02fc07a85531e961e540518170807f52d400880750016037c035803f0629010606381ea807f00fc0be8056807f16d490e8f3902fa1d340db90010c5a096c1348d4f02aa04b40dc8199004d00c605f81c3002100b61e280bc801f00040f4400d805a0bfc759800d2a6a03b4022800e801b0034016400f85fe3acc1358369257a4a2c88085fb0682393c088800e801b0bfc759826b06d24af488080ed031e00fc01385fb001a393c3468066805b012c026936304d644041b4802d238e294c020800d138e4bdc0188026805b012c016903101aa056a025c04d009609aca9a87c9216e04dc79b404d84d60da44bf886711660d7c310848700b209ac4598305060e219c4bf848706d20d7c880804d00aa057c030808d0455018604880191285015613588b3060e219c4bf848706d20d7c08d88f11dfa06dc529404d84d622cc183836906be01a44bf404b84d644041b4804b0cc20c1c316805506be01840268069814e022447881b325ed018613586610c52211402cd10106d21f2477e82e301861984135862d0236171c0af405584d6012c330862d22020da49b18355130200bc02680c30b8d) (ReplayFast.packedGroup 5 0xc00a90088007007400880190036003c00f800b002d00060018031002a00840008c6b00360df45794001800600c4000800f0016008c6398b03184e00ac55040238062000c000800f0016009400e801f002f005c011802b85da070c0389118804b00c4015800300420dcc01e8001000e003c1be837b15f22b8456b8ab10c66070c4fb893d049200da010c031004a000c008802d004200d4832840707a20f3c08e402d802200b4832840707a22492016c02d006200542478007001e122497c8c5c805b00c4016802b000200a43548003091e001c0089239006a41942bd846317be4ccc0e18e88805b00c4000801500521aa4247800f0022305c3198071144a524c0199065005a39e2019c031007a000c0088021006a00dc1258042806300449ae8003091e001c00880311bde102c853848b006a3a8c25393970b1231aa018c003091e001c008805b0816429c01a84a70089000e0018011006200cc032840b20ca54f405880b523d500ce9ae8032800700c401d80110016000c058874b008500c600888f90002002c01893c50f9e00ca018c01111f200c4003944f14ca04ac01c8245280645dc1e688be806700cc02d81dd1a2900ce74481571a35001e00380270065011624584891d161ad42c28c6a804f010400880268083004400c40078022001c020923e800f001c0024041802a102a003c011008605440208015000d010e0218d1b02ae15ec744404380b607742bd8d1480830044205400f801e004401e8b5c804f009c014800b0f8e102201fc185039a305a004c0090155000e11e8002807b5114001403ba6ca000a01bc00901a900d600486de806700240e94031a992000a017d0a5000500a687a8002804f1afc00140258d0e000a011c00916e500860048394803f00245c6401d80122b0200dc0091709004e0048134800f00240e8400580061eb40018e9b003a41940028d190106075c7438e9f0af64d7405a84890d0e43d4354814f01b623c4260812501f2001a002c0090036004c0108e17000a0c7c00f840b081202d436f802302720c8200fd065003a0194031801f0346189c88085fb024a0c9a010c0031d360084125944480434d74743824b03c23a7a00dc003048a5114a648238800b006474d801d00ca018c00f81a31d420ad48d887311e56001405a802108124d740118e8703c23a7c1268e65003630bc6aa40218006007c0d18ea1056a46c43988f2b000a02d405881db009e419474888e51b6e3a1c1e18035068e47ac07285fa800b0074002840b29ee13640948179023e365200dc073003a019483282070006002403980650172122403190f507fa1aa47908463029e)) (q (ReplayFast.packedGroup 2 0x1aac5ec8f048033000c00a80270082000400280090026005c1be800f0022070c62e80711df239e200bcc6b0386309a009c001000a001c73f893d06ea0df490284490026219c5ab4015804e010400080050012000c0078af915e62c0c57081c300e218cc73f8e8913ee0dec0e2897f1561000e00080050022) (q (ReplayFast.packedGroup 1 0x11f4832800c8007000400280270012001c00180150082004c00b837d1bce00fc250800f0016006460b8a7f183a301c2c3805f0c6600a474081f5143a) (ReplayFast.packedGroup 0 0x44001802f0d5200ec00080051df2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31600 : (runProg 6 (evenMask 217) (s31600,get4 s31600 0) p31600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h99 h100 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31600 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R Z5234 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1805 99),(R Z5752 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2656 99),Z7474,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z268,(R (R Z4579 u56 56) u120 120),Z268,Z268⟩,⟨Z1088,Z5380,Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z5974,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),(R (R Z7738 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z476 74),Z4824,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u121 Z1276 121),(R (R Z5506 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z6774,Z2250,Z2250⟩,Z3427⟩,⟨⟨(R u7 Z714 7),(R Z4952 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R Z5631 u127 127),Z1574,Z1574⟩,⟨(R Z2453 u127 127),(R Z7198 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4241 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R (R Z5282 u56 56) u120 120),Z915,Z915⟩,⟨Z1838,(R Z5778 u127 127),Z1838,Z1838⟩,⟨(R u117 Z2757 117),(R Z7535 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4681 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1128 u118 118),(R (R (R Z5416 u56 56) u120 120) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6342,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7762 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z519,Z4853,Z519,Z519⟩,⟨Z1358,(R Z5530 u100 100),Z1358,Z1358⟩,⟨Z2295,Z6850,Z2295,Z2295⟩,Z3469⟩,⟨⟨(R u71 Z751 71),(R (R Z4979 u78 78) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,(R Z5657 u100 100),Z1614,Z1614⟩,⟨Z2500,(R Z7279 u108 108),Z2500,Z2500⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4368 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),Z5327,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,(R (R Z5814 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u117 Z2864 117),(R (R Z7596 u28 28) u92 92),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4749 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R Z5440 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z6514,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3303 126),(R Z7813 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z555,(R (R Z4880 u56 56) u120 120),Z555,Z555⟩,⟨(R Z1392 u92 92),(R (R Z5563 u56 56) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2346 u125 125),Z6940,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3525⟩,⟨⟨Z791,(R (R Z5011 u78 78) u127 127),Z791,Z791⟩,⟨Z1659,(R (R Z5686 u100 100) u127 127),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7356 u28 28) u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4461,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1047 u53 53),(R (R Z5349 u56 56) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1968,(R Z5842 u127 127),Z1968,Z1968⟩,⟨(R u121 Z2962 121),(R Z7683 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4787 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1219 84),(R (R Z5470 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2212,Z6686,Z2212,Z2212⟩,Z3355⟩,⟨⟨Z644,(R (R (R Z4934 u56 56) u78 78) u120 120),Z644,Z644⟩,⟨(R Z1498 u125 125),(R (R (R Z5595 u56 56) u100 100) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2413,Z7007,Z2413,Z2413⟩,Z3589⟩,⟨⟨(R u65 Z840 65),(R (R Z5046 u78 78) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z5715,Z1734,Z1734⟩,⟨(R Z2608 u118 118),(R (R Z7413 u28 28) u92 92),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4004 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z5245,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),Z5759,(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨Z2661,(R Z7483 u108 108),Z2661,Z2661⟩⟩,⟨⟨Z285,Z4600,Z285,Z285⟩,⟨Z1103,(R (R Z5394 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5998,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3048 121),(R (R (R Z7744 u28 28) u92 92) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4832,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1282,Z5511,Z1282,Z1282⟩,⟨Z2254,(R Z6789 u108 108),Z2254,Z2254⟩,Z3434⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1582,(R Z5637 u127 127),Z1582,Z1582⟩,⟨Z2463,Z7221,Z2463,Z2463⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z4263,Z35,Z35⟩,⟨(R Z942 u20 20),(R (R Z5300 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1882,(R Z5788 u127 127),Z1882,Z1882⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7561 u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4700 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z5420,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6382,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3202 126),(R (R Z7766 u28 28) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z526,Z4862,Z526,Z526⟩,⟨(R Z1365 u28 28),(R (R Z5539 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6870 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3491⟩,⟨⟨Z770,(R Z4985 u78 78),Z770,Z770⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5665 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z7298,Z2504,Z2504⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4400,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1009 84),Z5332,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u54 Z1930 54),(R (R Z5820 u56 56) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z2941 57),Z7620,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4772 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z5447 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6538 u28 28) u92 92),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4884,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1464,(R (R Z5569 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u126 Z2386 126),(R Z6955 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3548⟩,⟨⟨Z803,(R (R Z5020 u78 78) u127 127),Z803,Z803⟩,⟨(R u65 Z1694 65),(R (R Z5692 u100 100) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2564,(R (R Z7361 u28 28) u92 92),Z2564,Z2564⟩,Z3764⟩⟩,⟨⟨⟨Z194,(R (R (R Z4503 u56 56) u100 100) u120 120),Z194,Z194⟩,⟨(R u117 Z1056 117),(R Z5355 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1975 u118 118),(R (R Z5850 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7694 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4797,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1232 u120 120),Z5479,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u99 Z2230 99),Z6710,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3373⟩,⟨⟨(R Z650 u78 78),(R Z4938 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u126 Z1535 126),Z5602,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2428,(R Z7031 u108 108),Z2428,Z2428⟩,Z3596⟩,⟨⟨(R u65 Z849 65),(R (R Z5056 u78 78) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,(R (R Z5729 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2613,(R (R Z7445 u28 28) u92 92),Z2613,Z2613⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4071 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),(R Z5251 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1830,(R Z5767 u127 127),Z1830,Z1830⟩,⟨Z2674,(R Z7518 u108 108),Z2674,Z2674⟩⟩,⟨⟨(R Z295 u78 78),Z4628,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1110,(R (R Z5400 u56 56) u120 120),Z1110,Z1110⟩,⟨Z2032,Z6022,Z2032,Z2032⟩,⟨(R Z3069 u127 127),(R (R Z7754 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u74 Z490 74),(R Z4838 u100 100),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z5518 u56 56) u120 120),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2258,Z6833,Z2258,Z2258⟩,Z3445⟩,⟨⟨(R u71 Z736 71),(R (R Z4967 u78 78) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,(R Z5642 u127 127),Z1591,Z1591⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7244 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4301 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1900 117),(R Z5795 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7582,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4734 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z5428 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6418,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),Z7774,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z540 u67 67),Z4868,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1381,Z5544,Z1381,Z1381⟩,⟨Z2330,(R Z6878 u108 108),Z2330,Z2330⟩,Z3503⟩,⟨⟨Z774,(R (R Z4996 u78 78) u100 100),Z774,Z774⟩,⟨Z1641,(R Z5672 u100 100),Z1641,Z1641⟩,⟨(R u57 Z2509 57),(R (R Z7322 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩⟩,⟨⟨⟨Z141,Z4413,Z141,Z141⟩,⟨(R (R u84 Z1018 84) u92 92),Z5338,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u54 Z1940 54),(R Z5827 u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2949 121),(R (R Z7646 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4776,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,Z5454,Z1196,Z1196⟩,⟨Z2167,(R (R Z6562 u28 28) u92 92),Z2167,Z2167⟩,Z3328⟩,⟨⟨(R u74 Z583 74),(R (R Z4891 u56 56) u120 120),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5575,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,(R (R Z6993 u28 28) u92 92),Z2401,Z2401⟩,Z3566⟩,⟨⟨(R Z807 u78 78),(R (R Z5035 u78 78) u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u54 Z2573 54),Z7368,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4523,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),Z5365,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1986 7),(R (R Z5860 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R Z7719 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4801 u100 100),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u57 Z1244 57),Z5488,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2238 u108 108),Z6753,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3384⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z4942 u78 78),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R Z1547 u78 78),Z5610,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2434,(R (R Z7178 u28 28) u92 92),Z2434,Z2434⟩,Z3611⟩,⟨⟨(R u65 Z856 65),Z5208,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R Z5737 u127 127),Z1758,Z1758⟩,⟨Z2644,(R (R Z7450 u28 28) u92 92),Z2644,Z2644⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4119 u78 78) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z5266,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1834,Z5772,Z1834,Z1834⟩,⟨(R u84 Z2696 84),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z304 7),Z4651,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1124 u118 118),(R Z5407 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2054 u56 56),Z6082,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7758 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z503,(R Z4843 u100 100),Z503,Z503⟩,⟨(R u74 Z1322 74),(R Z5523 u100 100),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2262,(R (R Z6843 u28 28) u92 92),Z2262,Z2262⟩,Z3452⟩,⟨⟨(R u71 Z745 71),(R Z4972 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1603 u127 127),(R Z5652 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2488,(R (R Z7254 u28 28) u92 92),Z2488,Z2488⟩,Z3710⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4315,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z969 u67 67),Z5319,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u117 Z1909 117),(R (R Z5804 u56 56) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2842,(R (R Z7592 u28 28) u92 92),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4739 u78 78) u100 100),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1158 71),Z5433,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z6446,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7788,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u67 67),Z4874,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1388 u92 92),(R Z5550 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2339,(R Z6913 u108 108),Z2339,Z2339⟩,Z3519⟩,⟨⟨Z779,(R Z5005 u78 78),Z779,Z779⟩,⟨(R Z1654 u92 92),(R (R Z5679 u100 100) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u121 Z2542 121),Z7338,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩⟩,⟨⟨⟨Z163,Z4439,Z163,Z163⟩,⟨(R (R u84 Z1022 84) u92 92),Z5342,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1955,(R Z5837 u127 127),Z1955,Z1955⟩,⟨(R u121 Z2955 121),(R Z7656 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4782,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5462,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2189,(R Z6614 u108 108),Z2189,Z2189⟩,Z3341⟩,⟨⟨Z609,(R Z4903 u127 127),Z609,Z609⟩,⟨Z1490,(R Z5586 u127 127),Z1490,Z1490⟩,⟨Z2405,(R (R Z6998 u28 28) u92 92),Z2405,Z2405⟩,Z3572⟩,⟨⟨Z811,(R Z5040 u78 78),Z811,Z811⟩,⟨Z1723,Z5708,Z1723,Z1723⟩,⟨Z2589,(R Z7392 u108 108),Z2589,Z2589⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4551 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z5372 u127 127),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R (R Z7733 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4812 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R Z5496 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2246,Z6765,Z2246,Z2246⟩,Z3390⟩,⟨⟨Z705,(R Z4947 u78 78),Z705,Z705⟩,⟨Z1556,(R (R Z5622 u56 56) u120 120),Z1556,Z1556⟩,⟨Z2449,Z7186,Z2449,Z2449⟩,Z3616⟩,⟨⟨Z873,Z5220,Z873,Z873⟩,⟨(R Z1762 u100 100),(R (R Z5744 u56 56) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u99 Z2649 99),(R Z7457 u108 108),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z5236,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1808 99),Z5754,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2657,(R Z7475 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z269,(R Z4587 u127 127),Z269,Z269⟩,⟨(R u54 Z1089 54),(R Z5381 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5978,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3034 57),(R (R Z7739 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z480 74),(R Z4825 u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u121 Z1277 121),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2251,(R Z6775 u108 108),Z2251,Z2251⟩,Z3428⟩,⟨⟨(R u7 Z716 7),(R Z4953 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1579,Z5632,Z1579,Z1579⟩,⟨Z2454,Z7209,Z2454,Z2454⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4243 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R (R Z5289 u56 56) u120 120),Z917,Z917⟩,⟨(R Z1839 u35 35),(R (R Z5780 u56 56) u120 120),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u117 Z2761 117),Z7537,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4683 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z5417 u127 127),Z1129,Z1129⟩,⟨(R Z2078 u100 100),Z6350,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R (R Z7763 u28 28) u92 92) u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z522,(R (R Z4856 u56 56) u120 120),Z522,Z522⟩,⟨(R Z1362 u28 28),(R (R Z5531 u100 100) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2308,(R Z6852 u108 108),Z2308,Z2308⟩,Z3470⟩,⟨⟨Z754,(R Z4981 u78 78),Z754,Z754⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5660 u56 56) u100 100) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),Z7280,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4371,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1003 84),(R Z5328 u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1925,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1925,Z1925⟩,⟨(R (R Z2876 u120 120) u127 127),Z7599,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4750 u78 78) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5441,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R Z6518 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),(R Z7843 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z564,Z4881,Z564,Z564⟩,⟨Z1393,Z5564,Z1393,Z1393⟩,⟨(R u126 Z2377 126),(R Z6942 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨Z794,(R Z5013 u78 78),Z794,Z794⟩,⟨(R u1 Z1666 1),(R Z5687 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7357 u28 28) u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4464,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1049 u53 53),Z5350,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1971 u118 118),(R (R Z5844 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2963 121),(R (R Z7691 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4791,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1220 84),Z5471,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2213 u35 35),(R Z6694 u108 108),(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3357⟩,⟨⟨(R Z646 u78 78),(R Z4935 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1499 u125 125),(R Z5596 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2415,Z7010,Z2415,Z2415⟩,Z3591⟩,⟨⟨(R u65 Z843 65),(R (R Z5050 u78 78) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,(R Z5716 u127 127),Z1735,Z1735⟩,⟨Z2610,Z7417,Z2610,Z2610⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4019,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R Z5246 u127 127),Z895,Z895⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),(R Z5760 u127 127),(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨Z2666,(R Z7485 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z289,(R (R Z4611 u56 56) u120 120),Z289,Z289⟩,⟨Z1105,Z5395,Z1105,Z1105⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6006,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3058 121),(R (R Z7745 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u74 Z487 74) u78 78),(R (R Z4835 u56 56) u120 120),(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,⟨Z1288,Z5513,Z1288,Z1288⟩,⟨Z2255,(R (R Z6808 u28 28) u92 92),Z2255,Z2255⟩,Z3437⟩,⟨⟨(R u7 Z723 7),(R Z4964 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5638,Z1584,Z1584⟩,⟨Z2472,Z7232,Z2472,Z2472⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4264,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z5301,Z943,Z943⟩,⟨Z1893,Z5790,Z1893,Z1893⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7568 u28 28) u92 92),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4723 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z5421,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6386 u108 108),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3203 126),(R (R Z7767 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z529,(R (R Z4865 u56 56) u120 120),Z529,Z529⟩,⟨(R Z1366 u28 28),Z5540,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6871,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z771,(R (R (R Z4988 u56 56) u78 78) u120 120),Z771,Z771⟩,⟨Z1634,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1634,Z1634⟩,⟨(R Z2505 u108 108),Z7301,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4409 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1012 84),Z5333,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1931,Z5821,Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z7627 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4773,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R Z6546 u28 28) u92 92),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3321⟩,⟨⟨(R u74 Z573 74),(R (R Z4886 u56 56) u120 120),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5570,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),(R (R Z6961 u28 28) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩,⟨⟨Z804,(R Z5027 u78 78),Z804,Z804⟩,⟨(R u65 Z1695 65),(R Z5693 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2566 54),Z7364,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5356 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1976 u118 118),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7695 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4798 u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1235,(R (R Z5485 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u99 Z2232 99),Z6725,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3375⟩,⟨⟨Z651,(R Z4939 u78 78),Z651,Z651⟩,⟨(R u126 Z1539 126),(R (R Z5605 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2429,(R Z7032 u108 108),Z2429,Z2429⟩,Z3608⟩,⟨⟨(R u65 Z851 65),Z5198,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,Z5732,Z1755,Z1755⟩,⟨Z2620,(R (R Z7447 u28 28) u92 92),Z2620,Z2620⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4076 u78 78) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,Z5768,Z1831,Z1831⟩,⟨Z2680,(R (R Z7522 u28 28) u92 92),Z2680,Z2680⟩⟩,⟨⟨Z296,(R (R Z4639 u56 56) u120 120),Z296,Z296⟩,⟨Z1114,Z5401,Z1114,Z1114⟩,⟨Z2041,Z6026,Z2041,Z2041⟩,⟨Z3071,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R u74 Z491 74) u78 78),(R Z4839 u100 100),(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5519,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2259,(R Z6835 u108 108),Z2259,Z2259⟩,Z3446⟩,⟨⟨(R u71 Z739 71),(R Z4968 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1600,(R (R Z5644 u56 56) u120 120),Z1600,Z1600⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7251 u28 28) u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4303 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z950 84),Z5313,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,Z5796,Z1902,Z1902⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7588 u28 28) u92 92),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4735 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5429,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z6430,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7782,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z541 u67 67),Z4869,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1384,Z5545,Z1384,Z1384⟩,⟨Z2332,(R Z6879 u108 108),Z2332,Z2332⟩,Z3505⟩,⟨⟨Z776,(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),Z776,Z776⟩,⟨Z1646,(R Z5673 u100 100),Z1646,Z1646⟩,⟨(R u121 Z2535 121),Z7326,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩⟩,⟨⟨⟨Z156,Z4415,Z156,Z156⟩,⟨(R u84 Z1019 84),(R Z5339 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u54 Z1943 54),(R (R Z5829 u56 56) u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2951 121),(R (R (R Z7648 u28 28) u92 92) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4777,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),Z5457,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u74 Z2171 74),(R (R Z6566 u28 28) u92 92),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3333⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z4895 u56 56) u120 120),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1484,(R Z5576 u127 127),Z1484,Z1484⟩,⟨Z2402,(R (R Z6995 u28 28) u92 92),Z2402,Z2402⟩,Z3568⟩,⟨⟨(R Z808 u78 78),(R Z5036 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1703 65),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R Z7373 u108 108),Z2576,Z2576⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4527,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,Z5366,Z1070,Z1070⟩,⟨(R u7 Z1987 7),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z7720,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4806,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R (R Z5491 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2243,(R (R Z6754 u28 28) u92 92),Z2243,Z2243⟩,Z3385⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4944 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,(R (R Z5614 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2438,Z7179,Z2438,Z2438⟩,Z3613⟩,⟨⟨Z859,Z5209,Z859,Z859⟩,⟨(R Z1759 u100 100),(R (R Z5740 u56 56) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u99 Z2645 99),(R (R Z7451 u28 28) u92 92),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4200,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,(R Z5267 u127 127),Z907,Z907⟩,⟨Z1835,(R Z5773 u127 127),Z1835,Z1835⟩,⟨(R u84 Z2701 84),(R (R Z7528 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4663 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1125 u118 118),(R (R Z5409 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2055 u56 56),(R Z6086 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z7759 u28 28) u92 92) u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z514,(R (R (R Z4846 u56 56) u100 100) u120 120),Z514,Z514⟩,⟨(R u74 Z1331 74),(R Z5525 u100 100),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2264,(R (R (R Z6844 u28 28) u92 92) u108 108),Z2264,Z2264⟩,Z3454⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),(R Z5653 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2489,(R (R Z7255 u28 28) u92 92),Z2489,Z2489⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4359 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R (R Z5324 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1911 117),(R Z5806 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2843,(R (R (R Z7593 u28 28) u92 92) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z334,(R Z4741 u78 78),Z334,Z334⟩,⟨(R u71 Z1161 71),Z5435,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z6486,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7791 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z546,(R Z4875 u127 127),Z546,Z546⟩,⟨(R Z1389 u92 92),(R (R Z5556 u56 56) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2342 u125 125),Z6920,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3521⟩,⟨⟨Z780,(R Z5006 u78 78),Z780,Z780⟩,⟨(R Z1655 u92 92),(R Z5680 u100 100),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7347,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4443,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,Z5344,Z1023,Z1023⟩,⟨Z1957,Z5838,Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z7674 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4783 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5463 u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2190,Z6622,Z2190,Z2190⟩,Z3351⟩,⟨⟨Z620,(R Z4926 u78 78),Z620,Z620⟩,⟨(R Z1495 u125 125),(R Z5588 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2407,(R (R Z6999 u28 28) u92 92),Z2407,Z2407⟩,Z3574⟩,⟨⟨(R u1 Z814 1),(R (R Z5041 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z5710,Z1724,Z1724⟩,⟨Z2596,(R Z7393 u108 108),Z2596,Z2596⟩,Z3833⟩⟩,⟨⟨⟨Z247,Z4553,Z247,Z247⟩,⟨(R u54 Z1080 54),Z5374,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2007 71),(R Z5868 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),(R (R Z7735 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4813,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5497,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2247,(R (R Z6769 u28 28) u92 92),Z2247,Z2247⟩,Z3422⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,Z5626,Z1557,Z1557⟩,⟨(R Z2450 u127 127),(R (R Z7192 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3618⟩,⟨⟨Z881,(R Z5221 u127 127),Z881,Z881⟩,⟨(R Z1764 u100 100),(R Z5746 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u99 Z2651 99),Z7458,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3886,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z891 84),Z5240,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z5755,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R u99 Z2658 99),Z7476,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z270,Z4591,Z270,Z270⟩,⟨(R u54 Z1092 54),(R (R Z5387 u56 56) u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2018 71),Z5986,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R (R Z7742 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z481 74),Z4828,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u121 Z1279 121),(R Z5508 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2252,(R (R Z6783 u28 28) u92 92),Z2252,Z2252⟩,Z3430⟩,⟨⟨(R u7 Z719 7),(R (R Z4954 u78 78) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1580,(R (R Z5635 u56 56) u120 120),Z1580,Z1580⟩,⟨Z2459,(R Z7211 u108 108),Z2459,Z2459⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4251 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R (R Z5295 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1842 u35 35),(R (R Z5786 u56 56) u120 120),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u117 Z2764 117),Z7540,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4684 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z5418,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z6362 u28 28) u92 92),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R (R Z7764 u28 28) u92 92) u108 108),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z523,Z4859,Z523,Z523⟩,⟨(R Z1363 u28 28),Z5532,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R Z6859 u108 108),Z2310,Z2310⟩,Z3471⟩,⟨⟨Z758,(R Z4983 u78 78),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5661 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u108 108),Z7282,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3722⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4376 u100 100),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1006 84),Z5329,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u54 Z1927 54),(R Z5816 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z2939 57),Z7618,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4769,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5442 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6526,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7844 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4882 u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1447,(R Z5565 u127 127),Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6951,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3546⟩,⟨⟨Z801,(R (R (R Z5018 u56 56) u78 78) u120 120),Z801,Z801⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2560,(R (R (R Z7358 u28 28) u92 92) u108 108),Z2560,Z2560⟩,Z3762⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4467 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u117 Z1053 117),(R Z5351 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1973 u118 118),Z5845,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7692 u28 28) u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z387,Z4792,Z387,Z387⟩,⟨Z1222,(R Z5472 u127 127),Z1222,Z1222⟩,⟨(R Z2215 u35 35),(R Z6698 u108 108),(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3359⟩,⟨⟨(R Z647 u78 78),(R (R Z4936 u78 78) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 Z1530 126),(R (R Z5597 u100 100) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2418,(R Z7012 u108 108),Z2418,Z2418⟩,Z3593⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5718,Z1743,Z1743⟩,⟨(R Z2611 u118 118),Z7438,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4060 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5248 u100 100),Z897,Z897⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5765 u56 56) u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2668,(R (R Z7491 u28 28) u92 92),Z2668,Z2668⟩⟩,⟨⟨Z292,(R Z4619 u127 127),Z292,Z292⟩,⟨Z1107,(R Z5396 u127 127),Z1107,Z1107⟩,⟨(R u71 Z2023 71),Z6010,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R (R Z7746 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u74 Z488 74) u78 78),Z4836,(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5514,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2256,Z6812,Z2256,Z2256⟩,Z3441⟩,⟨⟨(R u7 Z725 7),(R (R Z4965 u78 78) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,(R (R Z5640 u56 56) u120 120),Z1585,Z1585⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7234 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4283,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),(R (R Z5304 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1894 u53 53),(R (R Z5793 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7572,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4724 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z5424,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6394,Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R (R Z7768 u28 28) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z535,Z4866,Z535,Z535⟩,⟨Z1378,(R Z5541 u127 127),Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),Z6873,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3500⟩,⟨⟨Z772,(R Z4989 u78 78),Z772,Z772⟩,⟨Z1635,(R Z5670 u100 100),Z1635,Z1635⟩,⟨(R Z2506 u108 108),Z7302,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4411 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),Z5334,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u54 Z1934 54),(R (R Z5825 u56 56) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z2947 57),Z7637,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4774,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R Z5452 u100 100),Z1182,Z1182⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R Z6550 u28 28) u92 92),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3323⟩,⟨⟨(R u74 Z574 74),Z4887,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5571 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6965,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3563⟩,⟨⟨(R Z805 u78 78),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u54 Z2567 54),(R Z7366 u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4511 u100 100) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1062 117),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R Z5852 u127 127),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7699,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4799,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1239 57),Z5486,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 Z2233 99),(R Z6727 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3378⟩,⟨⟨Z654,(R (R Z4940 u78 78) u100 100),Z654,Z654⟩,⟨(R u126 Z1541 126),Z5606,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2431,(R Z7033 u108 108),Z2431,Z2431⟩,Z3609⟩,⟨⟨(R u65 Z853 65),Z5199,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,(R (R Z5735 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2640,(R (R Z7448 u28 28) u92 92),Z2640,Z2640⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4100 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z5256 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1832,Z5769,Z1832,Z1832⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z7525 u28 28) u92 92),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4640 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1116,(R Z5402 u127 127),Z1116,Z1116⟩,⟨Z2052,Z6050,Z2052,Z2052⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7756 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R u74 Z492 74) u78 78),(R Z4840 u100 100),(R (R u74 Z492 74) u78 78),(R (R u74 Z492 74) u78 78)⟩,⟨Z1319,(R Z5520 u127 127),Z1319,Z1319⟩,⟨Z2260,(R (R Z6840 u28 28) u92 92),Z2260,Z2260⟩,Z3447⟩,⟨⟨(R u71 Z740 71),(R Z4969 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1601 u127 127),(R (R Z5650 u56 56) u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2482,(R (R Z7252 u28 28) u92 92),Z2482,Z2482⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4304 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z5314,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1903 117),(R (R Z5799 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7589 u28 28) u92 92),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4737 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5431 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),(R Z6434 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3231,(R Z7783 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R Z543 u67 67),Z4870,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1385,(R (R Z5548 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2334,(R (R Z6907 u28 28) u92 92),Z2334,Z2334⟩,Z3506⟩,⟨⟨Z777,(R (R (R Z5001 u78 78) u100 100) u127 127),Z777,Z777⟩,⟨Z1652,(R (R (R Z5677 u56 56) u100 100) u120 120),Z1652,Z1652⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7327,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3741⟩⟩,⟨⟨⟨Z159,Z4416,Z159,Z159⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5340 u100 100),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1951,(R (R Z5835 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u121 Z2952 121),(R (R Z7650 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4778,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5458,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u74 Z2180 74),Z6594,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3337⟩,⟨⟨Z599,(R (R Z4901 u56 56) u120 120),Z599,Z599⟩,⟨Z1485,(R (R Z5584 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2403,(R (R Z6996 u28 28) u92 92),Z2403,Z2403⟩,Z3569⟩,⟨⟨Z809,(R Z5037 u78 78),Z809,Z809⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2579 54),(R Z7384 u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4532,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5370 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z5862 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R Z7727 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4807,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,Z6758,Z2244,Z2244⟩,Z3386⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4945 u78 78),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1554,Z5615,Z1554,Z1554⟩,⟨Z2440,Z7182,Z2440,Z2440⟩,Z3614⟩,⟨⟨Z864,Z5212,Z864,Z864⟩,⟨(R Z1760 u100 100),Z5741,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2646,Z7455,Z2646,Z2646⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4212,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,(R (R Z5274 u56 56) u120 120),Z908,Z908⟩,⟨Z1836,(R (R Z5776 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u84 Z2707 84),(R (R Z7529 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z308 7),Z4668,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1126 u118 118),(R Z5411 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2058,Z6094,Z2058,Z2058⟩,⟨(R Z3118 u108 108),(R (R Z7760 u28 28) u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z515,(R Z4847 u100 100),Z515,Z515⟩,⟨(R Z1336 u92 92),(R Z5526 u100 100),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2267,(R (R Z6845 u28 28) u92 92),Z2267,Z2267⟩,Z3456⟩,⟨⟨(R u71 Z748 71),(R Z4977 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),(R Z5654 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2490,Z7259,Z2490,Z2490⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4360 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),Z5325,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1914 117),(R (R Z5808 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7594 u28 28) u92 92),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4745 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5436,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),(R (R Z6494 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7792 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4876,Z551,Z551⟩,⟨(R Z1390 u92 92),Z5557,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2344 u125 125),Z6926,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3522⟩,⟨⟨Z783,(R (R (R Z5009 u56 56) u78 78) u120 120),Z783,Z783⟩,⟨(R Z1657 u92 92),(R Z5681 u100 100),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u121 Z2547 121),(R Z7349 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3757⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4447,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1044,Z5345,Z1044,Z1044⟩,⟨Z1963,(R (R Z5840 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7679,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4785,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1209 84),Z5466,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2196,(R Z6658 u108 108),Z2196,Z2196⟩,Z3352⟩,⟨⟨Z625,(R Z4928 u78 78),Z625,Z625⟩,⟨(R Z1496 u125 125),(R Z5590 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2409,Z7003,Z2409,Z2409⟩,Z3575⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,Z5711,Z1726,Z1726⟩,⟨Z2602,(R Z7394 u108 108),Z2602,Z2602⟩,Z3835⟩⟩,⟨⟨⟨Z264,Z4567,Z264,Z264⟩,⟨Z1082,Z5375,Z1082,Z1082⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3031 57),(R (R Z7736 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4814 u100 100),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u121 Z1271 121),(R Z5498 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z6770,Z2248,Z2248⟩,Z3424⟩,⟨⟨(R u7 Z710 7),(R Z4950 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,(R (R Z5629 u56 56) u120 120),Z1560,Z1560⟩,⟨(R Z2451 u127 127),Z7193,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3619⟩,⟨⟨Z882,Z5222,Z882,Z882⟩,⟨(R u99 Z1802 99),(R (R Z5750 u56 56) u120 120),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2652,Z7459,Z2652,Z2652⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3996,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),(R (R Z5244 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R Z5758 u56 56) u120 120),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u99 Z2659 99),Z7480,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z271,Z4599,Z271,Z271⟩,⟨(R u54 Z1095 54),Z5390,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2019 71),(R (R Z5990 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),(R (R Z7743 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u74 Z482 74),Z4830,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u121 Z1280 121),(R Z5509 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,Z6787,Z2253,Z2253⟩,Z3433⟩,⟨⟨(R u7 Z720 7),(R Z4955 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1581,Z5636,Z1581,Z1581⟩,⟨Z2461,(R (R Z7217 u28 28) u92 92),Z2461,Z2461⟩,Z3661⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4260,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z940 u20 20),Z5296,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1871,Z1871⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7553 u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4699 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5419 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2080 u120 120),Z6370,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3200 126),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z525,Z4861,Z525,Z525⟩,⟨(R Z1364 u28 28),Z5535,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6869,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3472⟩,⟨⟨Z761,(R Z4984 u78 78),Z761,Z761⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5663 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2503 u108 108),(R Z7287 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3725⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4391,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1008 84),Z5330,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1928,Z5817,Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R Z7619 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4770,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z5444 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R (R Z6534 u28 28) u92 92),Z2136,Z2136⟩,Z3318⟩,⟨⟨(R Z571 u28 28),Z4883,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1461,Z5566,Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z6954,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3547⟩,⟨⟨Z802,(R Z5019 u78 78),Z802,Z802⟩,⟨(R u65 Z1692 65),(R Z5691 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2561 54),(R (R Z7360 u28 28) u92 92),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R (R Z4501 u56 56) u100 100) u120 120),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1054,(R Z5353 u100 100),Z1054,Z1054⟩,⟨(R Z1974 u118 118),(R Z5846 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4796 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),(R (R Z5478 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u99 Z2226 99),Z6702,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3372⟩,⟨⟨(R Z649 u78 78),(R Z4937 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u126 Z1533 126),Z5598,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2423,(R Z7023 u108 108),Z2423,Z2423⟩,Z3595⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,Z5726,Z1744,Z1744⟩,⟨(R Z2612 u118 118),(R (R Z7444 u28 28) u92 92),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4068 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R Z5249 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1829,Z5766,Z1829,Z1829⟩,⟨Z2669,Z7495,Z2669,Z2669⟩⟩,⟨⟨(R Z294 u78 78),Z4627,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1108,Z5397,Z1108,Z1108⟩,⟨Z2030,(R Z6014 u108 108),Z2030,Z2030⟩,⟨(R u121 Z3060 121),(R (R Z7747 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R Z4837 u127 127),(R (R u74 Z489 74) u78 78),(R (R u74 Z489 74) u78 78)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5515,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2257,Z6823,Z2257,Z2257⟩,Z3443⟩,⟨⟨(R u71 Z733 71),(R Z4966 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,Z5641,Z1590,Z1590⟩,⟨(R (R Z2477 u46 46) u64 64),Z7242,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4291,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),(R (R Z5310 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1899,Z5794,Z1899,Z1899⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7578 u28 28) u92 92),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5425,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R (R Z6410 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),(R Z7772 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z538,(R Z4867 u127 127),Z538,Z538⟩,⟨Z1379,Z5542,Z1379,Z1379⟩,⟨(R Z2321 u61 61),(R Z6874 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3501⟩,⟨⟨Z773,(R (R Z4990 u78 78) u127 127),Z773,Z773⟩,⟨Z1640,(R (R Z5671 u100 100) u127 127),Z1640,Z1640⟩,⟨Z2507,(R Z7303 u108 108),Z2507,Z2507⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4412 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5337 u56 56) u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1937,Z5826,Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7639 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4775,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,(R (R Z5453 u100 100) u127 127),Z1184,Z1184⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z6554 u28 28) u92 92) u108 108),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3326⟩,⟨⟨Z577,(R Z4888 u127 127),Z577,Z577⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5574 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2396 u78 78),Z6986,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3564⟩,⟨⟨(R Z806 u78 78),(R Z5034 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5696 u100 100),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u54 Z2572 54),Z7367,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4515,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5361 u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1981 7),(R (R Z5854 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R Z7708 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4800,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1242 57),(R Z5487 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u99 Z2235 99),Z6748,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3382⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4941 u78 78),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R u126 Z1544 126),Z5609,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2432,Z7173,Z2432,Z2432⟩,Z3610⟩,⟨⟨(R u65 Z854 65),(R (R Z5205 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,Z5736,Z1757,Z1757⟩,⟨(R u99 Z2642 99),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R (R Z5265 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,(R (R Z5771 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2694,(R (R Z7526 u28 28) u92 92),Z2694,Z2694⟩⟩,⟨⟨(R Z298 u78 78),(R Z4647 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1119,(R (R Z5405 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z2053 u56 56),(R (R Z6062 u28 28) u92 92),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7757 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4842 u100 100),Z493,Z493⟩,⟨(R u74 Z1320 74),(R Z5522 u100 100),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2261,(R (R Z6842 u28 28) u92 92),Z2261,Z2261⟩,Z3451⟩,⟨⟨(R u71 Z742 71),(R Z4971 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u127 127),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2484,(R (R (R Z7253 u28 28) u92 92) u108 108),Z2484,Z2484⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4311 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,Z5316,Z958,Z958⟩,⟨(R u117 Z1905 117),Z5800,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2825,(R (R Z7591 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4738 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5432,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z6442,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7787 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z544 u67 67),(R (R Z4873 u56 56) u120 120),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1386,Z5549,Z1386,Z1386⟩,⟨Z2336,Z6911,Z2336,Z2336⟩,Z3517⟩,⟨⟨Z778,(R Z5003 u78 78),Z778,Z778⟩,⟨(R Z1653 u92 92),(R Z5678 u100 100),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u121 Z2541 121),Z7337,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3753⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4420 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5341,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1954,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2953 121),Z7654,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4781 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1206 u56 56),(R (R Z5461 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u108 108),Z6610,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3339⟩,⟨⟨Z603,(R (R (R Z4902 u56 56) u120 120) u127 127),Z603,Z603⟩,⟨Z1487,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1487,Z1487⟩,⟨Z2404,(R (R (R Z6997 u28 28) u92 92) u108 108),Z2404,Z2404⟩,Z3570⟩,⟨⟨(R Z810 u78 78),(R (R (R Z5039 u56 56) u78 78) u120 120),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1712,(R (R Z5707 u100 100) u127 127),Z1712,Z1712⟩,⟨(R Z2584 u58 58),(R Z7388 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4543 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z5371,Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z7729 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4810 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R Z5493 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z6764,Z2245,Z2245⟩,Z3388⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z4946 u78 78),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1555,(R Z5616 u127 127),Z1555,Z1555⟩,⟨(R Z2448 u127 127),(R Z7184 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3615⟩,⟨⟨Z869,(R (R Z5219 u56 56) u120 120),Z869,Z869⟩,⟨(R Z1761 u100 100),(R Z5742 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u99 Z2647 99),Z7456,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4232,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,Z5275,Z909,Z909⟩,⟨Z1837,Z5777,Z1837,Z1837⟩,⟨(R (R Z2713 u100 100) u120 120),Z7533,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4671 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u118 118),(R (R Z5415 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2071,(R (R Z6194 u28 28) u92 92),Z2071,Z2071⟩,⟨(R Z3119 u92 92),(R (R Z7761 u28 28) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z518,Z4849,Z518,Z518⟩,⟨Z1341,(R (R (R Z5529 u56 56) u100 100) u120 120),Z1341,Z1341⟩,⟨Z2268,(R (R Z6846 u28 28) u92 92),Z2268,Z2268⟩,Z3458⟩,⟨⟨(R u71 Z749 71),(R (R Z4978 u78 78) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R Z5656 u100 100),Z1606,Z1606⟩,⟨Z2495,(R Z7261 u108 108),Z2495,Z2495⟩,Z3716⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4367 u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1000 84),(R Z5326 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1919,(R Z5810 u127 127),Z1919,Z1919⟩,⟨(R u117 Z2863 117),(R (R Z7595 u28 28) u92 92),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4748 u56 56) u78 78) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5437,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z6502,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3302 126),(R Z7808 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z553,Z4877,Z553,Z553⟩,⟨(R Z1391 u92 92),Z5560,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2345 u125 125),(R Z6928 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3524⟩,⟨⟨Z790,(R Z5010 u78 78),Z790,Z790⟩,⟨(R Z1658 u92 92),(R (R (R Z5684 u56 56) u100 100) u120 120),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u121 Z2548 121),(R (R Z7353 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4459 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1046 u53 53),Z5346,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1965,Z5841,Z1965,Z1965⟩,⟨(R u121 Z2961 121),(R Z7682 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4786,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),Z5467,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2210 u35 35),(R Z6674 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3353⟩,⟨⟨Z641,(R Z4930 u78 78),Z641,Z641⟩,⟨(R Z1497 u125 125),(R Z5591 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2412,(R Z7005 u108 108),Z2412,Z2412⟩,Z3579⟩,⟨⟨(R u1 Z823 1),(R Z5045 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R (R Z5714 u56 56) u120 120),Z1729,Z1729⟩,⟨(R Z2607 u118 118),Z7405,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3837⟩⟩,⟨⟨⟨Z267,(R (R Z4577 u56 56) u120 120),Z267,Z267⟩,⟨(R u54 Z1086 54),(R (R Z5379 u56 56) u120 120),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2012 71),Z5954,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u74 Z470 74),(R (R Z4823 u56 56) u120 120),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u121 Z1274 121),(R (R Z5500 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2249,Z6773,Z2249,Z2249⟩,Z3425⟩,⟨⟨(R u7 Z713 7),(R (R Z4951 u78 78) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,Z5630,Z1566,Z1566⟩,⟨(R Z2452 u127 127),Z7196,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3620⟩,⟨⟨Z884,(R (R Z5232 u56 56) u120 120),Z884,Z884⟩,⟨(R u99 Z1803 99),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u99 Z2655 99),(R Z7464 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31600 ok31600)
