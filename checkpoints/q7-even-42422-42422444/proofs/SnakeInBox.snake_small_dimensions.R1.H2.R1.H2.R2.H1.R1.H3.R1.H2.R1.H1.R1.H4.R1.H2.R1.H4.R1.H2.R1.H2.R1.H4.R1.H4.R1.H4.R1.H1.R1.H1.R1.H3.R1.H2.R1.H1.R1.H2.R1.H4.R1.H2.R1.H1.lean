import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s37981 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375413) (lf 7453250302382673575962) (lf 90117)) (node (lf 999903581552459926) (lf 116557293158484) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 98963563397172) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 1103490769484300296) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1188963496839159814) (lf 3457383) (lf 8560145025396877279270) (lf 1188963496839159814)) (node (lf 12416589991) (lf 136348770959472) (lf 12416589991) (lf 12416589991)) (node (lf 117111747289283) (lf 1035927977370370102) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 1103475378334548006) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 954857688062918700) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 1035911484024733720) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 981890279399964736) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666396739890462770) (lf 7305586267904576503816) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1677910037) (lf 100064887177270) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957911) (lf 9150503889449974857772) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1117009264277127252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3416479) (lf 7305766414088694906892) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597573) (lf 3277119) (lf 8191291202118238208026) (lf 1597573)) (node (lf 12013838499) (lf 7516897287) (lf 12013838499) (lf 12013838499)) (node (lf 7084410014100092207262) (lf 9150620987438333214772) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140752589652176) (lf 1103512759985618956) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1155085) (lf 3424633) (lf 909828291610361904) (lf 1155085)) (node (lf 828759099600830600) (lf 8264952076524132401176) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027736546106338197510) (lf 8412634134196832010298) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257893) (lf 1103503965905731626) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013707411) (lf 94565516541963) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 9150611964845915668504) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731143) (lf 8265096220299510841420) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 8560181037701221892104) (lf 2023543) (lf 2023543))) (node (node (lf 101165338640520) (lf 102263641997370) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653869361651826838) (lf 94566456410156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 1117019159478976598) (lf 6510256153) (lf 6510256153)) (node (lf 3162383) (lf 101165002129428) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 104465953177632) (lf 4630585349)) (node (lf 15369281699) (lf 119855828156506) (lf 15369281699) (lf 15369281699)) (node (lf 141300197695665) (lf 8486367065097252634678) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806309) (lf 134702523662358) (lf 6778806309) (lf 6778806309))) (node (node (lf 253963) (lf 774702701744422923) (lf 1044943977549987910) (lf 253963)) (node (lf 12550758563) (lf 7822257240352062128152) (lf 12550758563) (lf 12550758563)) (node (lf 15637979273) (lf 9150566947541339553850) (lf 15637979273) (lf 15637979273)) (node (lf 130857051963562) (lf 134705074077790) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12147925139) (lf 981883680853491723) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 9150395803058917769260) (lf 12550840499) (lf 12550840499)) (node (lf 12396716465226540220432) (lf 8486529206778466173004) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 206716307161192) (lf 8781316788803793485836) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120409073868947) (lf 1116998269764829248) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526425) (lf 9150620983040286703660) (lf 12953526425) (lf 12953526425)) (node (lf 121510733373595) (lf 1117012562409291866) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 891795194289324054) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3227993) (lf 1071984262045827104) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 125351842578443) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235326147) (lf 981884780365398070) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 134703462531104) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433735) (lf 1035911486239457304) (lf 8781650087062056714310) (lf 1433735)) (node (lf 846773498580123788) (lf 8043699234030272217112) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13758980291) (lf 918839884616663104) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 1103509465611436106) (lf 16040911055) (lf 16040911055))) (node (node (lf 47832447000599) (lf 918834388602028086) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447573) (lf 837764096207568940) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 8412697198885266473044) (lf 5839151123) (lf 5839151123)) (node (lf 69826438225983) (lf 855760899175350284) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846491) (lf 112159515082828) (lf 2214846491) (lf 2214846491)) (node (lf 102816351084699) (lf 8265006135112823734324) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810645) (lf 125352782200932) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 1071957876451164182) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3522869) (lf 7674638252865355120666) (lf 155655)) (node (lf 53330676293649) (lf 116557293273172) (lf 53330676293649) (lf 53330676293649)) (node (lf 69823350956087) (lf 981883682330198068) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610177917086) (lf 1103512759717183496) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 10268844169) (lf 3162479) (lf 8781650069469870669862) (lf 10268844169)) (node (lf 15637880999) (lf 6641602569237720039448) (lf 15637880999) (lf 15637880999)) (node (lf 15369609413) (lf 100064014762038) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 1103489671985922086) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456905) (lf 94563771711499) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 8265123213309972791320) (lf 16040452267) (lf 16040452267)) (node (lf 990906280989769868) (lf 1008911878103760960) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007219) (lf 792708304429383688) (lf 2007219) (lf 2007219))) (node (node (lf 18143619751945) (lf 864793387331960843) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 8265096202707324796972) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986733143) (lf 119854284357718) (lf 7986733143) (lf 7986733143)) (node (lf 3178761) (lf 8191246158425383026700) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3408193) (lf 855774093314916384) (lf 1597575)) (node (lf 15235080355) (lf 136348770959446) (lf 15235080355) (lf 15235080355)) (node (lf 864796144030826654) (lf 7822257256844736544822) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024067) (lf 1103473178103300116) (lf 6913024067) (lf 6913024067))) (node (node (lf 11611021453) (lf 3187075) (lf 7453340386469849055280) (lf 11611021453)) (node (lf 1044936280432230536) (lf 9150395792063801491480) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13893165251) (lf 954865381355978810) (lf 13893165251) (lf 13893165251)) (node (lf 16712016101) (lf 1103486374122078256) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 1035911485635477528) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 1008918473160179788) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707987) (lf 918839882200645643) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107974297) (lf 981879284283686956) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054145634328) (lf 136347898544214) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3293455) (lf 7010528441314304147476) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 122058139484192) (lf 2483200005)) (node (lf 11611185285) (lf 1035951068658057312) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231151792) (lf 8043699250522946633782) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 1103492969447112726) (lf 6778560549) (lf 6778560549))) (node (node (lf 647199) (lf 837753097467133963) (lf 1044957171689521246) (lf 647199)) (node (lf 26941055131661) (lf 837753101091291160) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044949476048404616) (lf 8486529196882861523002) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 827469) (lf 1103490773108179006) (lf 827469) (lf 827469))) (node (node (lf 12147957909) (lf 1026919680147488820) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 7527091331768779194412) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 1035940071998275660) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315284712) (lf 8191029985643268849676) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14832328853) (lf 112159246434380) (lf 14832328853) (lf 14832328853)) (node (lf 9150449853405433594008) (lf 7084369478396991160372) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 999920078253867210) (lf 9150612004428334268512) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 828753600967917590) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3391835) (lf 828755801064947750) (lf 188423)) (node (lf 11745419427) (lf 1117018059967332363) (lf 11745419427) (lf 11745419427)) (node (lf 14161633475) (lf 100064014549046) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 134705744511008) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695919) (lf 1116976279532273688) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 9150503878454858579992) (lf 3288719403) (lf 3288719403)) (node (lf 14698504387) (lf 8412670166292385923136) (lf 14698504387) (lf 14698504387)) (node (lf 7584210993) (lf 1103512765488545886) (lf 7584210993) (lf 7584210993))) (node (node (lf 84023517546408279848181766) (lf 100064618528822) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002839869819446395028) (lf 864785692227010604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1008922872280514644) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 8191102043237306908684) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 116557292945492) (lf 2080595991) (lf 2080595991)) (node (lf 846779546229620890) (lf 8043699249423435006004) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701915) (lf 1117019159881777254) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 8781505945485701529622) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3473719) (lf 936849887898239002) (lf 286739)) (node (lf 87046201075363972919787536) (lf 123154362794070) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96114251522628260181950494) (lf 1008905280094470196) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332689952801) (lf 1103475376589717516) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 106507) (lf 3342703) (lf 936849888971980842) (lf 106507)) (node (lf 15637815461) (lf 774702704563159064) (lf 15637815461) (lf 15637815461)) (node (lf 15369543813) (lf 864793388808405050) (lf 15369543813) (lf 15369543813)) (node (lf 66527500755045) (lf 1103509463195516966) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 1008900880973791243) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 981868290106933272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465227) (lf 1026926276613275712) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 1044909887320227848) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 954865381221548043) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 9150539918246993887276) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 123152819290198) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 8560199054298754662412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1044926379994693664) (lf 1335443)) (node (lf 1351717) (lf 1008926172358901850) (lf 1351717) (lf 1351717)) (node (lf 175926223028272) (lf 8486340043499488362550) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 1103486372243030036) (lf 15369789603) (lf 15369789603))) (node (node (lf 13758472325) (lf 3383707) (lf 891817192172601406) (lf 13758472325)) (node (lf 10994466657705893576714) (lf 819738700836945944) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027382981) (lf 954865384040333370) (lf 14027382981) (lf 14027382981)) (node (lf 16040878283) (lf 1103503966308384816) (lf 16040878283) (lf 16040878283))) (node (node (lf 1220629) (lf 837768490630152203) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 6715425585324827770924) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 112158642454604) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 828743704692031500) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579283) (lf 981890277923356683) (lf 10671579283) (lf 10671579283)) (node (lf 12416639129) (lf 1008900882047959084) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 999900282278887444) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 909831583300042784) (lf 10000343173)) (node (lf 15369281669) (lf 1117015861950873696) (lf 15369281669) (lf 15369281669)) (node (lf 4765294659) (lf 954863182332723254) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004452) (lf 1103509462390210586) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1187975) (lf 954846692946640920) (lf 8191246185913173721150) (lf 1187975)) (node (lf 26941055082509) (lf 8043645190834743672856) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1035930176393625658) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 1103512763341062206) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136316053) (lf 1035926877187244043) (lf 117110136316053) (lf 117110136316053)) (node (lf 6863008549520194945170) (lf 819749697698054188) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556881) (lf 112158642667596) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410180968632) (lf 6493947545257412608012) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14832279693) (lf 1008918473160097803) (lf 14832279693) (lf 14832279693)) (node (lf 1414164371814629402) (lf 819754095744565300) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305051) (lf 1035951068054077536) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 8560036930209727168534) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3211615) (lf 891813892429758502) (lf 1237127)) (node (lf 15503581351) (lf 126452897808486) (lf 15503581351) (lf 15503581351)) (node (lf 55531042086981) (lf 8412724203990356328502) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 134702523777060) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731789) (lf 810742494416699403) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 8412670144302153367576) (lf 3154468903) (lf 3154468903)) (node (lf 5436448843) (lf 954868682575216704) (lf 5436448843) (lf 5436448843)) (node (lf 7584161873) (lf 5534689829625983565832) (lf 7584161873) (lf 7584161873))) (node (node (lf 6715326495144419672198) (lf 1008906378532012043) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 864785694911365164) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1026937270790029396) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 1008922873824018516) (lf 6375596055) (lf 6375596055)) (node (lf 12685107373) (lf 954862082821095476) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418639) (lf 1103464381204840456) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309867) (lf 8781695096670051434518) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 7674701303260138422298) (lf 1106053)) (node (lf 2886000675) (lf 125351037157387) (lf 2886000675) (lf 2886000675)) (node (lf 106115691372719) (lf 1026919678603984948) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709958095056) (lf 1103490769752735756) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1155211) (lf 3424627) (lf 8191210146121038413866) (lf 1155211)) (node (lf 12416589961) (lf 774702706307989528) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 864793390553235514) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361844068098150) (lf 1103486373719425066) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 9150593950447406153752) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214727) (lf 1116998268758130752) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 999900281473581064) (lf 2040053) (lf 2040053))) (node (node (lf 828746454143238280) (lf 981886982677020730) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 1026915279752052780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967255) (lf 125351842578518) (lf 8120967255) (lf 8120967255)) (node (lf 3244301) (lf 8781650055176219508748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3342661) (lf 855780690384781344) (lf 1089541)) (node (lf 10773132750418740527108) (lf 1035947767908483083) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691421873) (lf 7822284278442500816950) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859779) (lf 134700240994326) (lf 1859779) (lf 1859779))) (node (node (lf 139275) (lf 3506559) (lf 1044939579503476798) (lf 139275)) (node (lf 11745468587) (lf 9150404799263056248856) (lf 11745468587) (lf 11745468587)) (node (lf 14027382921) (lf 1116994970223034426) (lf 14027382921) (lf 14027382921)) (node (lf 15973761226) (lf 134703329247300) (lf 15973761226) (lf 15973761226))) (node (node (lf 10182981044251920580612) (lf 954862086109429812) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3691421747) (lf 8043591158634331406380) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 9150566957436944203852) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 7453151215494289850380) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 1026926274868150283) (lf 14698111123) (lf 14698111123)) (node (lf 106115288703129) (lf 1026915280557473836) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154224275482) (lf 1026940570264436826) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 6272586621870053474326) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 1044943972181000224) (lf 11074117765)) (node (lf 1368103) (lf 1035953267681312868) (lf 1368103) (lf 1368103)) (node (lf 6644359235) (lf 8486457137089800208438) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 134701985955872) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 981868287690473483) (lf 8560226103384309628990) (lf 1302667)) (node (lf 95119232770189) (lf 9150449835259330035736) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175256455500754599946) (lf 102263038017594) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438291503) (lf 1103503967784779846) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136283269) (lf 98965107228724) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856916) (lf 8043618180232095678508) (lf 169328347856916) (lf 169328347856916)) (node (lf 5839167571) (lf 1035944469373567060) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 7453178237092054122508) (lf 2007261) (lf 2007261))) (node (node (lf 120958896783500) (lf 1035940071326973963) (lf 120958896783500) (lf 120958896783500)) (node (lf 105016045559979) (lf 8412553066105004310580) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305045) (lf 1035953266137808996) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 891813891356016662) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3342687) (lf 1044936279760633894) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 126452293746699) (lf 11879637157) (lf 11879637157)) (node (lf 11953940565911115702276) (lf 8486529194683838267446) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 127008828350631) (lf 1103492970386636836) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 864785690750451723) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 954846692342661144) (lf 7449468967) (lf 7449468967)) (node (lf 5436448781) (lf 1116998268757917760) (lf 5436448781) (lf 5436448781)) (node (lf 974931) (lf 6124994647185017716744) (lf 974931) (lf 974931))) (node (node (lf 819742003734659206) (lf 1035927976698888203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512780695877238806) (lf 8265060173910305767468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112149942421) (lf 9150621005030519259220) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 8191147079233580695564) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 1026937269984591883) (lf 14966579355) (lf 14966579355)) (node (lf 1581245) (lf 981883680853770292) (lf 1581245) (lf 1581245)) (node (lf 105785658228184424664121374) (lf 1103478674856214536) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244337) (lf 6272640667264605274138) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 7674611231267590848538) (lf 155653)) (node (lf 35736342749209) (lf 116555749425163) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356244535) (lf 98964502921268) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269373598) (lf 1103492968507588616) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 10268778629) (lf 3228009) (lf 8781505954281794551846) (lf 10268778629)) (node (lf 11879637129) (lf 9060728944) (lf 11879637129) (lf 11879637129)) (node (lf 125907840311491) (lf 9150620988537844842550) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1103478676869480486) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9731940489) (lf 954857684640038923) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 83570400608280) (lf 16040468655) (lf 16040468655)) (node (lf 114912724033677) (lf 8412724209487914467392) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 8191029983444245594120) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768329) (lf 1116992772206690358) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 918828890439909420) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653250196) (lf 1008926169741606998) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138823) (lf 3309887) (lf 8560226083593100328986) (lf 1138823)) (node (lf 15235063971) (lf 9060614230) (lf 15235063971) (lf 15235063971)) (node (lf 864796144299327662) (lf 1035926878798266420) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1859683) (lf 1103464382010146836) (lf 1859683) (lf 1859683))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 936849889374634032) (lf 9887652990688889487364)) (node (lf 1044936280432230564) (lf 8412526029114077249560) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12027736550504384708614) (lf 918836586081779770) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016103) (lf 1103509463463952426) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161191059) (lf 94567329038380) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491191824) (lf 1026904286380720152) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449862223) (lf 954875278705459276) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 5534689831825006821388) (lf 8523817079) (lf 8523817079))) (node (node (lf 101165338624136) (lf 102262098051083) (lf 101165338624136) (lf 101165338624136)) (node (lf 9076653868811560468630) (lf 8265123224305089069100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120868889) (lf 126452293746774) (lf 8120868889) (lf 8120868889)) (node (lf 3211535) (lf 855765297221861396) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 108863999754272) (lf 1409392645)) (node (lf 99517413499043) (lf 119855223881739) (lf 99517413499043) (lf 99517413499043)) (node (lf 869299194305118384) (lf 864791191529979958) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 1103486372377247766) (lf 7047258181) (lf 7047258181))) (node (node (lf 385035) (lf 774702708119928856) (lf 1071965575314260038) (lf 385035)) (node (lf 6862972516324592599178) (lf 837753099346460696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077577) (lf 8412724206189379584058) (lf 15638077577) (lf 15638077577)) (node (lf 925797) (lf 134705745166440) (lf 925797) (lf 925797))) (node (node (lf 14295408787) (lf 981883684142137396) (lf 14295408787) (lf 14295408787)) (node (lf 12148170915) (lf 810742499382820908) (lf 12148170915) (lf 12148170915)) (node (lf 12396716473473078771728) (lf 1026932872743518284) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141303956300009) (lf 6272568601973985820684) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8043618172539877081226) (lf 105562176995392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 1116987273641852972) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 119855224062042) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 999881586956828694) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 828753601907441700) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 125353654616164) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13624729795) (lf 1008906378532274230) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780423) (lf 134703730999328) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695879) (lf 1035911484024225803) (lf 8560289163674697580624) (lf 1695879)) (node (lf 846771849111306380) (lf 8265060162915189489688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698520779) (lf 918839885556187200) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 1103512764146368586) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832446984211) (lf 918834384642424843) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973625493) (lf 837764097147093036) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 8486484175180238897236) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640414) (lf 909804095509102604) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214846487) (lf 1117004866834595916) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844221098) (lf 8412580087702768582708) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810637) (lf 1117018060370149476) (lf 1810637) (lf 1810637)) (node (lf 3260711) (lf 7305766419586253045782) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 8191147086930162090010) (lf 155659)) (node (lf 10625612834976808763408) (lf 116556688949259) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823350956063) (lf 981883683269722164) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 1103463281961631756) (lf 1843297) (lf 1843297))) (node (node (lf 1187977) (lf 3244399) (lf 828759099868315690) (lf 1187977)) (node (lf 15637733513) (lf 6862963498122637312024) (lf 15637733513) (lf 15637733513)) (node (lf 13758931077) (lf 1116992771602710582) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266164902) (lf 1103490771497566246) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940553) (lf 981879282806915083) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 8412697165899917639704) (lf 12819226791) (lf 12819226791)) (node (lf 990904631520952460) (lf 8486529200181396406336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 101164196823048) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 864793392365174842) (lf 2214797333) (lf 2214797333)) (node (lf 135802102669479) (lf 8412670155297269645356) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054807) (lf 1117012562409111638) (lf 6376054807) (lf 6376054807)) (node (lf 3211529) (lf 8781541968785162420236) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3440961) (lf 101166210138144) (lf 1204363)) (node (lf 12013887651) (lf 9060728918) (lf 12013887651) (lf 12013887651)) (node (lf 860289795624386718) (lf 837769592020877366) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504023779) (lf 1103475377126588436) (lf 15504023779) (lf 15504023779))) (node (node (lf 13758505101) (lf 3219847) (lf 8781541988576371720240) (lf 13758505101)) (node (lf 1044936280432214152) (lf 6863008534118911098904) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15503777987) (lf 8265096210403906191418) (lf 15503777987) (lf 15503777987)) (node (lf 16712016101) (lf 1103489672657010736) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013756563) (lf 94566456066059) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 1116976278525575192) (lf 12953460911) (lf 12953460911)) (node (lf 16040730831) (lf 1026932871938097228) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 6124985642184786214924) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404224882845061103626) (lf 954868683179196480) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953526455) (lf 9150566939844758159404) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248285167640) (lf 8412724223781565628506) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3326223) (lf 7453250299084138692628) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 127555697704992) (lf 4630683653)) (node (lf 15369347237) (lf 1035951066443415563) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231119024) (lf 8412634131997808754742) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13134550210374361710628) (lf 1103503964563554326) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 647215) (lf 837753102903230488) (lf 1071978769453793374) (lf 647215)) (node (lf 3288703019) (lf 837753102030815256) (lf 3288703019) (lf 3288703019)) (node (lf 127556637982856) (lf 1026922977138868282) (lf 127556637982856) (lf 127556637982856)) (node (lf 827437) (lf 1103492972131467326) (lf 827437) (lf 827437))) (node (node (lf 14295441557) (lf 1026919677798285323) (lf 14295441557) (lf 14295441557)) (node (lf 12282388627) (lf 7822239236948668891180) (lf 12282388627) (lf 12282388627)) (node (lf 15101206735) (lf 9150621000632472748108) (lf 15101206735) (lf 15101206735)) (node (lf 9445854497302812360888) (lf 8781325796003048243212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684845197) (lf 112155958018059) (lf 12684845197) (lf 12684845197)) (node (lf 1531963) (lf 7822239241346715402292) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 1026943868799320160) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 7010510428015306260502) (lf 3293467) (lf 3293467)))) (node (node (node (lf 319495) (lf 3440987) (lf 828759099599880230) (lf 319495)) (node (lf 12282290339) (lf 1117018061242564708) (lf 12282290339) (lf 12282290339)) (node (lf 15235375299) (lf 8265123229802647207990) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 1103473179177041956) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7600842271574581133446) (lf 83571944439832) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 954846689658306584) (lf 3288719399) (lf 3288719399)) (node (lf 8043708269824413548682) (lf 8486457142587358347328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856913489) (lf 1103512766159634536) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546408279781031942) (lf 100061329932299) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 8043645201829859950636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569923) (lf 9150593983432754987092) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 828755799320117260) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112411) (lf 116557561380948) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 8412634130898297126964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701911) (lf 136347898544240) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 8560181045397803286550) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 999900282681540634) (lf 548883)) (node (lf 1335331) (lf 123151745466379) (lf 1335331) (lf 1335331)) (node (lf 106115691405495) (lf 9150593965840568942644) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510223393) (lf 1103478675124649996) (lf 6510223393) (lf 6510223393))) (node (node (lf 221195) (lf 3482023) (lf 999900283755282474) (lf 221195)) (node (lf 12416491657) (lf 8043555118842196099096) (lf 12416491657) (lf 12416491657)) (node (lf 125908377247941) (lf 8265006138411358617658) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 1103512761730449446) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1543675923) (lf 1008900883859898412) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8412724187497681911832) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 1035933474928508992) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 828753600028393480) (lf 1859763) (lf 1859763))) (node (node (lf 101715094462613) (lf 102263641784378) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 954857687458938924) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272597) (lf 1117015860944044118) (lf 6510272597) (lf 6510272597)) (node (lf 3326217) (lf 8781559983183671934988) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3195205) (lf 101166478606368) (lf 1597587)) (node (lf 55528894275619) (lf 1008926169741606923) (lf 55528894275619) (lf 55528894275619)) (node (lf 175926223028256) (lf 837769593765707830) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892579) (lf 1103489670777962516) (lf 1892579) (lf 1892579))) (node (node (lf 112711552835717) (lf 3408255) (lf 909831590682116158) (lf 112711552835717)) (node (lf 10994520702001000833034) (lf 8043600154838469885976) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 15637995717) (lf 1008908577555529786) (lf 15637995717) (lf 15637995717)) (node (lf 16040878251) (lf 1103509463866605616) (lf 16040878251) (lf 16040878251))) (node (node (lf 46732801122323) (lf 864790088797028363) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460881) (lf 6862999537914772619308) (lf 12953460881) (lf 12953460881)) (node (lf 14966972615) (lf 8265123241897275113548) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 7010429357724455305228) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550660251) (lf 1008911878707740736) (lf 12550660251) (lf 12550660251)) (node (lf 16711622839) (lf 9150593961442522431532) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905947) (lf 1008926171754922074) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 8560145015501272629268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 936853181466918944) (lf 11074084997)) (node (lf 99517413499013) (lf 1117015862219309152) (lf 99517413499013) (lf 99517413499013)) (node (lf 5033730115) (lf 8043735279319965663286) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 134701180551200) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1302673) (lf 954846689523597323) (lf 8560181067388035842110) (lf 1302673)) (node (lf 3288703013) (lf 8265006119719660945432) (lf 3288703013) (lf 3288703013)) (node (lf 50033081294923) (lf 9150620990736868098106) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856897071) (lf 1103509465208782916) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12147925125) (lf 98965107114036) (lf 12147925125) (lf 12147925125)) (node (lf 1482805) (lf 819749698637578284) (lf 1482805) (lf 1482805)) (node (lf 15101206673) (lf 1117004866230616140) (lf 15101206673) (lf 15101206673)) (node (lf 2105589) (lf 828747003226963980) (lf 2105589) (lf 2105589))) (node (node (lf 103364428988556) (lf 1026932874287022156) (lf 103364428988556) (lf 103364428988556)) (node (lf 1414164371814563866) (lf 819754096684089396) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853205) (lf 1117015860944175200) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 7305703369191469744150) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3244383) (lf 909828290939273254) (lf 1368199)) (node (lf 15503646887) (lf 126451354222603) (lf 15503646887) (lf 15503646887)) (node (lf 11953868503918561476612) (lf 8486511180285328752694) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128108608413863) (lf 1103486373316771876) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473613) (lf 819749699241558060) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 8486457120597125791768) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 981890277923536960) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161841) (lf 666607513789169672) (lf 7584161841) (lf 7584161841))) (node (node (lf 711652314142883974) (lf 1026920779659116598) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11437260579116744491030) (lf 7822338316140471222316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5704933397) (lf 9150611997831264501844) (lf 5704933397) (lf 5704933397)) (node (lf 3187075) (lf 8191120057635816423436) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 1008922871206674443) (lf 6375858207) (lf 6375858207)) (node (lf 1548475) (lf 8265096207105371308084) (lf 1548475) (lf 1548475)) (node (lf 69825364418591) (lf 134699301470216) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326251) (lf 765696601867157530) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 8191210137324945391642) (lf 1138821)) (node (lf 3422871587) (lf 125353654517846) (lf 3422871587) (lf 3422871587)) (node (lf 106115691372703) (lf 9150611980239078457396) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668572) (lf 1103492968776024076) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1269899) (lf 3252619) (lf 8560226092389193351210) (lf 1269899)) (node (lf 15637881009) (lf 9150359763266782461976) (lf 15637881009) (lf 15637881009)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098148) (lf 1103489672254357546) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 5570224147) (lf 1035922479140667403) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446957) (lf 1008889887871205400) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 105561572900928) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 8191210127429340741640) (lf 2007269) (lf 2007269))) (node (node (lf 84122707067016) (lf 1008908580172857402) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653869361651925158) (lf 1035922479141011500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272537) (lf 1117018059967332438) (lf 6510272537) (lf 6510272537)) (node (lf 3260685) (lf 675621310113693716) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3162439) (lf 936845484885409824) (lf 872488965)) (node (lf 10773348923200854310916) (lf 119854284357639) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389105) (lf 864791189785149494) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859747) (lf 1103473178237517846) (lf 1859747) (lf 1859747))) (node (node (lf 253969) (lf 3539327) (lf 1071961177267748926) (lf 253969)) (node (lf 11611234467) (lf 819738703521300504) (lf 11611234467) (lf 11611234467)) (node (lf 15637995657) (lf 102263037804602) (lf 15637995657) (lf 15637995657)) (node (lf 15973761194) (lf 134703463465030) (lf 15973761194) (lf 15973761194))) (node (node (lf 10268876947) (lf 954862082686615563) (lf 10268876947) (lf 10268876947)) (node (lf 3959857203) (lf 8264952087519248678956) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 8412724216084984234060) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 7674512144379207122956) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 1035933474257109003) (lf 14698373275) (lf 14698373275)) (node (lf 12416622745) (lf 9150611975841031946284) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224209946) (lf 1035947768579670106) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227927) (lf 792716001010778134) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 1044949469739221024) (lf 13221601413)) (node (lf 56628540137507) (lf 1035953265466703883) (lf 56628540137507) (lf 56628540137507)) (node (lf 13356277955) (lf 954863184077553718) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 16443179040) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433739) (lf 1008889888475185176) (lf 8560289153779092930622) (lf 1433739)) (node (lf 97318390243469) (lf 864774699795087384) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 1116994970625966138) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503521126143398363182) (lf 1103509465343000646) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7822230218758660702340) (lf 98964502642699) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 169328347742228) (lf 8264979109117012951084) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107603027) (lf 116555749441620) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 8191048000041778364428) (lf 2007229) (lf 2007229))) (node (node (lf 990895282450497676) (lf 112157702848519) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 103916399583387) (lf 8486340042399976734772) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305037) (lf 9150621013826612281444) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 936849887629803542) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 1071957877524906022) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 136347495825415) (lf 12416508069) (lf 12416508069)) (node (lf 13758931139) (lf 1026920778115612726) (lf 13758931139) (lf 13758931139)) (node (lf 135805726941383) (lf 1103503965503078436) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 918828891043889196) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 981868287690981400) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082885) (lf 105561572687936) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 6493929528659879837704) (lf 974899) (lf 974899))) (node (node (lf 1253401) (lf 100063074762759) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503480342) (lf 8412634126500250615852) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098999269653364932) (lf 1035944470984310868) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260675) (lf 891813890684928012) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 1026937272601968724) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 1008905279020646452) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195727) (lf 134702523547656) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260721) (lf 828753601236353050) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 8191120065332397817882) (lf 286725)) (node (lf 35736342700049) (lf 1117009264881107028) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823350956091) (lf 8265123228703135580212) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708908190) (lf 1103503963624030216) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 10268778629) (lf 3309929) (lf 8191246172719034187814) (lf 10268778629)) (node (lf 15637815463) (lf 8456634379) (lf 15637815463) (lf 15637815463)) (node (lf 125908377182403) (lf 1035927978309894198) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 134702523793446) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456909) (lf 954857688331354156) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 1116976278525362200) (lf 11745452199) (lf 11745452199)) (node (lf 990906280989769924) (lf 8486511185782886891584) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007267) (lf 8559964864919107715080) (lf 2007267) (lf 2007267))) (node (node (lf 2214797335) (lf 100064618856502) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 954857684774584364) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151175) (lf 1026940568519524438) (lf 5839151175) (lf 5839151175)) (node (lf 3547567) (lf 8191210129628363997196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3350935) (lf 8781587012478017601562) (lf 1204359)) (node (lf 11476983971) (lf 7516897291) (lf 11476983971) (lf 11476983971)) (node (lf 864796144299327646) (lf 1116991671688364084) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6913040483) (lf 134700106776596) (lf 6913040483) (lf 6913040483))) (node (node (lf 9887797105876965343236) (lf 3473785) (lf 999900284157935664) (lf 9887797105876965343236)) (node (lf 1044931881714614408) (lf 8486313005409049673752) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12027736550504854511622) (lf 9150503897146556252218) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16712016103) (lf 1103512761998884906) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403111059) (lf 1116987274648551468) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 1035911484695953432) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448523) (lf 954875279644983372) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 5682263784414951669772) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 102263037575179) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 8412697176895033917484) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967193) (lf 136347495825494) (lf 8120967193) (lf 8120967193)) (node (lf 3244303) (lf 828753600833699860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 111063023042592) (lf 2483134469)) (node (lf 125905692565667) (lf 1026943869403299936) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545776) (lf 9150449851752004452406) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258149) (lf 1103489670912180246) (lf 7047258149) (lf 7047258149))) (node (node (lf 647179) (lf 810731504870522904) (lf 999913478834339920) (lf 647179)) (node (lf 1417261) (lf 8264979098121896673304) (lf 1417261) (lf 1417261)) (node (lf 127557309087940) (lf 1008908578629353530) (lf 127557309087940) (lf 127557309087940)) (node (lf 925773) (lf 134706147819630) (lf 925773) (lf 925773))) (node (node (lf 117110136283283) (lf 1008905279020367879) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 6863008545114027376684) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755344) (lf 9150611993433217990732) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 141303956299961) (lf 7010438364923710062604) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10403094669) (lf 105561572507659) (lf 10403094669) (lf 10403094669)) (node (lf 136902151184537) (lf 94566456623148) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 1117012562812010586) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 1044917583901622294) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3342681) (lf 828755800930730020) (lf 1105927)) (node (lf 10847144912193109417990) (lf 1117018059967332359) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161600707) (lf 100063075024950) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 134704133701664) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 83571944325144) (lf 8781650092559614853200) (lf 1433759)) (node (lf 846773498580074636) (lf 8412634115505134338072) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893198019) (lf 954868679890862144) (lf 13893198019) (lf 13893198019)) (node (lf 131407076245678) (lf 1103503968455868496) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84022336846697872777953286) (lf 954863185621057590) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 7527136367765052981292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698586323) (lf 981901274516242516) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 6272631652368769122316) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228128799) (lf 1117004865827602443) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844221082) (lf 864790092018352180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 1117019159479058534) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 8191210135125922136086) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3408183) (lf 855785094605422618) (lf 286731)) (node (lf 10625756950164884619280) (lf 119855827861590) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216705591) (lf 8412724202890844700724) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 134699569905676) (lf 6510338129) (lf 6510338129))) (node (node (lf 1253513) (lf 3285391) (lf 891813892698193962) (lf 1253513)) (node (lf 12416589989) (lf 7527046284777389129752) (lf 12416589989) (lf 12416589989)) (node (lf 15369674949) (lf 7527136375461634375738) (lf 15369674949) (lf 15369674949)) (node (lf 1908841) (lf 1103492970520854566) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 981879286095626284) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 8486484142194890063896) (lf 16040452263) (lf 16040452263)) (node (lf 990906280989720716) (lf 1026926275673751616) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023635) (lf 855758700152094728) (lf 2023635) (lf 2023635))) (node (node (lf 1677893641) (lf 918836583665713163) (lf 1677893641) (lf 1677893641)) (node (lf 135802102669463) (lf 8486457131592242069548) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839052823) (lf 1026943867054456918) (lf 5839052823) (lf 5839052823)) (node (lf 3227913) (lf 7674755338759085572108) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3522881) (lf 855775192826560544) (lf 1335435)) (node (lf 15235113123) (lf 8456421387) (lf 15235113123) (lf 15235113123)) (node (lf 1581121) (lf 8264979114614571089974) (lf 1581121) (lf 1581121)) (node (lf 1876195) (lf 1103478675661520916) (lf 1876195) (lf 1876195))) (node (node (lf 112711552868493) (lf 3416479) (lf 8191291214212866113584) (lf 112711552868493)) (node (lf 1400875) (lf 7084369463003828371480) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 8412670162993851039802) (lf 15503843527) (lf 15503843527)) (node (lf 1908965) (lf 1103490772168654896) (lf 1908965) (lf 1908965))) (node (node (lf 14161240211) (lf 819754097288069172) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 83571340345368) (lf 12953460909) (lf 12953460909)) (node (lf 13893198023) (lf 1035940071327055948) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 6272559594774731063308) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404368998033136959498) (lf 105562176667712) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288719513) (lf 981879285223211052) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549304248956272664) (lf 8486511200076538052698) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3178773) (lf 855785094202769428) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 130854232637472) (lf 4630814725)) (node (lf 12148056197) (lf 123154362925152) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620096901296) (lf 918834387058524214) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108474179749) (lf 1103509462121775126) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370723245044590002182) (lf 864774695634010123) (lf 1071984267011932264) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 7822284261949826400280) (lf 24741897609229) (lf 24741897609229)) (node (lf 127557309087880) (lf 9150611983537613340730) (lf 127557309087880) (lf 127557309087880)) (node (lf 630829) (lf 1103503967247908926) (lf 630829) (lf 630829))) (node (node (lf 99516071190661) (lf 1026919680415924276) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824099) (lf 819749695953223724) (lf 12550824099) (lf 12550824099)) (node (lf 15101206733) (lf 1035940072937799756) (lf 15101206733) (lf 15101206733)) (node (lf 1153058410315284664) (lf 6125012663782550487052) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832328845) (lf 112159514869836) (lf 14832328845) (lf 14832328845)) (node (lf 34638576050203) (lf 8264961099116549947444) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 1035951067114553440) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326235) (lf 7305658333195195957270) (lf 3326235) (lf 3326235)))) (node (node (node (lf 581639) (lf 3490139) (lf 855785095410728998) (lf 581639)) (node (lf 15503515811) (lf 125353386295396) (lf 15503515811) (lf 15503515811)) (node (lf 8338874188302428700867) (lf 8412697182392592056374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 1103475378200330276) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1187857) (lf 83571339624459) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 8043735262827291246616) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 954868681635692608) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 5460866824533992112136) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615582834835) (lf 981884780365135883) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424645268) (lf 8412580083304722071596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569875) (lf 1008922873220038740) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 7010528436916257636364) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596059) (lf 981901273039798283) (lf 6375596059) (lf 6375596059)) (node (lf 12953559227) (lf 918833287546896436) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701855) (lf 1103458883646619656) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244331) (lf 8781541974282720559126) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 1044936278955327514) (lf 548899)) (node (lf 2617548835) (lf 123154631229526) (lf 2617548835) (lf 2617548835)) (node (lf 106115691405487) (lf 1008905281033994292) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025212113) (lf 134702523580428) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 352267) (lf 3359091) (lf 1044936280029069354) (lf 352267)) (node (lf 15637880997) (lf 8264916047727113371672) (lf 15637880997) (lf 15637880997)) (node (lf 117111747289221) (lf 8412580091001303466042) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642341) (lf 1103478677137915946) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812111379) (lf 1026915282100977708) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 8486511163792654336024) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 9150620994035402981440) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 8191102041038283653128) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462601) (lf 102260353220619) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505322663) (lf 981879282807259180) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120885333) (lf 123153758814294) (lf 8120885333) (lf 8120885333)) (node (lf 3178765) (lf 8191291194421656813580) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3227973) (lf 999892582073188384) (lf 1597603)) (node (lf 29140078338053) (lf 1026940568519524363) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926222913568) (lf 9150422830154240180278) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 1103492969312894996) (lf 15504007363) (lf 15504007363))) (node (node (lf 13758734477) (lf 3441023) (lf 936853188446388286) (lf 13758734477)) (node (lf 10994520702000933650442) (lf 8264961083723387158552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13356277897) (lf 1026922976333447226) (lf 13356277897) (lf 13356277897)) (node (lf 16040681643) (lf 1103512762401538096) (lf 16040681643) (lf 16040681643))) (node (node (lf 46732801155093) (lf 918833289090400308) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446912544912) (lf 7527082324569524437036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 8412697194487219961932) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698143899) (lf 1008911876090232843) (lf 14698143899) (lf 14698143899)) (node (lf 136901614297241) (lf 1008900882987483180) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 1026940569324912730) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326229) (lf 7674755343157132083220) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3293521) (lf 999903577189629984) (lf 13221568645)) (node (lf 125905692565637) (lf 123154363039840) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033746499) (lf 8265096208204882935862) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 134701314785312) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433745) (lf 83571944112152) (lf 8781541996272953114686) (lf 1433745)) (node (lf 97318390292645) (lf 8412580072309605793816) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 1035930177333149754) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574767) (lf 1103512763743715396) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295408773) (lf 98963563118603) (lf 14295408773) (lf 14295408773)) (node (lf 29140480991253) (lf 7084387488397454164012) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322190992) (lf 1008922871206690900) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105565) (lf 7010456379322219577356) (lf 2105565) (lf 2105565))) (node (node (lf 120956615032972) (lf 1026932871938015243) (lf 120956615032972) (lf 120956615032972)) (node (lf 1414162721943142426) (lf 7084387492795500675124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 123153758945376) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 8781442895090918227990) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3277151) (lf 936849888703545382) (lf 1630343)) (node (lf 127005875298467) (lf 1117019160485757030) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953940561512599404548) (lf 1008906379606097974) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143526599) (lf 1103489671851704356) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 819749693805658123) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 954846691403137048) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 1026926274868330560) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 828743704423596040) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 819738705199775878) (lf 1026920777309929483) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512784544503578662) (lf 918828887755554860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704818709) (lf 1026937271729553492) (lf 5704818709) (lf 5704818709)) (node (lf 3195139) (lf 8560054939110678544396) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 1008922874092453972) (lf 10671579287) (lf 10671579287)) (node (lf 12953559221) (lf 8412670159695316156468) (lf 12953559221) (lf 12953559221)) (node (lf 105785658228184424664186958) (lf 1103472077786349576) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3178801) (lf 909811792090497050) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 7674755346455666966554) (lf 1204357)) (node (lf 11208532131) (lf 126452897726550) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309487) (lf 1026919679543509044) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564942032) (lf 1103503963892465676) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1400971) (lf 3375481) (lf 855785096081817648) (lf 1400971)) (node (lf 15637815433) (lf 7527082313574408159256) (lf 15637815433) (lf 15637815433)) (node (lf 56630687948871) (lf 8043699252721969889338) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 1103490771766001706) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10134659219) (lf 94565516541959) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 8486529178191163850776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 1116998269160849472) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 8560145008904202862600) (lf 2007253) (lf 2007253))) (node (node (lf 101165338640532) (lf 1026922976333217803) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653869361651925142) (lf 94565516886060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885273) (lf 125352782102614) (lf 8120885273) (lf 8120885273)) (node (lf 3293453) (lf 828744804740546580) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1044931877552914464) (lf 1409359877)) (node (lf 11611185315) (lf 119854284357643) (lf 11611185315) (lf 11611185315)) (node (lf 141300197744817) (lf 8265006136212335362102) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 1103475377260806166) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 126452897726475) (lf 999906881764573252) (lf 385041)) (node (lf 12550774955) (lf 7084387477402337886232) (lf 12550774955) (lf 12550774955)) (node (lf 15638077637) (lf 8412697184591615311930) (lf 15638077637) (lf 15638077637)) (node (lf 15973564586) (lf 134703731900490) (lf 15973564586) (lf 15973564586))) (node (node (lf 99516071190675) (lf 98965106901044) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 8412526040109193527340) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 1008918474234003532) (lf 62128917192781) (lf 62128917192781)) (node (lf 136356019617974) (lf 8191020978444014092300) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 120407194820755) (lf 105562176880704) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622837) (lf 1026915281496997932) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 9150621008329054142554) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 101165136347158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 1071971067906097184) (lf 11074183301)) (node (lf 56628540203047) (lf 125351842578439) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 9150539923744552026166) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 134702925594656) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695883) (lf 1026904286984699928) (lf 8781695118660283990078) (lf 1695883)) (node (lf 846773498580123812) (lf 7822338305145354944536) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893214411) (lf 8412634137495366893632) (lf 13893214411) (lf 13893214411)) (node (lf 110621361578709332299202606) (lf 1103512763877933126) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1237015) (lf 837769590141796363) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 8412553061706957799468) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933443) (lf 1117009263874195540) (lf 5704933443) (lf 5704933443)) (node (lf 1810621) (lf 8559982881516640485388) (lf 1810621) (lf 1810621))) (node (node (lf 120958896734348) (lf 112159246647372) (lf 120958896734348) (lf 120958896734348)) (node (lf 105015911276715) (lf 837768495193604148) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843421) (lf 1035953267077333092) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 999900282413105174) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188959098322862084) (lf 3391845) (lf 7305766428382346068006) (lf 1188959098322862084)) (node (lf 11208532105) (lf 136348502524016) (lf 11208532105) (lf 11208532105)) (node (lf 14295802051) (lf 9150611981338590085174) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941351) (lf 1103509463061299236) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 918828887084204043) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1008889885857857560) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082829) (lf 8265123235300205346880) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 828744803935240200) (lf 811059) (lf 811059))) (node (node (lf 18143619768341) (lf 100064618741814) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091763) (lf 8486421102795223040044) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098999269653364884) (lf 1117009263874408532) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293443) (lf 909828289194442764) (lf 3293443) (lf 3293443))) (node (node (lf 14966579351) (lf 1035944471588290644) (lf 14966579351) (lf 14966579351)) (node (lf 1548469) (lf 1026919677798563892) (lf 1548469) (lf 1548469)) (node (lf 123710025195679) (lf 1103486371437723656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 828755800259641370) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 828759098794573850) (lf 548869)) (node (lf 53330676293657) (lf 1117009265149542484) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356211759) (lf 8412697181293080428596) (lf 35738356211759) (lf 35738356211759)) (node (lf 123160269275294) (lf 1103509461182251016) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 1122437) (lf 3342697) (lf 8560289140584953397286) (lf 1122437)) (node (lf 12416508041) (lf 136348502573176) (lf 12416508041) (lf 12416508041)) (node (lf 14295867589) (lf 1116992771199991862) (lf 14295867589) (lf 14295867589)) (node (lf 8781695141208057757862) (lf 1103486373450989606) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940557) (lf 94567060389932) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 83571340132376) (lf 12819226795) (lf 12819226795)) (node (lf 936861435992506508) (lf 1008911877164236864) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007251) (lf 7453178234893030866952) (lf 2007251) (lf 2007251))) (node (node (lf 1677910025) (lf 100064014286859) (lf 1677910025) (lf 1677910025)) (node (lf 135802505339063) (lf 8043735273822407524396) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376054855) (lf 1035947767908483158) (lf 6376054855) (lf 6376054855)) (node (lf 3383707) (lf 7453376395475658784780) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3375425) (lf 8781650062872800903194) (lf 1335431)) (node (lf 12013854883) (lf 136348502523990) (lf 12013854883) (lf 12013854883)) (node (lf 864796144299262110) (lf 7527109351664846848054) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6778806339) (lf 1103472078591655956) (lf 6778806339) (lf 6778806339))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 1044936280431722544) (lf 81000834017446539126980612)) (node (lf 1044936279761125512) (lf 810731503327019032) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 98531217821735768159698950) (lf 918836587021303866) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908967) (lf 134702523875376) (lf 1908967) (lf 1908967))) (node (node (lf 12013723795) (lf 1116987273641295883) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 9150620972045170425880) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 981896874993303628) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 666609712812425228) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 918839886160166976) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 8486484153190006341676) (lf 12416639157) (lf 12416639157)) (node (lf 1549304248956272724) (lf 8456634454) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3260687) (lf 7010510426915794632724) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 114361557975072) (lf 4630618117)) (node (lf 12148121765) (lf 1026943867054456843) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231151800) (lf 7822338321638029361206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731139018789) (lf 1103490770423824406) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385055) (lf 819738704125280280) (lf 1044949475108126800) (lf 385055)) (node (lf 26941055131685) (lf 8412553050711841521688) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362498449544) (lf 1008908579568877626) (lf 114362498449544) (lf 114362498449544)) (node (lf 925741) (lf 1103489673596534846) (lf 925741) (lf 925741))) (node (node (lf 10268876933) (lf 1008905281637974068) (lf 10268876933) (lf 10268876933)) (node (lf 12550856883) (lf 7084369473998944649260) (lf 12550856883) (lf 12550856883)) (node (lf 14027448525) (lf 1026932873683042380) (lf 14027448525) (lf 14027448525)) (node (lf 141303956185273) (lf 7453160222693544607756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12684845205) (lf 954875276826345483) (lf 12684845205) (lf 12684845205)) (node (lf 16711622809) (lf 6863008549512073887796) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 1026943867859796064) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 7305649325995941199894) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3359067) (lf 7453250307880231714852) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1117018060974129252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235342531) (lf 1116992771199778870) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 134705073340448) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695903) (lf 83570400100363) (lf 8781695136252470034526) (lf 1695903)) (node (lf 1433647) (lf 918817894384107544) (lf 1433647) (lf 1433647)) (node (lf 14698537163) (lf 8265096213702441074752) (lf 14698537163) (lf 14698537163)) (node (lf 7584211049) (lf 1103509466953613406) (lf 7584211049) (lf 7584211049))) (node (node (lf 84023517438318590189256710) (lf 954863182198259723) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 7822284272944942678060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916739) (lf 8412724220483030745172) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 828753600296828940) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375612447) (lf 112158642372619) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844155546) (lf 864790092957876276) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034775) (lf 126452293828710) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 8560145016600784257046) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3424567) (lf 909828290133966874) (lf 548875)) (node (lf 10625756967207516225552) (lf 119852807929867) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 96111964126363120197550110) (lf 8486511179185817124916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338081) (lf 1103472078054785036) (lf 6510338081) (lf 6510338081))) (node (node (lf 1138699) (lf 3309935) (lf 909828291207708714) (lf 1138699)) (node (lf 11879620745) (lf 7822194189957278826520) (lf 11879620745) (lf 11879620745)) (node (lf 14295801989) (lf 7822284280641524072506) (lf 14295801989) (lf 14295801989)) (node (lf 62129454243941) (lf 1103503965637296166) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 936845489248239752) (lf 1008900883591462956) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16040583343) (lf 981868289167409176) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 9150611986836148224064) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 999873890375434248) (lf 2023603) (lf 2023603))) (node (node (lf 2214797321) (lf 954865384644313146) (lf 2214797321) (lf 2214797321)) (node (lf 105015642841255) (lf 954857686519414828) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470487) (lf 1035951066443415638) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260681) (lf 8191264172823892541452) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3547567) (lf 936839987327189024) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1008926169741606919) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356162593) (lf 8412553067204515938358) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 134702523645972) (lf 15369789635) (lf 15369789635))) (node (node (lf 11610988677) (lf 3359103) (lf 8560289146082511536176) (lf 11610988677)) (node (lf 90067113590792198824411146) (lf 7822239225953552613400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1035941177349128326) (lf 954865383100809274) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040041) (lf 1103492971191943216) (lf 2040041) (lf 2040041))) (node (node (lf 7748434236364146507923) (lf 819754091852234763) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 1116976278928293912) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 112157702930508) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 6493920523659648335884) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590957989897410068490) (lf 105558888153099) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 8412724198492798189612) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549304248956256280) (lf 1008926170815397978) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 3195157) (lf 936849887495585812) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 891817184522125344) (lf 9463472261)) (node (lf 15369412773) (lf 123152819290123) (lf 15369412773) (lf 15369412773)) (node (lf 1597507) (lf 918834387998048310) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004484) (lf 1103486372645683226) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1187979) (lf 918817895927611416) (lf 8191237178713918963774) (lf 1187979)) (node (lf 3020251173) (lf 864774697110732824) (lf 3020251173) (lf 3020251173)) (node (lf 127557309071496) (lf 1026922978078392378) (lf 127557309071496) (lf 127557309071496)) (node (lf 1957999) (lf 1103509464806129726) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 1035926879402246196) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824083) (lf 8043600165833586163756) (lf 12550824083) (lf 12550824083)) (node (lf 14027432081) (lf 1117004865827897420) (lf 14027432081) (lf 14027432081)) (node (lf 1121531563521933496) (lf 6272586616372495335436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12684796045) (lf 981896874993221643) (lf 12684796045) (lf 12684796045)) (node (lf 1414164371814629418) (lf 8486322028001467220020) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 990912328639266970) (lf 9150621011627589025888) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178785) (lf 8191102048734865047574) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122439) (lf 3162463) (lf 882806693175001126) (lf 1122439)) (node (lf 12282355879) (lf 125352782102539) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 981884781841825846) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1103478676735262756) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1140957193) (lf 810742499986800684) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 8265096191712208519192) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 9150539929242110165056) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 7453115184498247565320) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985504407) (lf 1008906381149601846) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 864785693971841068) (lf 1499191) (lf 1499191)) (node (lf 981901281160872082) (lf 8486529211176512684116) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 141303889002688) (lf 7305676342096147333132) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 4228112407) (lf 1008922871206674439) (lf 4228112407) (lf 4228112407)) (node (lf 12685107381) (lf 9150503893848021368884) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 1103463281693196296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 8191291199919214952470) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 1071957876719599642) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 125353386082390) (lf 2885984291) (lf 2885984291)) (node (lf 106115691405471) (lf 8486529193584326639668) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345490641) (lf 1103486371706159116) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 614411) (lf 3391859) (lf 7453340383171314171946) (lf 614411)) (node (lf 15637717129) (lf 8412490000317058220056) (lf 15637717129) (lf 15637717129)) (node (lf 125907840311429) (lf 8486367067296275890234) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621357445551800420) (lf 134702523826218) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5570207763) (lf 1026915279751708683) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446959) (lf 1008889886931681304) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 1035933475868033088) (lf 7449747535) (lf 7449747535)) (node (lf 1108019663920054450) (lf 855785093397463048) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 101715094446217) (lf 981886979388424203) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505322647) (lf 1008900880974135340) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839167513) (lf 1035953265466703958) (lf 5839167513) (lf 5839167513)) (node (lf 3195149) (lf 8560289126291302236172) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 101166881308704) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 1026940571136852058) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421881) (lf 7527136373262611120182) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 1103509461987557396) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 999903583229689918) (lf 7527046280383705464964)) (node (lf 102816082665643) (lf 819738702581776408) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638077639) (lf 102262098280506) (lf 15638077639) (lf 15638077639)) (node (lf 15235375275) (lf 134702926594110) (lf 15235375275) (lf 15235375275))) (node (node (lf 10182836929063844724740) (lf 918833285130780683) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 810742496698466348) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 981896876469731404) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 7305577262904345001996) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 1026926277217255488) (lf 12550627475) (lf 12550627475)) (node (lf 12953526453) (lf 8486529189186280128556) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275530) (lf 9150612001129799385178) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 8191291198819703324692) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 1044939574134423584) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 123153758814219) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5570617411) (lf 8412670160794827784246) (lf 5570617411) (lf 5570617411)) (node (lf 1099005867796758692) (lf 134701583253536) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1695889) (lf 981868287690473479) (lf 8191291221909447508030) (lf 1695889)) (node (lf 97318390292621) (lf 864774698855563288) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175202411205714526218) (lf 1116994970223247418) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 69826438291535) (lf 1103492972668338246) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295670933) (lf 1116991672695062580) (lf 14295670933) (lf 14295670933)) (node (lf 169328347856932) (lf 7527109346167288709164) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728595) (lf 1026937269984608340) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 7305604284502109274124) (lf 2105533) (lf 2105533))) (node (node (lf 120958896783508) (lf 1026932874555457612) (lf 120958896783508) (lf 120958896783508)) (node (lf 11584834533905444192282) (lf 8264979113515059462196) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810651) (lf 1117015861346893920) (lf 1810651) (lf 1810651)) (node (lf 3326241) (lf 855785094336987158) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122313) (lf 3318163) (lf 999900283486847014) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1117019159478976523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565910645915652) (lf 1008906380545622070) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526567) (lf 1103490771363348516) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 837764092583575563) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 9150539907251877609496) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 105560633163840) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 675614713043927048) (lf 974947) (lf 974947))) (node (node (lf 819742003801809030) (lf 1035927978913873974) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11437512784544503578646) (lf 8043699245025388494892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531270608053633044) (lf 1035944470044786772) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 8781415867995595816972) (lf 3227907) (lf 3227907))) (node (node (lf 12819095707) (lf 1026937272333533268) (lf 12819095707) (lf 12819095707)) (node (lf 12953559213) (lf 954862084565925940) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 1103473177297993736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211569) (lf 936833390257373210) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 8191264180520473935898) (lf 1335429)) (node (lf 11476967587) (lf 126450683002891) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309471) (lf 1035926877858742324) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589668560) (lf 1103509461450686476) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1663115) (lf 3408249) (lf 891813893100847152) (lf 1663115)) (node (lf 15637880969) (lf 810731501582188568) (lf 15637880969) (lf 15637880969)) (node (lf 12027664488512300269574) (lf 8265060181606887161914) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257893) (lf 1103492970789290026) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403094675) (lf 94567060602924) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678124) (lf 1026904285441196056) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6375989319) (lf 954875276960628812) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 8191246156226359771144) (lf 2007221) (lf 2007221))) (node (node (lf 828746454143238280) (lf 1035930175722176523) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 1116987273641639980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967253) (lf 126451354222678) (lf 8120967253) (lf 8120967253)) (node (lf 3326221) (lf 7453178241490100633620) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 1071953475719790624) (lf 2483101701)) (node (lf 12148056227) (lf 119856096477274) (lf 12148056227) (lf 12148056227)) (node (lf 106115557171377) (lf 8412580088802280210486) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139264549) (lf 1103478675795738646) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 647185) (lf 774702707851493400) (lf 999907981276201030) (lf 647185)) (node (lf 12550791339) (lf 7527109335172172431384) (lf 12550791339) (lf 12550791339)) (node (lf 14027366537) (lf 981886980865081402) (lf 14027366537) (lf 14027366537)) (node (lf 15168258218) (lf 134704134553680) (lf 15168258218) (lf 15168258218))) (node (node (lf 117108257235091) (lf 98961818288139) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 810742498443296812) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632502292496) (lf 1008918475173527628) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 8559955859918876213260) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 105560632983563) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614280857) (lf 1035922479812231212) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610379350219) (lf 1035947769519194202) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 855766396733489174) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 1044957166320730144) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 125353386180708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161584323) (lf 954863185017077814) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 134703328296992) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302663) (lf 1026904284635267083) (lf 8560289158177139441734) (lf 1302663)) (node (lf 792728653582860428) (lf 918817892639277080) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410282221763) (lf 8486421113790339317824) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584176538181550126) (lf 1103503968053215306) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 30238650343447) (lf 864791188308672523) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 8486340038001930223660) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 116556688965716) (lf 6107619411) (lf 6107619411)) (node (lf 140753864720572) (lf 8781343810401557757964) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1302559) (lf 112157702848523) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 7822284277342989189172) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 1117018059967430756) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 1044936278686892054) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188963496369373188) (lf 3359079) (lf 8191210143922015158310) (lf 1188963496369373188)) (node (lf 15637733541) (lf 136347495825419) (lf 15637733541) (lf 15637733541)) (node (lf 15369543875) (lf 1026920779055136822) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 1103512761596231716) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 918828891312324652) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 1026904284635775000) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 8412697187890150195264) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 7010438362724686807048) (lf 679987) (lf 679987))) (node (node (lf 13745439023113) (lf 100063074762763) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 918828889500385324) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 116556689178708) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 1044936278015803404) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 1035944469373550603) (lf 14966841503) (lf 14966841503)) (node (lf 1548461) (lf 1035926877187522612) (lf 1548461) (lf 1548461)) (node (lf 123160269373646) (lf 1103489669972656136) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326257) (lf 7010528444612839030810) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p37981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f263f787c8889721dc411444388961d5c22152598bd62e52426c82510991f0e45487c28fcb024407982d1008a028a3bec0170efa1f9292bc0330931495604d81f92491494e01a84988f4f05b4097426180d60982066c7a70199494608a81aaa49f01ac1b891a4a49b0434925c52701d5492608692478a5203aa3bfc77f014d491619580ea8f6722343d952438dde1502920c42f041548fe04a91c8a47b20ec3c4523b8f8a20f291cc3b1073548de8f48210a46b115426c51a5a34a03328c3c2f1230d48ce0c7820ca46304348d5522f907a21264558848a357027417e80ea8f43019c06687a111521e2403e8005115920fe06691ab02cd1e9606687a10f4a22a444d8789107e01ec003849ea45b03343d087a51152226c3c4883f245a127a8e7c07305fe03aa040c081239e0842916c00700f948ae1b89194a4530dc48e45227816a1432912d1cd0fd9488e07c85190ef14886288806708aa128290fc0670941487642785408f571eac06644118ec2104290dc0cd0f4222a43c4807ca433019c0c18166a42f18448855215a39a214a3bcc0670ef146263d080cc915b46241304897915a225c380520d80ce4832909d1cd0ff1484607b920f80ce0202906c03f00f1482e0c180f705d64652904c6111425481e033804100f548162178324a40718442a1519580ce46c443b87e504be00440029194a363019c3c887bf236146968d282649043223441052018f761f1a8ffc8770fe120d644d8834a3fb087c1704845904a21123bfc77f01991e8e3d180cca21703342a1910b0f4147ee8e7820aa3f3019c07780a300f647de8e68798855f0f3415751f58bce372a8f9c1f723e30c0421351ef812a0aba8f6c405086147ae4598817915a205a8f4c7bb0fa51fbe44687eea3cf215c412879ea3cb1fc443b879ca3c72284415477d90ee1df28f0c7230e8144b64598869915a21a2450c8a311411ea63d480cc90b322b442c481586760d623f4c7e9225a0c723c3c4310f0e20528efc72d0bd61d9a8eec33b06ad476e0fb842aa3b30cf420683d0915f22c445791768f5f1ebc455878aa3af14ac07551d58a6e18128e3c07103f60e140b851978676471a3f5c2b1019a465c3f551d391521fa28e8c42d06491f8644d87e0a39f1f4c8e6c89b0f19472e0c1820aa39301a406691ab02d5471e1ab915307a147164588814a387039c21551c186ae45d68b987408fef1fac3fb8320900745d43a047818f0208c440183568f2f22ac3cb5183a3060c828dac09500d608648da82b1237f1f7c8d4c8ab0fd546968d487e08fbb01ac8da477f8f4222a43ca47738fba1f943b9877f0f12210c8d251bd8f4a03323bcc0cd0f421e943b987790f1220fc8d2d1a500f946ee44d883ea3731f9443b8842a36f14bc30451b5843209828d9c4550b22129a8d8c079000605928d7c0a3063a1e5c3fbc8ab0fed46b604f852501d5469e8d380cc8f77226c3dd51ab8f7646a644d87a4a34f1e9c89181648ffb1dfc3fe51a5800e12823dbc8a90f6d468e034803f01ee060c8d0c079230303348c08788a33f22343e4519d90761f3a8c8d1910fb9466e0f48164a33322a43ee47c591561f1241dc8a91075465e45587a28fc71f3c10647bd8f7a22343f1519582ca01e48c9c7b7232322a43c4518f8fa2463645587aea3171dfc3f251898fca03343bf87a88387026c0e151878432097a0e1c1250385461618e9183819a1fd48c0c8a90f4145fe06980d5085543d604d81c2884b1c8c87a4423884a039421148138e3a121c2ef857a8f0b1e144095153a2a62052114c22704521c5a8bec3f9227d45ee38c86a30e9145e6055850ca2ef1c8c3b35145a28a20528bac35922e7227c8b8c8ad100545ae38f916a8f0722843c1916f905610c28b6c313086145ae19f8366a2d303a4303516782620d628b2c7390e321dac1d7874ca2c71bfc1ac5161a23a00da3c3c787104d457e3978766a2b30fcc0a49158a2bb081c219515b904e202e458880aa2b31c641a083bf06cd455e0a581d6900b20142198783105545564579153916220028a8c33906b1453e04684cca29b1c741a0815106cd452e0b0837691332264380485b9146216a8a4c12d02561c5a40dc86d10f6206a433c8b110cd451e4339145916222728a1c783101e0dda8a0c8a3100944fe2f180ab03b144f61fc875ea2770c1c161464f8e36193a89cc72f08120dd2883c463220d44de38f83b707ea0d92899d133226b44d434786951a9544d66a786911a9144ce6a28d430d263502652cca1194a1a5465147518ed21d42898c321225f1f74896c8a90fe944ae1f883e8a253034c06b8604a24f0fdc3af51259082448e44687bca2430fbc1a08364a23f03740718036a23b08841118716a23701d43a48737095d446629b80eaa22f176c28451158ed61d42889c7370e9d21be454886ea223176c286510f8e321d42886c53f1076442e454884ea2130c0c3725107813e14b427546158c2e18543af4603813e117488345ff8c06039c2ff510789f6149427551058bc6440e1ff875ea203178c3af50ff844a0b0a43ec8ad10f943f638a870d03ea07dc1ce50fb8cfe43a287cc123025a075a87bc54b0aa603aa87ac7410eca2274879c8b1115d43c68788d690b2a3642878c5990b3e356a877c5670ad200da876c6fb06ad43ae19e8403079d43a6112830504ed) (ReplayFast.packedGroup 6 0x6dc01b534f86b225429a6c1550b014d2e318862f006d4d262b285c8a68f1c6c3af53458d9a246a9a1c5bd14714d068f18432a67f055c1b5533d829615f299dc6c509c6276299cc6c513b14cde04980970ba2176451c932713fd4cd64ec93338d8a29ca998c2bd0d754cbe3618a72a65b18b4328532b857a0f8a994c33b07a90f5e19e840d07ad4c9e2ad85bca3b70c1c1ef91daa64b01ac42191bb231646f40068260a647025c28e887aa64317542e7531f88aa4c76250931ba47a01f298cc0690b22226c892816a881f0bb4217840ea62f010498ac0f900f94c4e31986b8a62303cc27a8047014d4c3e2ee81dca61b0104250930ba47a01ea30fc6eb0cb61b6a30cc61f0eaa1862957c0a3255e0832984c42f03ca01e2983c173260b0ec40bc530383de0dc40b2522381f20bc410c9222a603068c0b847f7858e085c3fb52ff8f1201f297ec03f00f9208e31d8822a5ef4bdc45552fb8066048409184af25f319d433d8716a5ef1b1429f52f58bc21d7a232c46708ca1c5a979c3fd06c94bc62ed8504a5df464413052ed82b617840ec52eb842a4834974d19104bd4b9e385874aa5cb0cfc1b252e38a6612ba970c51510f54b7e03881fb01d510fe21f875ea5bb00ec27b92db80f64b668fb80a4a5af07f40b852d586060cd2969d15b08614b4621d8420a59f18b432752c3884e10a41f992c2a59b03bc01d807aa5970bd48de52c98bbe1d7a962c3cd05e61f0c8e992c500220ad2963c10505b60cd2962c3cd03d606aa961c34707d14b0620b80eaa57f0c040ff9248a57b07fc88c51b5842e0ac48da823aa5771b9495cc6330d7d4ade309853ea56b114424f52b3904a1f9a958c11d02f1496e0fd807124b54abe3cb87d0a55b14dc93552ab85d6197437686daa2330c3c88c52a98c5a1afa953c7b10f314a963198688a547485429f52a1a39a01ea94fc33b079d4a7627b80a4a537177c2be529986ae45c44148430a52f184c106401782ce448c00b529581aa034c21352938c26483c948c78f0faa083209bd197026d47a6307858b041a47a40b3528f85d619743769131a2620982942c0ff25094a362c8816aa43b21ec90e528b8062095a944c141047e00da943c57502714a1630987e390f61f8a941c1ff23f148060b3920103594a0635f862d0c76095a93fc613162d49f622d84aea35f03e416491aea4f708648cc91d304be0ad41b7927987961082911c2c90076488a93bc5b1035949d632c84aea4e7447412b527180fa46448c3526fa39a01f2326c64d055149b638f8719079149ae18786e4a4d3114425052678a4e12ba54bc6c3152d499618792638a6a03aa930c04301451fde17487f70561497e1878426a49b1edc8cd5235879610b42105225820e140c05b52238562489403d47e9812a0b1c10b87e8a43f161c24f5219905a10ca905c46108be1c5a902c1ed10f5480e03d9193233547e61878428a373202c40051b58fb61fb28d2c0f3008a0b448d243a18306466a1ccc3990e1e0e828d9d1b9094146be01d80a28103019c04047e985d21fa28d2c091235d1dfe048877e915b01ac45651a380d646928c4c09724451dce0368772a237078c8d142af812a0aba458c0fb0a7d22ae28a920291530bb490248a3812e48d244dc51b2365226604891f8912b1c6488d489380ea4932448c1e32431223e0f1920a911b144c90f488985e246d203ec06700f901fe033807e80f7019c03d41ab812606aa12fc06b04bd029e04880a68563025415841ad812606b20d7c093035d128e03684a2894301b425040a38122028a26bc09709ad127e036849e894f01b425344a580da1292131c06b04c5099e035826684cb01ac132416b80d205aa0b3c06902cd05a6034816882cb01a40b244d5812e1352052c09101490ad604a82b489b3025c26c42b3812a0aca443c8a31131203e451880e8eef226c3bb48839136220a430c89b10c11f6e44d87da8f63226c3d8487b915246223b8c8a90ee1211e4548888905f22a4423482d905e20b240ec82f10392026417880890db21ec436485d90f62172440c89311011c06458870090ff22c443f4825904a2242442c825110d21e6412887890cb20944324857904a215a41cc825107121de43b888e90eb21dc4424863911a21d2419c88d10c51f5644687d48eeb22ac3ba47d9915620ca3bdc8ab0fb11c0644a8700802f1dec00b47778eee005a3bac775002d1dc63b8801680f303dc0338078a30f01ac8c3519b823201a48cd525183c2494292ec73722f545361f7914ca277027489d47518e321d42889c7192225445638c911489d7027c27540b7813202da328c71b0ca10da638f836886d71c7c1b550fb80e643ea13bc07304ed0b0e04e82c2a1ff027487f47498e321d222bec71d0af905c6038817082ef01c40bb417980e205e20bac07102e905ce03881728caf1c6c32b46538e36194a32ac71b0ca9160e38e85828aff1c742bf457b8e3a15ea2c0c71d0b010d9e38f836686db1c7c1b643658e3e0d923a5c7190e951d3e38c874e8e9b1c643a651218e3e4482874c07321d1496e18791d68fd31fa41584079a3f601e2928c09324a102063098080904718e401b478d8f1a226c3fc831d0d8e0c920eac2cb0fe1074e0ea875d03a51fc617680fd085e0c723f7c09303d60f3408c82f704320ad43f888770f9606aa257c075095d)) (q (ReplayFast.packedGroup 6 0x421e86f9087210a196c84450dfa1ce437c32e90e0a1cf197c33290e6a88301d40398737254950fe03a90bea87b038406f807300e20e6439c839f11860d1c213543b8812457ca1cc431286f20b445d536b87fe4daaa1ac5d70376075aa19d17106b150c632f8fc0a2030ff4880542f8bae1d7aa16c07300e20cfc1cf542b91ca1b0c46e542980ea01cca13c62b0d1150963c78841093e001c03d54238d6a1adc341440f83ca103aa10c2eb11591dce3b98260a83f456c219541d8e221c54117541b842a506617c8260a82f12840658260a82b14fc937d26f10a5504e37086330d055046280940f88ba13aa8f2c2ef01e646f2157c5c321e906ae1e682c9055e06ac001801123c90abe3e5919f23fe1e6c15780050145503605b940b87e64402a04c5b5035d10460f982fb0821479617491e4a80f07a408c816aa80b01a40f887a888d711ac38b54038b8a441aa00c2f104cd4ffe41286da9a9335243648dd8a6db0fb49b653fd8d2a4782893c76d224d499e2659267099d18762ee861c87530ea49ba53fb89c6142a494c62b12514fe631682b90d754fde3aa84dd0a114fd61a2814506d516de2f485b6a7e70ffc05a82e0a7e311fc2488036a4af007492b53ef881210ca95cc09f013a4ae29f6c73711871dac3a542df9186026404e832d048e0b7a9f5c24706d94fa624684caa5df4bbc03e53d98132445a540c09f013a1c2c35f49298d3e193a461c8c327b22a0449453d987f24f643b580db01b210ac22353e78ed61d329f2c54d0c414f8e04f809927c5298e2f1850893af1b344eb48c394c6230a48cc6cf0ec9241604f809d2551230e46189049227093c3284905920a4f842cf89129187246446193e10b4a244a48cc9190132026c1fc814b03b524662ef88ff923223fa9f1c54d0a11246604f809d0d924aa448c53e187f24f229efc40d08494f7644f917123b9275e04f809d0d96275a9edc73522954f661fc83c1076e4bb604c802b0036026c97681d2a7af026404e82e0a7ab15942e753d387f2026404e82e28cd719ac38b53cf87f64f3a540c6c71501298e04f809d0d8e4aa43658a62a7a300ec98fc519263d275e95489d6a79f091c17153cda28622d248dc71f12354f2e2f485b8a793026404d85dd03b14f1e34684caa78b1d7422653c3a32605929e0c05b016d4efe115822d0e2d4ef604a82e90f514eee1ff89fea773181c0698554a45f146422a84a7245e13629dbc10d0aa94ed603582150ee14ece28e84550cca129a9d8c66509494ebe08c883ea75b025c28d887aa7570bdc0f991bc8473085411c53a9829a0db29d3c057274b041416b80b6a7471cac3b253a185fa0b549cfc21f058522be457889ca73b4e1c075809b07d14e6e27984ef1e694c2e985849ea733061c7915397a25a16e2432c8650f254e567f58fed0cba3f321bdc513263612921b9c3730df60dea9c9c03b09e602929c8c5b509a9479616491e48fe720943f9538f80ba056a8f2c0a323ca47ba9c6c67f04ed4e2e3b4875ea7131e5c052528780964a1a9c3c09d060e03aa9c2c5750b511ebe2ba87af00f54e0e08981191e494e0618084288f5f1ebc09c537f825643d241fc069107d4df60308036a6f70ba410b82c705614de6290865b09414dde0fa812502f14dd619f83fd06cd10860fb83df060e10829b9c3df22754dc608280b6a6df4504415536d88260d1c1f1536b8bc64da605a81dca6c7113495f8620a6bf177430d51158786445299cc14906cd4cbe123836494ef05441dc836694e717642bd4a5b8912193a42dc85b14ee4cbc52d86a914e618b4327848926714d462bd934f8e22193a9a1c56510254cee1838428a66f15942bd53338a6e1b92525c1070aa928e605a82e493ff041c05b49d98e921c2c32849bb8ba615942be495186820fa242dca7310b61b0c52d485b90b6254444f88691472292c99b933313b226ec9a189fea66b15942c0513f880a0f4a51cc951113e21a442d8a3926c529e61dc836c947329e40498097268616ec51c85d3091a16024ffc4930b01267e246858292a3254499a4979867210241bb495194f21224967868d23c1246e1fa875e91c7124c32a485b82624d7c52589791472238c4a8885b133e4d3c45ec8192282205242dc5dd117a023c0498091012a0fcc42d89ff0e3a1d7c53986c50d8e1b0c4ec891b26a2296a42dca790e46024c04b93270ab621ac8a088a110b60d6c3a0857704621a34322846f0cae296a471c157029227fc2d188e2943f0af4895497992f215944ddc9ff0b2a287a4bcd35f1496174409889790b924cec53949798ba229e439185e5143e44fc459876712f2267c20289bb0eda44f438e859513fd25e653c85e50e4644fc45989790ecd4d9e31686b892f310042e88a7907e606ec1f28709068e1d7c4bc876d081226ea89fc5fb0bfa17448b88817269e267c0dd913ea69f29e4049809507aa47641e9833b12f21004202895113760e949a2c3fd0eda111a89fc8bd011e0fcc9a783e507d20c1c075913f03b227640549344a69f0cdc1a0934ea6cb10041f2535fa6be4d8e2cf89fea6c3175427185c8a6bb175c9ae535f82961694471535d8376172a9adc48d0c9d4d662f0857a8b7717a42dd53438126025c2ab856526854d5e04684cea6ab1bfc1ea5353860e109a9a8c62d016a1d5c15e86bf05c63d3c2708255048a) (q (ReplayFast.packedGroup 6 0x555e43a884290ff21fc44e555586721ccc380516d880245b2aa9d54905a610c2aa8c73b073d54f639d953caa9f0ecc3a555378e4a54daaa6c6cf2a31552e11b954986720d5aa67c5d707e6533a235c46908d5551e2ca859f1b19551629880eaaa870fb41a3841307c9550639d94beaa7f0c4c16e553d84e61a22a9dc23106ad54e62b681c10b9554de3488740a2c7458c2bb5535898a015602a84cca433486445d54f388ba53caa7ec3f729f954ce04f90ef0af615f422e8143006d54c63748430aa5f039c2145147a28e16f2a96c5eb1b0954ae2ef8495269954a61d58398aa4f0c1ca92c1f7084d548e0d29328aa4300cc010815aaa3f00c487a551d8dfe16f2a8dc54f01d54e2e38c938aaa331cbc2048764a2a7454c94f5145880a47848a2929eaa2f206c9935173902a45cc8f054f5a9ea22d2a8ad1550ec9544e2448928aa231bcc21844418d3a11023b1c72b0da21d8aa87c41f07390b5615482d5054d543639b8682a06f428c81b86112149542e345889e8b6f156c2db55098bde363aa83c5e9115d4876080921caa0b52bc0d05503a652454c8ee5501880a32daa7fc405199953f619682e4a9f71a8c34254f98d421942a7bc48b0a19125e24b82550ca953d645091e0a7471b449d154f384961952a78c405232d53be2cf8593144d53b61258650a9d725243618952a9d31a9c34354e7811a066a575c59915d5539657f94e38d862c0aa70d1eb0ec9537e30686131ccd505607d941483570bb40d552af81e24aba980c1fd26014a261269288a3d3079c8f4529381f64a4a040c0fb010151ce07d94a6a84b03eca1251e5812247929d5c06b275548ce07b9232a77314a49dc437b81f60dea98cc1f12631187e290861ea5f714d497d511981324462053c045014d50260359472a7f707b4a0445d58baa4fea11cc03f04714ec629093b0a53b03d494e52dd81ea4b72455c0ff115522a607e88a8a9bb147426c48a38a32228a44dc06d1135536e3a885fea9a3175ca6854c38ba6530aa4cc1f929314ce61fe9338a8e3010ca3852278bc6489a9f1c5db27c529de1fa8a76a71b0c349c654d98812457aa5ec34129790abe0fc82ae875305241d450ff860a43faa6bc05904ad5356a65899ca9a719943b954d183761732a67c1bb299b172c38a83e8a997024c04a9328a99314dca63c30901d553163498740a98706eca5054c18d3a1d22a5fc347073544563579114a97b0fbc1f147a58f4a0004007930a9fdf3fbc13154bb8e760e7ca5cc7130d1152de0c1944ca96b464c03d54b386820fbc1f254b188a2128aa57c1772562068aa56c2c70fe11dce7f78772a95314dc0ff8604a8030864a004f9d8bb215f2398c7310e4e1cb46f44efd9f3a52a477e54ab963e2b9c2388af4a9533e740c28f0a913300ec44c42af825a0aba88cc06f02064462a53c6130a8552963de8168a947085417b825ea94315942e5549f8c6e00daa4ec42b08520fb41f4549b825a171c87a54998a5e171430254978c72138435c5495843a09daa49c2bd05b9442e37a910aa923165c2cd859d1ad527c6a4889f10b3227a2a48c59f0b2a2842a47c555098d5146312869128a21d02a46c8db0b262352a0cc6652831522e2f181dca913177c2c054878b621802a42c1e301fa20faa41c36f0841520607080d107820cd2a3fc03d28b951f61e38a26a8f707c4a3cc59102cd51de0f7944ca8eb062401e81e300f151ce04a82190ee951c607880a4a8df13d40525085808603c4842546d8e221602a35c65f05d603f499284a7001e0054a1054698d8a2722a33c371111d51963c4807a814f0b4405344418c56193a21fc441087d518e10a825ea8c31b4420493a2a8bf162c508545d81ee060c0f19290a8b708644565291a52201ea3eec2f10fb926ae4d5831b1401516653e831b138122be45791e0a8af288c4d6831b120d51560dd834707c9514e948920ca8a31c0444e544f8c561942880c71f2201513617b922a8d1745c41ad46878d161c2c343544b801e129a846d08d0592427aa24c7b702c950d63918762a75f138c35c531d842a5082986c40522ed4a9e1f98426a533115426a508983d24eba842c0a5254e04e283fc3b328793fbe00a800526393f0e1f994349deb11d43ec878a918701c40378ef4875f1ce41d788c2878b0f1429c807500de1abc2664f1f86724a62787c45126193c0e9098320878b51141e2944900e23c3c7f783c71e0601c47e1818f11b6164c468807501c6034403786af1e2b132c24385549e1f51241e183c50b1a3c0c0c394491e1e0ecc03a80df00e6421407088c706e210a48684f0f878e5122781c07500e201bc781858d1e3d0f16a2480e101be284478a907f078a26b478788d5076a10a484489689e1f01bc1038f0e878b01c40378f03078a23540c28f0ea0ff51241e1807114562844a2480e101be26b483f944b11aa0ed4214896908123f92a25c071040e3f0a83fd449078e061c46a4f1580e228ac07080df00e601bc78a8fcf030e23541e283b5135a10a44b4840920fd5126a22807100ea01cc85f8fdd20ee1634a238737143a197c35790c8a88f1abc3a7544581c6037c3034fa1830a3bf277acf9d1f423bd4038806f02fa3bf27d0c0711f3a01bc7854f9d9f42060c0c48f9c9f433e840bf8fbca887099c3de816aa1cf060c824508980e201bc78183711e35) (ReplayFast.packedGroup 6 0x1aeab4ec2fd05855a6e0fa8172ad330184327529d808e4a72b4bc34106cd5a560fa812502e15a4e0fb90f4ab930d04ae4569188ba00dab47c11302cd5a3623484eaad170e7c1cd968983f605ca350c62d0d4120164028356ac37034cb0d45b3902e225c2d983d0ad0f05240cf55a9ab52173ab42c1c503455a0e0d881d6ad031cbc4bc567f8b224222645ccdb0806322ab3ec405086559eeaa491b912f159e60da85caacaf1cecb3587169937595c64d5677873e59d60948716ace759ac1cd5671828200dab37c343068a00dab35c3492cd5489602d9224acdb07f40d046a18d421aeab35c34b006d429683b8f19214a3f744479048a527063c9494c9b993610346225669a16a184c8204d8b8bd6362ab33c4050ece47ac1e94a4182ae0db24cdca551482179c515498f931e266c2c98992959f28242c98a2a959b2b3456756658bc243bc01b81430af9598e05a8a62acc305241b6565f8e2a0e6aa70c40529c20f4a615c405081230aa61ad519186a1d92b2ec405079d2b2e2018aca95f72bec58485ef15f92c46588965b8bce2c1a3d2c06d0f495966647840d1871595e2048c35880a30d2b2ac1b50b9d594e40788b4aca304840918716ac9f178c285564d8bae1722b25c3b5073559268ee840522a5591e19d833918594f769ee91e08d4318b435f853104961a82a79c405274553362b685ca98471c946d14bd58e82478461146a187fe194416e86a122112f265e4840d17a950a61ff862d057a1aeca1494f30376175ca6683e7061e07fc96154f3ac8e53ca9e5c4092795591e15e83ff016a092c17154f58abe16f2a1ad4f52869561e8e987cea85318b415e86bb0d7e027c38d96452c8e53cc15e862d0d7e1aec2988ad92b0e1c3c04f849727e61384aca91090d3e50a2a79c2bd0c5a1afc35d853129e613aa960c4152581591e56c83ff0376175ca6683e7288a4af2b22c5dd224d561e04f83ff22560f8c0d981bb082a03ac01484eb2b0e10f49f94ad987fe02a419882e0959f2b646774acd959a165456685a3159d590e00c802900de01d424c84c6ac830064014806f00ea1264265563f8a661332672c59d15e92b36672859d159933e66be8b2b0b2e369256cccf90b2e2b62b12c02b2c492e7e5cf85950b462a425cfcb850b3a2a3a5c8cb91173e165c54d563d8e461c9c6d3563b8e461ca46445639a6ee075a60fc6910d2a307ab1bc1bb0b9d58d6386857aac6703540698428ac6313bca0a562f8bca5362b16d60706c958ae2048430ac5303dc03e562787e64e2ab12c01b02b6564aaf2c7692bc9588e5e18237184958862f28618ac3f50dc3b2517b8e6e1da48bd561d8ed24f92b0dc0d70c1158661f996178bba4e2a2a8c6cb124915262a8854901d558466c6859d2c2158562f0857cac272c4c2ce8d8cac235774589560f8b32169457f560d8b32355a5f4c6c917d1527e31a949eab7718dcadd560b8b2a36522dcc5ef0b714d962ce8b1a8b73227c44e886921e64d942dc56098b32167c5c25607847e093401b56058e7609cc31a960389561a22b00c4ad0d1157fe214830f06161a1aafec3390e5e221a9e5c5e9279644b48af51e7a3ce14faafdc69515e957e62d1859515f957de8dc835890c7033443185f6a72f1cb42af85ef272e1d9a6d9cc6b081236caafac0b1291557ce19c95f1826a0d62af7c1a503ad4a2e02e928aa7db0f0c9f655ed877a511aaf5c3c7288d57a62f485eb1b1149662f49258abcf53648aa954895f717a42f58afaabcb1abc3a455e3867257823a6c3b50e9957868ae936f06b1577e0c981d6abbb121cabe55db82ae0772a8dc5472a35498e03a9262abb300d42b753d58bc206ec9ea41c983921d7aaebc465095d57560eb81d92ba7015c0ad55d181ae181aae7d3b7021a03a419a55cd825205d2ae5c0e70aa957261dc93388ca7093c32955c7a31a20f2ae2c3b30e9d570e13d8688a6770fa499d83e4ab831c342e755bf86320c5406655bd914a220433355bb84da1a22adcc68904fa132aadbc33906ed56d61e081a2886b081c21a53cb8ab64f2aad9c2510cad56c6244958eab5f1cbc3b255ad84b256ae19c872906e9308e3928c22ab5314bc30340238136008cace55a7ab2a0f8aad2c1d726ee0672ad1c3c10341302e39187290e4a3212601c17307312fe65fc8c0b0bce300a5fcc5eb0bd22fe2550c06f00ea034407195a2953f2a7c550859d17f52a7e2d28599153d568e2aa84c8ab430fcc0eb559f8bc2160aacec3e507ce0274aca559b9536166c5cf5599813602741f35597ab2e435c3099054ab2f183c3069052ab2b0d341a78036ab27026c04c81daab2304e48c7820cab1f1ab4327557d8bc255f2ac6c73b04e618ac3508684a2cf155c37f9166ab171c343a45439a8721d92ac4c5ef2869561e38d940aab0b54642049438a2cf459c2c055838d4a1d2a9f6c6a527d956063529112aaff0b4caa453378ba64cdaabec14b0b0554b62f4952caaf710248ef55798e7618dc38b55778bde17a46c955758bbe02c424a850caae717bc6c655718e260f8aab7c63104821942ab6c26d0c6e08baab5c5d30aca0184ab4c05d0b014d968bb81a526c9559e38c83470e721c5a3c1c7830e81559621483e2aac70d1c1f5556188123c7a8bcc5e322f1557e43b8842aa8309ccaa0555d8b3e31c2aadc7030e0a1a0aaacc5911e79)))) (q (q (ReplayFast.packedGroup 6 0x3f2a4cdc07500e653a24c7c6332661261639693cd23bd230e203807100de26144c7819f1336230c2cd88e914220f12461c07100de067c46188d4933701c4037819f0b32169446a498f931e101c4c2807100de16642d2819b11a9263e203898f133617ac2cd8593078a23a44a3ca052afa121c4a3499b880e261451383c5133626ec4f485a1078e52324c7c98f135a0f1c54349ad949a28aa4c7ca2b080e166c4754985931e261451584070b36052c475498f930a2b3c2034985880e26b44c285eb078a5ba24c2c025003226b40ad8407131e27a44d9859f2bd626124d9c407078a53ba4d6c407135a266c1e289b3144e16940a588d4936726b44cd8a4d078a101c0a5859b11d126b64d989ad0aca4cdc2038599078a204c4a3c48d128e278a4d9c4070bd626b62b29337102629524c7c4070e1a26cc4e0873f078a1ce44d6899b12de263c99e89bb142204c42cd8a2b127a3f64af1498f93820f144cd870d288a175c2e581a526ba101c39c896f0c1e26cc39f89ad159e263c8ec8817105259f24e0c9c91381270e8aa881493831c3451384072dd2166c99e88e8935b101c4e083c5135a17ac4e150e18d5a3fa64b986c312f93f664d6840912d13c667ee90e71e313f4e1f983e49f9f148410a91b2936727244d94a5194021b0c4fb49f18d86285a4e4c4070b321c3407180d100ea01bc4f888131392523c2468a509f97233c24686c911b93c5619d83d094ab12344e48a518d92285a526c599080d292635694ea941b1b0c533499b880e266c2f585e91419284647585eb11a926ce88a89b3078228444744a3180ea01cc0388fe91f9619947f14a11944e166c20349b3944e101c07180df00ea01c43038985217e16347ee4985950e17ac513496f92d217ac4c249478d92299a49ac5df0af5243e49a86c91291236e0018166880f2844039806f080e293452489b3128e1a9c518896f02c2243c46d4a318e760e9ca1649b3949a29244d9896f27da29443538a31286529160be843293672934524840701c6037c03a807306721a9c34386cf14aa181c5228371136529165268a4900ea1a9c1b7840701c6037c303858b0b1a50fc8688f152bfd26ce2038a451e2a26cca8c96532271291603a807320e2164483b490f87760a9c1278247148a1b2c4874fcd8e261c2c1cf4a4d880e038c06f8a550c0e293432c80e301c201d436886e50b1616348704fc786761c0278ac40707820eac46d816112dd28c603a807300e20ec4a5d4585807e4ed497f4407a7da294403a80710b0a167446d89f11f9a1c9c7ec83b1077625bc4a38339080e04c44dd94510abe28c2203c8db00e201d47ec83bb128e0ec44b78339078226cc9f6806f1e0229441ac880110123f0440588a701ee0ddc3a0920f080e10bc34687891fa6132c8cc828d091a3f1c52282152a6e09822c2d3ed14a21c9c07180d100ea01bc7e7945f07620eec4b78947067227c42c2945102620d6440488a70e821a3478a84cca8a34fb4528807500e617842be899f0e1a1c44522945114925bbe35386889f9f01c407180df0b0e181c7ee4fcd80e601c47e4945f00e201d40398fcd27da294439380e301be0ec41dd896f128e0ce41bc880d22e20d64098858713e226ec3008fcea8bf4fb452894338b3a236a9f6c07500e601c41e293ed142250cc2c38fcca7db4fb4a19d45f07894fb61e293ed0b0e28429f6d3ed11b60f1c03a80711fb14fb6357807300de50cc4a383bd054e091c039806f05520384068807500e23f7c7ec865f14924fb419a5433a0fe25bcb7783c31366037c4b7833901c201c40378a5508521cbc20489791dfe3efc406818928655bbe03a807300e201bc1538fdf1fb208c452a865f0e5e2924b3d93ed13655bb619e840306e94cae1f8932aadd74cc415e9570add327c4502859314a11df610a877d294550960be9424ac9f02d4b27566187fa5982b0ec5db2c3958de2eb9636a67b178499e56058d4e581230ec76d0c3944660ff9118a9270fc4a4940a781e6029ab73c76926bd49860789260a99b175ca66569787de5a5a3a6c7390ed21d32950c1812541469e03491a6a4f70bc493d545381ee514aa60c737298146ce33291b3283150960f1968ea617060ca1291231122004c001930aa113024c844405380a64582b72c331065203aab71c5d90c415b861ff9616a65f0fec99756df8c9e55bc9f856dd87f61d7a9a0d3410e81244e3158912adb717a48af56d9813602640ec56d78132027c28556d582da0e7ab69c70d0e1e04bab68c4930c9d008e1f9809b013a036406d92c3004518be08180b6890b18bc242864e835703cc0d556cf85020e8ab66c7130e160e72b65c26b045d5b263e2878aad8f19f438b56c587f24c3ab61c5e50c352aae2028aaaad8307fc21356bf8e761a22b5ec5650ad243d2b5dd35303ee0762b5cc5e12b26052c9764db183ba076408f938e9b17017c0ad4d1daaee362c6d84c8b99163472611c037036e56723d3c13b0f4d1cc63988c22ad6f052c30d81d3055e15f2a8ac4052a2a4772acdc38d0e2d2eceacd8bb2ad6b463c09c56b3829626eab58c2c708615abe24285670b015ab604d809d07d15aae0a38062aa3f547c1615691813e5a42b54c60529325a9e0ff83e4968b10242028b44ad4b1734b51c5290c0d2f4e2018bd2a99b06e4a6656a18c0e1732b4fc2fd0606) (q (ReplayFast.packedGroup 6 0x32ec634840319f516feb03836889ff13fc2df9734afa712c4327559382ae564a982c1a3260a066abe8c2730551564e1fe85e12b255f3e12794f8942b0a3c26649eb93d616542cf8a1493d727ac2cc89f4af9b027c04e809b07ce0fac3ae87150b9d4f3e04c809d279d5f2e04c809b0bc25ce2be4c5df09265b5ab9fd73f29b15a8606e80d9013e026cb5057c78eaa1d5cb6c57c587da5ab216fc95105bd5f0e38787130d055f0682081831fad571639c95c4af7f0ffc976508d813a026c1a3912a9ef7197c8468f7aa9731c3ca5c57bd9e52191c79a57bb8c0e17442e757b98e721a34ae257b7813e027435f57b5813a026c91dc3ed07cd254604e809b07de254244dc89b24764feabd9c09d013e037406d92bb0d795ec61239660a8db177c249946d11c55ebe1f882d706020fa40fb80eaaf5b052c9b557ab806e0704ace57a98902137c28546318c62091447157a787f6091c16e561f880a587cb3e57a58a6249aabd1c6911649305e60f8c170d263062496c71d0e3e2594463813512595e768e786848437085410d835684c70854131576d8e5245d4aa4576b9076217aa72d79d2ed65db409a871b29c948f691e9432af432c84bcac6c316555db638d87190e3e5e54bb68c1aaf2b1c7c38d85a32f2a2a8abcfc2bd05c15e7638d871d2f37355c3618d5aaf331b0c6bb5797857a4db2bcac71f2f271b0c55357918a66181abc7c2152f1b0bac1305789a47a01faa6fd4df1a761b146e354df8d921b0c69e4e65a9be5e24732578b8c161552bc4c60f0c263b92bc3c50109315dae04681312ed55e1625884b71da55e0e07d92069a571b0c3628d2aa6831ca49a057818c8a579abbfc71b0e321c74bbc577d8d262c7a554caa9046e2c82bbdc59f0b462c5abbccd731afa1a3c6bc57778b462c92bbac6c31bb55dce382830d060a1aeabb8c71b0e3a5dc434986951add5dc638d871d2edf35c43488d76aedb1b0c612576bae92068c0cd83b126ed5da62d18afeaecf2c9c09a8c20aecb04140ee5763820e040c26652ff8eb21d4c2a986209623012c97f4afb95f62c4458d57618c661aeabafd0791fbe0dc485c575d85ba45b4a5e553f880643ac21882ad2a7d5d6eb288036aeb32c4c3618b16aeaf177c249857aaa9f1ce4aa754d189c65342baac2a3054a02341e456a783f25a9aba9c611041d5d4603380f905d203328d2c42f05da4692ba7c035005a009c00f83f32b4d484e909920cab23044c0f19590adef1784b7b462f809e18baba6c40d067a0f3aba5c05713fd4b961d392e4ae931d6c3ac81d6ae8f42c432f906cae8b368459385971af1597e17b82649a2f1c34b2f4c978cbe5c3a620cd17192e103462054d38a42534aa12c58d28493bd6020845309ea3bd4ba1c0ef00f91e1e87584030f0d5d062ef8582ae7f50dc9f7550199ee54046d352a5a54a1b923fdc20f0faa1fea7d0c18f1f413bee0c781851df55cf608c8166ae7704640d6573987f207629dfd3bf05855cde29785c5281d5cd6297940eae67078c0c18078ae63176430d5213a4260c72b97c2f710f55cb622a851909415cae19e83d0ae532cfc40a8b60ae4f07f40bb57258ffa22a2b91c09501263d3a3f4cf2f1e521fa479647ef9e663c8c7928f2b0fde3cb291bc1e3246d5c860f1971f246f48dc0b2571f82fa3cc2b8ec8390f3d5c6e39c83b3288d5c663b48620a52f03fc94b57178c561a74328569b824a5a6ab8ac05102b55c4e2968463095d5c4632e941b0fce221434b570fa64a1284b86c00f2e17005445657098d8e1b6aaafd55f0db51b7e29186deae0f138c99055f783263c0e08e8174970707ec0bb4b6581f23c0c03e43c396ea0f0c5c0859516e61a345bf86950d262dec5be862b26b525e628885409227018412b43c396ea5c1c4898b3512f22dcc1e383b3151a2d2409a873507862e0a4bcd70712262cd4346970916f21da43a4870d0e421ce45c18f9d169204c41e1c339078e0f0c5468b6502c257dc4bc5709ae0e244c59a8b832e162d2419c83c707862a345b281612e115c2e1d99706ae1310244c257078d1a443c3b48b7916fe1d543468b750b262dcc889874f16fa1c34347857b091a2deab82c6f32875244e346891317020ef49738b7b16fe1a3c8898b7ca5cf0ef4127970506ca1d5c9738650ae0b1c4c3285703acde00dc09e8366ae030fbc1b5491392262df43498b7e92271a344898b7b0d2a2dfab7fc15726e95bf629784eaadf7055c4dd4b91973e2e42438c5f7035a1f1443856f98da21a4c9ef450d8bbe1432b7bd0ef0af522de44088b6874b0fd41d254f98c5a53e2b7ac3f5049e0e92b79c4e90b915bc633f84caad9343a4151567b875a110a1d2c3a525c957fe0309690949713f452555e38ed21d22a77c72f2cf552ee2da8ffaa943199432e90c0a79b1cbc9e6915ea4870404921521b80ce486aa47c03d022a03dc0d696c900f552360f8858b2d1d517e28f92b4a8a3144c2c692b4a48f042c03781ff248d511623186bb0c6612baa1fc09d060a03aaa19c51908aa127aa16c11503c206b296dc4f525b508b6161822d0d714fb630781e724651ebe01e87aea76b07a40b3528d83e24a3297fc45125eb15d423951b38d5a4cb2873c6ad0c5a53b27e5c62d0d752b3e2e994a094ab1ab45334a4d87f2272638e92f49383121c9e049b3917e1b1c47249ad890e) (ReplayFast.packedGroup 6 0xfc797807d0f1220ec24f984f1e4616441c792bd1e79613e0fd8178b09b02f498f803f306d3fbe32f8feeb0971444c24c45309ad611e1428f2eaaaf3cd4228955685170a0c1458f2f0c3e3cfac22c2871e61610e797980785363cc2932d7b30cbe197479b92651e81099e0f7806906e2510c8de91c90fc20044133544380160034a21512f8dde0404173830b060e3cac79698071e521f748979816a843025410c9420a80f0b9c17f83011e563ccc10c837104ce1ef4a03521d8dde4872c20d235042160fe0f181e528e73c8c1c98f3286f719fc79b86711e7e03b406b80d301aa033c1bd8eed021660cc79d8f271e5e1bd417482c706421ffc42b94a686f703b401f807d0f12474c1bd937b1e5d0dee0868f3b06f6144c28b8f370cfe3d021bdcf27021a3cec07680d701a61edc41d803f0cb2025470594731e6e0dec446981f00261e3c3ea983f018e0bcc17a8f331e8219dc33e98411e46060c2c881651e7a0dbc9418607085a182c1085841872605e4b3ac1272ce960fe033911b10f63c8c0f081e51e4a3ccc1c99376a8e73c9c0868f3b007e607c32c87890f26466442b983f1e5619fc3398f411e7e1baca39583f842e0bc41305191a32201f21c7c10d1e76610407681091dda043479d8f27307e3cac04a80d701aa382cc228f37308609dc88d82f31e660e3c1ca95d6b08b3c9c0848eed0306078c04a8067021a3cec076930b0b22483479e8789239a21ecb3982f51e664ab47a05843806a035c25758418a22144c79c97131e6d60fe04a818303c60bc4975911b289a0dbc28a85171e623ccc79e8f41307b10ec941523582f6060c0b88f22a3df0ba41639213246a47bac1dc1e71e4d485e28a9216af7707fc35a97bb0c1160e61ef82af03fe0c1c21585331c160e3c1ca87170cf2575a968d2d11e6160de798827b1e5160d6c028f28b06701bc08480eaafe30794176887aace7025417991bca60b0224bf8523185d60bc479792311e5902260448f3b260a3ccc25c8f370a4247441878f408113065403885130a22145c79b8f391e82027c231971301121cec33f80852ce55fc60d183891e563bb40bd836f017e143c70581a3071a0e041c28f33260a3cec2898f37241e575c3c4865930694c160b6816f2fe2042c98257f182de01c40bd836f017e143c70597f11dda068c1c4838d07023cacc198f372bae19642588f35240e1e24c1ad1992cbd60ce05f80cb0a1e14642908f391e82027c07583091e5a086412f9191241d022604f85150a2e3cf47a08089257960c679883891e554df6905937cb05f01cc705920d00f63ca401c821d008200dc9058f34b05b3cc41c48f22b0570e4c795582983fa05cac13c2eb0a2601b408085370a623cf479c80971e4e079c8de91bb0b0e50cac12c03f303d608e28b8f40aab34af4aac51d18a3e474479e58218022097ac0fc0fb00f96076797981b85323cc2c0cc1010dea150ac0bc2c706415ef61c48f30aaaf196cbde93792aae1a5a3f9c2f505621fcc36d5815abae3cda1c1c3831e61516e04a945ab0273cb42108f24b02309948d1919900025192c03d807301f0404c06c2f929a5491e1638888a3a314642898f391e76027c92348858dda1974bd982eb2556145c2918f3b1e7a07fc442800504323cb418392471e4e3bb4c06807d04ca1e441b787fd23a210a2442c6ed0cba0bac94782610fce2214bfe580da332602e3c4818f241d4ffe376865d05d6602c00693ff04c1602e175806b0f5221dc36d58098cba4bbcbed58079dda60161498f30a7ff4ffc3f358039e4e043c0f292bd1e654bbe000800d25dd600604b85110f415ffe9078eeca4573c8c9cc922aae130fcca4552b3a5660982441c42f1e65187e37782ef0202187c190865b0a26220c445970891071bbc17781010c3e0c8432d88832ffb1b2c34b461f85de187c3fa57f99e5e0bbc08094d31e565fe4bfdc27b1e615fe679797f91e7e0bbc0808f29007e01f43c4861f908e187abfcc2ef0202534c79597f785123cc2bfacf2703c24ddc79257f3853e3cc2bf8c1951e6153febd986eb0dda3cec7978301112540ce33284510a42129a785c8bd1e291fee3f8842f03ca1fea1ecc3d907fe44ea336c2db244919ae336866a99ab0ffc05481dc993718448194c859a06167c6744c41a9fe343a618cce9080a32b25b8cadb16a72d4c3658b5496c7310466a840319092d5663f8d110806333a5a9c6cb168f2d1c61f840d19292d1e2048405185d2d166208409080a30c256dcadb168e2d542068b7095b72d145a9840316c52b2e5558acb15b52aeea4a82aa95572aac55d4c939e16061c7de4c8b9936322a61ecc3d081a324a7cdc187031a063c7cd51cb81ee472a556c3f115595fbe6fc842f1bf95fb63648b80acf3175cb3c57eb8bc614127dad7eb1f6a13d479d57eb89ee13bc79c57e9879a0ad2937c0fb24de25e2bf3c0fd0fed5f96228937882d3078c2c68168a94f144ca5357e38a2e5f62bf0ceeb1db6199474857df80c21262929c05b0e361c7492957dd89de25e4bc3c8511092135a929c45d2f0d25e62778978803f1c6c38e801f24a55f6e17c87a0afb303ec2a1921500f55f5ebeb865d0cbe3b72bebce930cb63a2a895c013093d2ab689581f707c52aae5558aacafab08c4a494c2d880a102461656a18c0a5a840754cfb98be32c42018cf09977))) (q (ReplayFast.packedGroup 6 0x3cd40c792070f1e1e4c3ea8857296a027cc0192bd11060842a5ad4790a723ce47da85110a7d529629a816906065eccc1952f78cbe0a7c79f52a38606475a927c18f00f548de17a82b089470dc4a52965e86f7462ca00425d830a3c9a0b4c4a31e7651e40b485151e7a0974c3c8eec84bb0dec79584a31e7605a428a8f3d03fe3ccc0fe8f2306e23c9c0fc938328f2184c0c294b5246d05a62518f3b28f2077c79381691e6607ec0fb81ff1e464e0c79e8611030a162c0b387c110ae4bda0b4c4a31e7651e412e81691dda4a8c793837b1e5601ac0ef82f7019a1f549278f2303fa3cf430894b530da0842a5ac42f3039493e1bd8f2b09463ceca3c92a303be0bdc92752a389463ceca3c837b1e56024c0618f2503ea07dc0fc8f231e663cf42c5826682d33c9c2518f3b28f20dec7958169012600040058f2503ea07dc7918f33030652d498141699e4e128c79d947904ba0dec79581df02d23cfcc3c87a11e7a0bdc7999883241e1e4c42b86f18de222aa0b4cf2709463ceca3c81691e6e0dec795970f1e8212cc79a978705ee0bc47998f2d03fe620c35a8f3d240e3ed430892a2af0f128c79d947904ba0dec79581df0f415c3e2518f3b28f209741bd8f2b03be5f6aa3cc0ff1e4d097632c81691e6e128c79d825d1dda3c9c25a8f350c2605a479b971309463cec79c8fb508a64ed6bc3853e84bb4ed41bd8f2b05ee09747999883310a617a9dad86b276a0004c3a53b1812a025cc2d8f2c82d3128c79d851302d23c8c0fa8f250126077c1bd8f2b00d63c9c07f81fb1e660bdc8de91bb03fa3cf407380e50b0e12949d886590dca3d029c6c29f2e3d05a679384a31e76144c07f861302d21f0442b853f0d8a529a0b4c18506f63cac0b4947930a9128e2518f2f271a606c77644a3b0863cfc9c68eed1e4e0dec79581df05d603f425c84bf1e6e3cd432f84512e1e61bc28f87e71e7a21140fe84a3310f1634791587786e2528ac21d38d2fd35fcc776538dafd23cfc9c68f3303f607dc0ff98831e4e3c8c9c18f3d01ee12f425b8f351e6e0104a5a947aa71b5fa479f984330d6621c7918f2701ee07f479e81df085e4e343078210a71b621c7918f2701ee07d4792809303fa3cf41bd8f2b05ee01ac0ef87d10f9e46a443d9877271a3d02c44c7f10d8e22a2c43d86b06f63cac1b882f72fd23cfc79380f728ce4bac79482911e5d5fa6bf4988181ee3c9abf4d7e906f63cac0ef98811e6e197cb8782f71e66620ca3c9885a326483ac40d86b3101620e0fd9398b103620479c80972fd24ed61bd8f2b30f23cf49078789239a1edc9d58f3303f607dc7918f250b164e0c9da588186f63cacbf481df09623cd402098091e8261d4178987f8d6a3cb2c3ad86b06f63cac03581df2342024c79281f503ee61d2c04c2f9301161f631986b50d095fa6c3b8f41017e61e479e851f1e6e5fa43c4987bb0d6483ac3cc37b1e56077c0fe81ff1e4652dc7995877817e032c1bd8f2b03be148c79e81fd03fe61d69158f32b0df032c1bd8f2b0cbe147c1328f3d03fa07fc791985586e23ccabf4d1990f6e032c1bd8f2b2fd219643ee826104ca3cb4008986f1e460dc479981ff1e4e615479e586f83fa3cf428d985b8d6a3ce2bf4d1d3017e0dec79581df2fd23ccc9c68f3d03fa3c8ca5bd4b71e4d5fa60ff8f3d0a365c4c79c538d817e032c1bd8f2b03be146c79c922b03ea3c9435a8f2d04325fa21bdd86730d6618c1bd908981fa3c9a1bdd87703be3cc4143828904f63bb479f8f2900ce61d4c3787911e7a1ff41bd8f3305da4eb479c8f27085e52b4c2c8f2d0d6a3d021bdd8770f6e616c0ef81fb03ee51e479193831e6e42240b38f4106f64e32a3cc1df03f607dc0ff8f23270651e479e58778f1261d4c33585985de6162c3ad86330e703e4907585baff63ca4c3198451dda00fc1b780f900f61e243db985f1e620a241c4985b1e7d617e0fd81f71e4e617c791587187063ccac37c1fd03fe616e791985b1e4d61b6c358eed03be3c9c0c28f231e6207d4143829905263c947958f2f1e52024c03582f7085e03f41699184b0d7063c793586985123caac30c59109494226c308f272112060cc33d8451dd96186c228eed30c261960c18f26b0c361847935863b0ba3cbac30d85b30af5fdc79f5089b08a07fc79e852303ee3c9477680f730ae4222c2dd85d30b5617e1d08f24b0b7617c7a08eed01ee3ccc0ef80e701ca3cbc217921306de46c422587fd081e1fc41e582c521fe1b94796867f079a3cdc3f48f2530b607e479e52139dda3ccc21782ed01ee5fec794803f24260b1c79690fb21d23cdc32c86b5263e3ce2c2fceed01ee3cccc2e8f2f0dda22a43fc97fb239a4834794585d85023cc2c2dc0f703be164428f87a505da09e479758598dda0c92c2bceed017a0bec1778f331e5e07ec0fb81ff1e4e3c8c9c18f3d030609e4794803f00f61e243db98558b162242844c58b2111499603a97b301d64e1c173830b06023cb47958f2f0432499413087e7104a4aaac29c2f90a1e14cc293852d0dba3cf479d8f3901f660042f68542aab3196cbc484a486f70894796821d1e5200b401398530cfe0decaac8f36b0a700d4c26858d1e6d614633f984d8a6a12ba1c7c2f51e820ba4797837b071d525606580bd05ce01ccbd98455309a19648748277292a3cb40188f2905d2) (q (ReplayFast.packedGroup 6 0x103c705825d08963cac8a48f2503d204a4049924b0f5221dc3398f3f0cfe3d0432c816929fe1b6a925c25d08963cac1388025005605a4076947901d6149c79d5149825604b433c444bb0aa3c8ca00844a8f431e24907444b80566154791841106e23ccc094825d0cb2103c2258eed0cea0dbc0b48f3122923cbc21d88931e7651e4a2d8f2d08423c9404987a0a293112c776840f04ba1964094908925de1e8233ac301060e3cbc796908928b5112e20898551e4652d4a1f816904ba103cc2a8f231e4e078c225924b1e7651e432c8e0b1e620a64149829f1e5e3ca479f931d27fe024c7a08f250cf619d48a4444b8cb20c0413883071e5e3cac79690892841103e2078eed08226154791844b296b3ccc1b8943fb08a3caa225c40f1dda143c12e8025005605a404580eb270e0c3cbb0440fb0aa4e6420780bf241d103e03b850f08220dbcc2a8f230f1246642078f3b0a2e14547a08f3d08963cac1b894b51e663cc4c1e810e881f143c08880c930aa3c8c3c487b702ce10440b484b71e7e162c79e94451e5e103c2a98606881f1e443fe8789233202fc287825d08220094015816901d652d4795867f061650fc7a08f331e5a6164201840ea96b097432c841130aa3c8c012816906e21f7479993871e595116c2a8f23004a00ac0b4944484bb00cc12e84aea88b4afc0868f33239e0dc47954821b10a059a358c12921d23cb404a921a84bb615479181290222143c299852d0a4e3cf479c8f3b03e2025ca3c86b1107e097479146b1b0aa3c8c299858b1e791046c2a8f2302520444208850f0a6614b42938f3d1e723cec0f8809728f2162c8e44411b0aa2084891878f0d623bb4a228f2b08223cbc9cc94a5a112483a225c517089510460b4841105fe5e1c22554458d623bb441091230f1e1efc8c581292d8e511479780bf08211ac641087c110ae00ac25c84b51e4e3cec79a8613296a1ac47978411294a608aa22c129288a01f2b63d315288b001412f4821b0aa3c8c410940183c63c9a9dec4b724ca3cfa410d8551e46044412e8164903f4bbc8d14411b0aa3c8c0348129022200cc208830305fe0c0417e8f411e563ccc79681ef012a51148de94791e7612dc79f865d2802462c25c87bf1dda4e6498147bd8f7a5002208d8551e4604a40888025005605a4075983301da3bb4793818303c605948d3912300021e3c03d440f881e3cbc20887efb0ba3caa225d6c71e811046c2a8f2303de0254034812906e261e428785330a6a033479e8f4110421042207d8551e4607bc03480330fde3cac1b8844b288a207c2078f268897143c2998535277a3cf42258f408fdf1fbc792812d0256615479181ef00d200c4705867930da03a428785330a6a09dc9de8f3d1e820dbc225c44b082161b670587ef1e4a04ac096867930d961e6c2a8f23025200cc10c8371288a1fb415a54458fc249d4a0047efb0aa100415681a50fde0254156944530aa3c8c0f78069025246f48e68f31050e09ec77692fd1e515116019850f288a19fc25754458a1e3d0428e94451e7161d69cc920eb0e31f1c3f0821930df0dc412f586d806612bac35d0890cca4c74c1a5809a43660240208f3f09663cd2c32cf390cb25c4ac2fc3851e61615609281d2b0a31154250582b8dca19643ee987eae430094015816901da51e4075852b1e755c2eb8584a6a7f714841458eed2ff20a143bc865b1e7d19e633c86810e2d0cc613f8f28825300c470582e706624fec7a0982b04ee5c847918127025216d2b90c02b05ce00940b493fb1e8200c4198982b04ee1b8407597211e6e031c088985101163bb4c3298538b1a059ac28c2e700620cc4c1582770cb25c8479b80cb0f8221142c684a4b0873cec0858f271dda060c907582b8662617479782ed30e15c8619896c727f63d02b63c03330a14fee9fd8330a4970094015810b24954fee1779862a24b4fec79c467782d64494a1945b58cee5b1a198cf2b05e23cb417b8f3306620f7cb9082f91e8205a42da8f3d2f775eec2b686088b6b3cac1788f2d05f23d0435a8f3905ee3ccc19883df1e4a0f2c1758f2f02d200ac173972130663bb479380cb022216d49fd87c70f9a473442684d93037001cb1443319e560bac797816900560b9cb9082f71e66009407582f11e5a00c489d833126a55c860128f2b24623cec1788f2d05d63cbc17b8f3305f23d0405e82e7022205a470585371e7a606c215842706de0d2c793842d08761acc3089677072e5c84791581b85f23d042988f390a6a3cdc22a85371e7a0bc479682f71e66032c08883cb07be3c942da93fb0f9a213426c523185f23d040b4852b2461600e0f39216afc7197417c82610fce215c4129852afb701a4035982b1e455e1e28b85210a3a3cec79b8f39013e224ab87c18303c6000c03c565f83de01a4a3c8789001621ec17b82ed30c63caaacdc03f240f09e479446b1908a3cd4309947902d2382c9038f3700da144ca53845128a24ad437784a11e46161c7a086591e7a1ac435a92ad1e5a3ccc04a81e5085e5fc43e7821102f605ccb938f31069604a4acd52078c26220c79e8515115660643778f3f1e8219bcb8948839e6a184c90384bb11063bb47a08041031e1bbcbf1520788c614b403a86130a7205a479f84cf3032145c7a0984d0dc6022c07548838c2651e429c8075062612ec2598eed021e) (ReplayFast.packedGroup 6 0x7c412e8f3700d204a43d5884530c1003e2088f2b08960c2cc2a8f2303e2097479b8591064a3c94096812b025204440188e0b251a1f0442283a12392025404b800f1e5a3ce4253865904ee1adc1ca87168743097479b90892e420e8479786b11e81112e2088f2b04ba3cdc012802b02d2112c34180ed28f2422479d8f2f25460bfc7a083a10d63196c1428f3e8d073ccc12e8f3702226154791844b03e2164409491c927623d043b08a2c8897104479598551e4607c412e8f370b2204a41b7985d1e5e3cc4844828704f63bb4794803f00fa1e4c358921b108a1964a25441188223cbc12e8f3708963d0433287bd30aa3c8c0b487790d060e841b7837125a23cca3dec25d1e6e6154791811105fa0c047968f3306e21ef49464779864a06dc792468384ba3cdc2258f410cca615479181f10b2204a4207444ba7623c9c2088f2f06065c84c2a8f2303e2097479b85910252044441f81832e3e0a647764411b0aa3c8c0f8825d1e6e16440948111211210447768f2728d63cfc2258f4127624e3441f444ba112615479181f104ba3cdc2c88129086f19942074411a112615479181f104ba3cdc2c88129081e19947a093b130aa3c8c09481f104ba3cdc2c88111273220fa207d3252e1a129a192c25d1e6e615479180690252024c0f483251e561de47978437211219642078f3d0b22147c3d588452e15103e2258f3300561de47978411004a05a42078f41064a3cacc2a81a504ba3cdc7918033003a1a0c28c91d11e723bb4793888f06de226a341c44b1e6600ac3bc8f2f082200940b490890d0603acc2a8f2303d2024c034812902221e8c3e2912506de10ac1e581af0b62586a892c093064a3cacc2a8f2303d21de47979089086e196409491a288971de479783251e566154791837108951de62078f41064a3cacc2a8f2303d2024c12e8f3702520444012802b02d20c0cb90868301d660cc0868eed1e4e3cec0c185131e6259fc8d38f3d06de0dc4c1e8f328d07103c7a098551e4607a4049825d1e6e01a4094850f0a6214dc3d58f391e7a21143414437881e3d04c2a8f2303d2024c12e8f3700d204a4797908922921eac42284370a6214dc79c8f3d0d0711542c8849e886f3cbcc2a8f23064a3cac34183711e660dbc20881a500660074012802b02d21de4c2a8f2302d206942078f411e5e1044341836f064a3cac1b88f331e6210dc79e908903d204a4049806922921e8c3e2811102d210ac35a83cb224910de015802500660074941842b086e5654bdd83e8a293615479183251e561a0c1b88f3306de3cbc208840f1e82069412e8f3700660074012802b02d2146479c889b8d6a1de6215959529391a0e7978411064a3cac12e8f3730aa3c8c2258f330d064744776888f1e4d1a0e797844b1e6642242078f4130aa3c8c0f4809304ba3cdc09481112392164433ad2ad1e79112e2089089064a3cac225825d1e6e61547918025005605a4287851301d63cec0858eed28ce3c9a208d089081e3d041928f2b30aa3c8c0f4825d1e6e04a4088816901d20c3c1848f331e5a0dc41e69871089606bc28f85b10c123cf2207c3251e56615479181e904ba3cdc09486650a42103c3418f2f211210441b886751e651a0e207825d1e6e0c94795866530aa3c8c17e8f2d0b1a501a207c25d1e6e0c94795866530aa3c8c0888025005605a4207868301da51e484483a101d63cec79783710a5214947998f311e7a3ce421d927911351a0e12e8f370a420c94795866530aa3c8c0f4809300d204a43d487ab2316211420886831e5e61aca0c8eed002a0014253816123411a0ec2a8f23064a3cac798825d1e6e14840f48129012601a43d4918b0cca0a34a0d8f288823097479b852130aa3c8c0f4812901260c9479586652345103e12e8f370a420c94795866530aa3c8c0f4809302520dbc8d183a184ba3cdcc2a8f2302220094015816901da51e40758f3b0a52149479e93191e710c9612e8f3730aa3c8c0888025005600c40b48325074203b4a3c90891e763cbc17f91cf2546492413b85251e823cf41b782851e723cfc32d93188743069419283a130aa3c8c0f4809304ba3cdc094840f1e823cc414482871e7e3bb432d8778881f024cc2a8f2303d204a40d283250742097479b811100620c3413b836f08210e8612e8f3730aa0094015803102d2143c290851f1e823cf4186827701d60d2c097856d2c350c960d2985504ba0c94bfb840e864b0c9479d81a507420c2c34198551e4607a412e8f370222009401581690a5603ac793984302161e2477687b70306614a192c27330ba3cbc0d283a106161a0c32c98551e4607a4049825d1e6e01a4094851327f61ea43d58f410ffa21143388f3f0dea61841928f3d085a4a0a341c25d30aa4224b908f2f050a103a1d0c3a130ad112e12e8f3730aa3c8c04981e9022204a4208c58d23910e860d2825d1e6e61547918025005605a4346840f061a5c84208850f0a2603ac79d9843021a042c79387891e5e3bb43db83a103060dbc9094411b0aa09740d2868d081e0c34b90865930aa3c8c0f4809304ba3cdc0948f31050e1de4776440fada65f0c3418711025d0976c2a8f2300d204a4705841104ba1964207844b1e5619fc3398f411e7e4524792809303d2492c3d487fd10ee4ffc799985d1e5e1bb4c2c84090db94ffec2a8f2300d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4224bf98f3f1e4e078c42a8f370a26325a42ac88511363c9c0f182eb00d65fcc79f86f521125ecc03792171e7a022c25a88a30a2e14447a08f39257a220c799972510a9228e175806b2215226e17597f31e7e025c062800d1e72118c296981910a61f8493a8260910b184c793484d8a2649a21d0cf371e56609c7a0980f0c3e0e823f3cf410a623ce429b8f3d012e01b4a3c850f043a08947948f2d05d260ec3d491ff26f51f7e79786f521121f7c10e82251e521fdc79647df8a5a3ce42998f3d0a6a3d04844800f04ee1efc3de98668f7f07c40f994728f7b019c04b82ef0a1e487490d939b0072116c88f4655b0ba14cc79784af08b63cd402084631e7251e403e926f0dea195479f47a58f4a60fc1b78f2f2112003c1c18f33085e1ef4798838907160dfc791982f2e1e4f0a3decf331e5a026c7929563079a232cb3d898a8f4b060cc164015a33220eca0c801526f11de61759089001e05a48e687e1241e5b1c358c17b27320dbc0b846839e4607bc91546558f1220bc28884b31e6a4e6cc2444a78c5a1952207c6b5012e3ce20eacf311e7e61a479f84111e5e3cc4793908902d201ac175829f052a3bb47948215031e4bac906836f0f121e448e991990ffa09840ea98890cb23ccc95691ef1e7a3cb4207985a83ab0c3c1848f3303aa3cb2108c1e50421112ec3d8eec8823601c79f43d9b1023bb21bdd1d307b20dec79643d98a3a611c112809706264224208827f21d20e4cbed8f2310f607a4792937307b20b92208c83b0cb219ccc288f3686f7611c9bd8330864b12dcbd984b11e6a3bb4033807502d23cac91883251e720dec7a081291e5e0aa498b878908223ccc7939089001e05a40f29307245510460b497b300ea04a47979089061e546c87b8f27081e4ee479e440f83ce4eb21bdc3251e72025c03a8f2b24623bb42588f35096e5ecc29381690a3a0dec075889301da0aa4c048f2703ca078c0f08f331e463c941c2937686f73cfc795865d0a3a114c04b8eed008205a406a92651e660dec79682fd1e5e422498b98090f1207bc8cc8f2304ca0e561b797f486f705a410c87dd0fbe46648d488490f120ad4a6e807f07960f342d8939903863c92192c0751e5648c477684b11e6a010425b8f3f001e05a41928f410cba0dec1ca8f2f05fa3cb43ee91990f1201fc0bd817327310e5679f8f2b0cba3bb484493170dda1e443fe88752ffa0c821bdc4b11e6a010425b8f3f2f66149c03a816901d6224c0768f2f00fa3c9c37687890f22211c3fe888511523cca192c46300ea5ecc2588f351dda149c0b481291e5e4c5c3c4919930563bb42588f3502d25ecc03a81291e5e4c5c3c4919906123cb43ee865930990a2e77680bf09623cd4020807d0f1e1f543c491990192032cbd98075001e05a42918f4102523cbc14597fb1e560c9418783091e663cb4915918706de05c4793817b0c1e08462178210864b05a4bd980750a463d040948f2f0a363ce405f84b11e6a010403e878f0faa1e240648f27031e183c35a82111e5a10b4217927b1e650a2e03a8129096e149c152830d025904a608692a281773c9c7768183017e032406580bb00e604a47958f2f1e620a2c799983d06de4652145c0bf019201cc133d44d1e5502eebd9816901760c0c9244129830602fc064800f02d201cc795888f28ce0dbc799920f25061e3c21687d53082182c09440bb81763cba12ec7d302d74734b14412d8cfe1b9205dcf271dda02ec0968169025104b60b490f68253143c30340bb861a0c3c79594671e65003e019825d1e6e0c94792800f0a1e147c28c85131e7a3ce479d85c509d61534a4c400f864a3c94c2a8f2302520444012802b02d2003c79e8411017605ac7a093b10a6e03ac0968f3b24aa042c7938f2f1dda060ca42412d8176003c79e816b1e824ec41ca8411025a3cac12e8f3730aa3c8c09481111e4e078c985840f107e3bb497b971e82d702ec0078f3d04ba3cdc0968f2b0cca0e5420898551e4604a4a00840e817710440968f2b04ba3cdcc2a8f2302520a2c05d844b1e8219941338f3306020c1c7978f2d225e1f7479d87e7108a4ecc8198f390c063cd205dc0e9082204b4795800f1e7a097479b98551e46044405d947921123cec797944506060bf40b58f411e5a1efc332837a889710440968f2b30aa3c8c0948111061e0c247998f2d03de0dc491f428b882204b4795800f1e7a0c9479298551e4604a408885c51e72025c145844b1e820c3c79981ef2451112e1928f25001e3cf42e28f390b6210440968f2b04ba3cdc332922e851703a4208800f1e7a61547918111017651e48448f3b1e5e51140b587b910920a2a1d0d7e91e7d04b60078f3d025a0c14796809502520bfc797908930aa3c8c034830b1e6607bc3d5884d051603a40b4860885170c94792825d1e6e16c42e288a31e7104b60078f3d064a3c94096812b30aa3c8c09481110062382c1ca841105163d042da93b104ee0dbca0091c885170e841458eed04ba3cdcc2e97f88823097479b9855310d0a2e12e828b1e6d0e860078f3d072a097479b98551e46009401581691e7614a479380eb03c6042c77681830b1a097479b81290f490e56012802b02d203b4a3c80eb0a523cea007c4111e56003c8449862801f0c94792844b001e0dbc01884111e560c2c13b91db1e5a025432c98551e46) (ReplayFast.packedGroup 6 0x5a40bc817306de05ec20887892332097c13280050cb25c4c93e8f390d623cd2208c0891dda529400a440f872a0ad479b801502e23cac17580891dda42242078f350082486c977809730c9103e2088f2d013a0e5415a8f3700ea00540b88f2b05d60224776908900ce05a420791bd012e3ce429680eb06123d0421b865925dd10de15a8f3702e23cac259885b0cba3cfa208c395002a05c479582eb01123bb48448067012a46f4207c0891dda00540b887791e55102e020981e86230e5415a8f3700ea00540b88f2b05d60224776908900ce05a429383112f6603ac1848f2d012a102c8de91cd262e12c479a440b86220ad479b80750a4e05a4bd980eb061e3ccc0f28f2686230c4479c80971e820ad479b8527072a00540b88f2b05d60224776908902d212dc3bc98091e7e1fe444586ed0cba4994c2c86dd08163cca188c2b51e6e5c4c0b88169056a3cdc03a91ad002a0c4c7a0840f06223ccc79582eb01123bb4844800f096e1a0c0bc873b30f9103e15a8f370a4e0e540b493bc872b0ad479b8075002a05c479582eb01123bb484481690a1e0e5434193991e664e1c796840f1e7610447a084b11e6a010403d84b70f123cfc8cc865d0fb9103e2078f3d002a05c479582eb2112022477683950d063ccc15a8f3700ea145c2888f411e72027c95e4411881e3cf400a81711e560bac84480891dda0e543418f33056a3cdc03a97b32579103e00a81711e560bac84480891dda0e543418f33056a3cdc03a81690a2a148c28d8f3b1e823ce418791ac872b003c0b4840e856b003c0b4839501920ad4207c173260a05e21cac1711e560dec00a82eb01123bb4844877286f7199432f81d51e810ad615a8f3b002a05c479582eb01123bb48448f2306f619641ca8f410ee6147c1d0c0bb1e790e560448eed002a05c479582eb2112534a1bdcf23002a05c479582eb01123bb4844806706f63d043328521086e216c45691a310f600140b0946486f700540b88f2b05d60224776908903aa197c8c48f390d6a3cb43ee91990f1261d215ac49b002a05c479582eb01123bb48448169301e0e842898f410ee6196415a8f2d013a0c2407580711e460dec207806710f646f490d922d0f121f84002920f02c2097a1bdc1ef08223cca15ac1711e560224776801505d6144c84487730cb2603c7a0849b074208641bd8f33061e0e542088f2325be026c04f8f251e7211543bc87ed10960ad40d384d8882307c433a439582e23cac10c80950a260224776801505d64224033800f02d221ec8de922d0f121f84907825f02f605841ca437b82e23cac10c80950a260224776801505d64224033800f02d20dec43d91bd0f121f84907825f02f60dc41cac1731e450dee0448eed002a05c479582eb2112003c0b481ef1e460dec12f91990f12483c0bd817286f707bc1ca8f22866300fc03e878923a64dea0b8c171060a3cb41868f41002a4224bfb8f3f0dda5fec3fb8f2882e301cc0b484111e7646b479c833102e23cda198c4111e7601cc0b48527066105c62088f3b00e605a40b88f3d0a520cc6bd980ea82e3146404b84111e7601cc00a908901123bb430f8f3f03aa3d041778171243600fc198417181123bb400781690f7e07cc0f88f331e460dec0b8878902f6483a30fc01501123bb40b497b301d614ac7a0865b05de60ec8c4441180e6005418980891dda05a4bfb8f3f2f6603ac20887df1e6e187c7a087e70a6e14c413b8f3d1e720dbc3df982d0b2219dca198003108a1e4cc0f441181123bb479f80152112003c0b487ef1e6e19fc299852d1e823cf479c827304da05e420887bc8fdf005430f86e11e8110460f88f22802b3cbc00a84108d6314e47da8453303e1e24225c82f09ad00563f780152f6605a432e865f1e823cdc1ecc30324c500560448eed07b201c403980751e4662047958f3708961ac44bb83711e663cc41468f29042a00fc03e87891076466400a82611e82032cc1e98611e791ac61ec80891dda01cc795988106de1ac4794828d1e61112e0448eed07b201d40398f2b00e2620434694b908960dbc39d839f051a3ca4358c263007e4642225cf3107b2112c0708169087610a2225c0891dda01cc795807131023ccc17b868287b31fbc3588f41011205a442191ab1e5a0f643ee91990f120224225484385f25ecc0448eed02d203a428788430ee63cdc44985330a5a3cec79e8f390dd66004bf181ed03e608647928f331e5a0f7c9d082151e51210e04483d88d635ecc0448eed02d204a41818f3b01d651e428785350a623cdc79c9221108621148c58793263e00fc79482791e560224776800f02d23fbc358920e8fff48d479347e985de46f2044d81d300a1fa47a097b300de022479d810b02d21ffc29380eb1e5250fcbf98f3f0dda0b9c8448f270cba0854130928f0fc20b1c3fc8f2d11520c1c79947e9af6601bc0448f3b021605a43ff852701d642241898f2706120c3c799842f300a1fa23ffc0891e76042cbd98f2700de05a479b87ff10aa3d0429580eb061a0c241878f2b1e5a3ccc3ee87e10ff252b4c1a48559e6e022479d97f31e7e1bb4c0284bf2aad1ffe08597f31e7e5ecc03781690cbe196c7958f41061a475a044d43f2fe63cfc37a800f02d22154791888511061ffc42b981902f202240b948839e4e003c4548f331e6206548e3485585d6)) (q (ReplayFast.packedGroup 6 0x1de487186ed21591e3669b86c91b691de637586ef215d1dce2f38da68de31b143618d348dbb361c2f58dac8d631b0c6dc46839b5e57a46e146778d86367233acb2b0ce71b1457446559616187e3618b0e8b7316e458c8af70b262c122e0c1f921e916e62dc95f915dd16e62cf8aea89b31db41fc844689373e8464944378e3e5b72208c4872e81103e385935a8817157c2dc43a19a521b246c6439587fa4cfa1c7c4e90d710e3607e918287170ddc2c5915e870f5d348ec82b10f9206b21c1c11924010e0609d936a833358e40cc437f9b961b0c6ea437b83fe181a192c2bd0d7d0c4627186be856b12042bf428b87e62722133c7130e160e6a132c24b29f1098e28a81f310f5075607e87e882e32aac5658409081a2af20b4c3f90891031e07f92e08177016cb4840898dca14c435f403981320fcc0588c22802b1374989400f8a024f02002c03902e23cac0028f3305da618a002c1711e566174002836f02e23cac0448eed00723cbc17782e901763d047968f3703aa43a4a4a868d0cfa508c79c400582e23cac00a8f2301123bb4793818300720014076800f02d2031c79782e905da3cb47998225241e098c3c4924d1e49031e0b88f2b007200547918005018e3cb41c79206818f031c79981711e56005479180891dda3c9c0c1800501da003c0b4822504c63c94acd9202818f00140868f3b02e23cac00a8f2301123bb479381830072032c06380ed2b3601ec3c4965f2891098e1ef937321ea175c66a41719e6200e417b8f3305f23d0400280d124623cec1758f2f002a3c8c0448eed1e4e060c07681711e5248343c9885705363cfc131983d0de23cf2131c03905d63cbc14d8f3f002a3c8c0448eed1e4e060c00280ed02e23ca4906878923320bdc79980cb01ae382c1b7838706fa098c7f78659302905c601c82eb051a3cba05dc03905da3ccc1748f2d05de3d041758f2b070643ea01cc03901120994002810f1e4e099c79b8325306e005479180891dda060c1328f2f0176001407680d502d248343c4879123a61ff41458f2d295a05c4799428b8f221ff41328f2f017600e41338f37000a03b487490fb0ce63d0479f86ed30b222a421696331e65099605d803901920054791800501da03540448eed02d20434bc38f3b1e4e3d0428a82b503063cf47958f31307a513479940bb80720dbc05d8f2b01920054791800501da02247769399232902ee1b782671e6e032400a8f23000a03b40448eed2ff63ca415a8f3b021a3c9c0c1826523621e949c187fd096e3cfc1888f4101760a2c79e4311800a0ad479d810d1e5e3c9c1338f370dda148c4548f3d30723cca15ac2671e6e022477685150a2e3cf47a0867f0ca9099e00a8f230112144c290851f1e760e847a0425f86825c020b8c21723dd00e601c825f1e5605c4002800f02d2025404b80931e5a3ce4792822507be4dcc87a85c119a9097e00a80891dda4e6400280ed04be3cbc133842d0f1a0c42133c039002a3c8c133940105690c4600280ed01125ffa15ac00501da0224776806710f61e82133c0151e46001407680891dda025404980c11e5a3c94a41919484bf00e400a8f23000a03b40448eed1e4e078c8ca8f3106de10ec0b880950126604a0b8c0151e46001479381e301da0224776806710f6602a01cc0151e46001407680891dda3ccc0f78f270306099cc31800501da02247768067002a3c8c79981ef04be46f43f0887b0f1200e479583712d8d00e60b880151e463ccc0f780891dda019c00280ed04be21ec3c483111e6a0ad401c803f1e52087400280d501a2033c0448eed001e09dc32c80372d22116c79c91891e6d0ad600a8f231e6607bc0448eed00ce0014076825f10f61e2415a431181123bb4020800501da0224776800f02d21ffc03d425f9e663c9c0448eed000200547918183261105c6799817104be3caa15ac0891dda0014076807c84cb05948c9920c84bf097c005800106de005479181ef000a03b40448eed1e4e060c9e1807a84bf005479181ef000a03b40448eed00ce21ec3c487cf04ca097c2058f3484cb005479181ef000a02247768f3b021a3c9c797842f2395097e00a8f2303de0224776800501da0344067800f1c163cc41bf838b04be3ca401f921a84bf08749be4171802a3c8c79981ef000a03b404494b71dd90056007816902f260c400a8f3706f605c479782eb01123bb400a8f37001e05a40bc8173260a0014076877282e3003c0b4817902e2617c7994171800a005479b800f02d205e40b9930502f60dbc07680891dda05c479582f725d63ca4132865f04bd099600280ed01123bb417b8f2703ca207a12fc2911e7d05c600781692f7a05e200ac00f02d205e40b9930502f60dbc00280ed01ae02247768e0b002a3cec0868f2703463cbc1c48385071a0e047958f332bae0bac0f2865930210056007816902f205cc982836f000a03b406b80891dda382c00a8f2f1e4e068c1408385071a0e047958f332bae0bdc0f28659103d00560448539000a0c4c0874005856a3cdc20780050a6660ec79e400581123bb40029399056a3cdc00a81711e56103c0028f2303de3ccc1ca816903d23c9404d807503e23cf495e8f4124ca3cfc1888f3b0dde4e1c79682eb211210443c887fd302e3cc414a8f28800b0c4479d8395056a3cdc00a81711e560bac0448eed001e) (q (ReplayFast.packedGroup 6 0x2fe4a2f8c04a0bf417c30990e29eb3024404b8f588f931f2487a54c79b92366ca5bc5931ae552d629084a4a9530fc41f14dc58e4e3712a53d0ef0b0152962068c988b731e942dc50d18b16163486854a18aea324a23bc575009611daa4ac56d292952762ee87eea92b15ac01b416583c606140b250598a2e1bbc2a15031a0c241643329030a92318b482ed05d2159523e355954ea91b0c9429893309ba70c4cbea4da5a1e2374c6d285931af9520e10c82f1056151e631d82bb0d7520860c38820a8e743a435d546b87e25e7a9f5c3fb27d533962ca8ce4a8cf0274a64520581264812a32c58b23a1517e60a85ef17f5516eab98dcaa89b1c74964544b87da0f8aa24c60f0c1a416a866c06f00a25d6a633c13b03a52ae686694a120f12ac65dd86c317852abe5578c67157216545584c678b2e168c6334aaf955e31442ce8c5ca43b145c90e54459bd237ac3478de2a87f108caca933aa847037427385cd0b9e4af438886c0a843108c85a541b83a607742eb9692a83300f407b818900f5501e04a82e923794ad695a80412f113dbe04a80911edd500615e8fcaa6eb0e9c9ba53ff8e2a159c2b496070729486690c93a29fc7161c2c58fe2a7f71c3c3898684a7cb4f946a286cd17754f9636597ec87871b2c36483c2a78708c48ee53bd8a62503a9d9c2bb0c765b2a9d8c2bb045d4eb615d863b045d3cf679e8432a7371b0c687481b903616ea9ccc6c319d14e4620195e0a71b1b0c3c653838d864c629b1c6c3195d32866508ccaa6bf1b0c67651e3880a478a190c6f306414d6e29884eaa693454499fc8010c3643ccb174ef1830a3bc28f1c43323c64782992c6c50d86351a98dcca30d92332a650c6c30d8a328298cc6c919c141763719312a07f12dcbe94bdd847a092401b4bc7881210145e34bd397a62f72251c4032e5507be0f784a2a07740fc81d86ed20b940fe37a86eb207d4c2e3618beca60f1b0c59053058c5a4c0e35594eca5ef0a1c1d14ae595ca1b0c57352ef8d6e1c5a179c2f705e641a2975d0e904ee0c347e5437d86fa108a4e1c9c326192d5611894f0968f2d1c5aa52e7880a3c52093c127309d4b863628d30a5ab10348ef52d1881a457a6e2c7290e4631a20a7cd1d1b8904fe09f814f006d475e0f091d69b0f07846c352a780820972951c2f730dd4a6628f9860a51f03fca53528d8ba65ea293dc0952ea1490e28b924283d7564cb5c41ab83d606aa93cc519253149d6277984aa4df1db49af52698a264ad2932c3c72b01498e08692d4a49b0eecbd8524b8c5a563a91fd7712efd48d601d974294971494525523183025232917c58728bd006e017801a8e631cfc398522d8ba64d22915c0912e45070e0fa81c2a4531aac97352178bb2160a029c06f00a5484e29796a898470fcc6115207869659da901c5dd2d6d48062f09532810303e498f4023831e020200dc01b00451cc63918730a3ff176c9f251ef869255e28f4c6b90d7e14d4a634abb95760aa28b0c05d22c1475e078820ca3a307a4b9e51cf8f761f84c109302a3970474b4451c987be034c06a96932a3e047c66a51c783ee4e1a21cc439087a1d7a8e0c18523d146c60aa8143293d469e201918aa347203c1ba51958d4e133a8c8c4cf24fa13328c7c48f0afd09d613a822ea3170cf49ed51898e5a10148f694370ecd1d360b9874d02f1456e3b685dd07f24d8c26c48558d5a21528aac5dd0c41452609895eea25f1b4421248e391c61c44bab51259b620b92888c3c70ea1442ebe08f16a1f7049c1a850af9abe168c58350ad8d7e1ae4844c3090dc91fae04a87ea916f1b449d188b70ccd0de60b08378a0670b0411743af8d560eba7f7d02b1f92060c78943cda0d20f348364fb5861609da7a0c5e5159d3cfe355932c9e7b456c1ba4f3b867a225a48cc04708e65c7405246f78c461bdc48c86ba9e730c4438897069e5b099c3424f2b880a477a793c5e103ba074c1f996bc9e4b09cc33e85b504520d42791cf390ea63cb47918f251e560c3c0ff8f2707f207fc187961b037610ac1d58f369e733c9479583f90a6e0dec3b6875e9e6f0ccc2264f358d86333a799c6c319993cc63618de29e5f1b144f14f2da55a0c3c0ff8f251e4e1a9c956807500e607fc18785370c1206ec215873b25493cae18781ff1e4a3c9c29b842703761822794c1e304193c9e0ec9739254d3c962eb85dd29513c8e0ff830f0a6e4af49c3809b25865ce49f085d723a93bb60c592969c17062c9434d878312523a6aec4890cad355634887252381325e1b1938e817f16a442f886110761f4c24f80c9017e0832649c51f0c1e161c24f976b0b5130ee29284ea84bb09749f64aef83164a5c8c7928695d704543d74ae98a364e42565c1d900ae075a55ed31b286516fe1dd85d902a215f438a85670ad216fa555c71f2cde1c5a53ccc2b1875272635f82e30a6250424c5cd1d1bad25de2fe96789197023435382aa915b00d41618309292d228e34a842491370eecb304885857a0fc417147df82a61f7a441c3ab07392156b6f956f26964fc4ad9484baa924554a8c484382de0d1ca87481f87f659bc1b547ff87ea29e23f7c3ff03ad1fa613994e88fcf0fec12392e48fbf094c12f47c987e60f8a3d2d4910f4a168c2d28d548f7f027c039830d2a891e96a4887a51b251ef62a691108f4b52442d08d5c8ef3) (ReplayFast.packedGroup 6 0x3f6426589e91146123450b48c7877e01d4037859d0b2a23444d684ca918b23ac2ce8a2a90bb093c8d94859878a29c403a806f09960efc470885913fa165c50e4859891a21721e2c8ef10b2231432c83bf134e038c07080df0dca0f1446e8a6d14be41fc4b98429081248640c28a30878b23bc42c83c5123e231a1e2c3b30789247e49e88ef10b2038432c80e30dca0f144a783bd123d253e0398071129e254c7e886651fe1254e07080df085201bc0c3858d29fe3c724a7c07500e601c40378f21030e4e5248fc0e101be10a432c80e30dca269c03a868f1506254c4be872b0672102479e865d123d24f6477885901c2196407186e500ea01cc038806f20fe231c0c29395031e3c1432f8ef8918f038406f84290cb2038c37283bf134e239447588c70d1e1b4420490dc90b3231442c894691df231442c86af128d2316356885900ea01bc265848d0912253c797807500de132c246894f00de01d426684cb0912034407185552bc61ce438589a7091a0efc1e280e100e60ef4a768335054a08c449e88ef0b2e23ac4638993118923be06880e1066a196450488ef12dd24f649e8a2b132625a24a7c3bf11ca28042cb8a2292934374841891f8cbe435242cc9490d5a216448f890f8d26196407180e114da1b94368890f142d252642c891f00ea01bc26586c71292253c4cf885d890e21724cfc5a313ed253e42c891f0d8e252403a806f099612344f44949877e237487388be923f0efc03a806f11ca297c35684cb091a168c5004859878a01d40379537113e229c40b882d0d86252442c894f074e25f4265829b052a247a4cdc4032d6243aa48fc9a70d96247ca4983fb2a7e268242cc6c92a6e227c42c9171133611bc4a9899f13ba121c500499f826a458a4cdc07500de131c4ee854d1185253e34886252a6e227c43e86c308de192c3658231114e20b444f8817078a269c1d3897d123e0feca9f89a1057a5d724a4c3bf11c924e60eb93bb03a50efe1e283b1077d243e03a8071286a161c2c58fec900f08c49964577a1a23f921dfc90f046215dc1df83c507760f1c4a7880713ee281449c8a010d2a5db2403c3bf0aee243c4a783c5052a0f1c1dd823100ea01bc2658487100e266c36789a729d6212c54186c314d9201e4a3899f100e1b0c349976d1291267e53889618d8629624a7c3c507760a54118824b129e01d403793e8929f269c49c88ef2ac228224a3ca0d14f9243e1e283c70aee251c2bb83bf00e201bc4878961129e1ca449c8a01133e1d0434a869313ee09944fe499f80e201bc44f917122a22456098819a921f0f14a4083bb0aee24541df807300de0a9434686ad121e5774855490f8e52037c0688019016e243c19c86cb100627dc09889599e4e4cf248ac901029657742f0899f11f61b2448a494f8296066a477c9ab12012176361894e900f297c36489dc8aef0efc4d3807300de15dc18988070e5221744b082a50d1a1a9c3a0889f113a45c487988ee929f1b144e9490787fe28e2477c07100de066c098915112a6253ca30895890bb0f141dd8231120e269c2bb8953063623bc125885c920f201c2bb83130ae20efcbb6868d0b3e1654203919328ad201e1e283c70aee25844038313078a516449286ad052a0ffc53386c91472278a403c577078a0f1c189807314fa51644929755049628322bbc3c50776241c1df8577100d255e244924a90bb1b0c4a44807878a0f1c2b896e88aef0f141e3807500e201bc0cd813113e216544ab8a7522a21a9c40384cd10ba15342bb4a558d4e132a4f8c06f00e2066c09883c5078e01d44f8854d099a0a6c2ca865914fa25bc54349f193e216544ab49f1a2a2201c42e85778ab201d403785950aee278c237847114aa132a483c90728fa0f124c9c6d11095241e5118907143a27c4a899468920f0efc39489a70d261d04453882d0d86285c36389070862100ca148992a32701d4039806f099a0a942a6824b2c8125968c991d092c30eec1e243bf877e25a4a78898312fa25942a6896092cb01d403784c70b2a25942438960a9e30f1c1e2496f81c6038403a80710da21b944b743bf92d20f14203859913060efc461510b920242ae36589f6919f091c15043c580ea01bc7ea910b078a42ac263854d11ca1b1446750ab9faa442c85589ad11a10f1688584071faa0f14a7888e892c31b144b054ff9fb228aaa78c59911a950f60f3820ca1573f54855910b0b2a2352885c07100de0682855c3c51faa01c403781a111d13f56038806f093527a62d1859d13d128460ab83fd0afe1c541b349bd8b1a3f5a1e2c3c50d5e50f21e2c6af078925be7ea858d21550f164d380e101be01cc038806f08521d4420383c512de26f450882071fde442c1b88fbc937b26f4038806f2d0d26f63a888c2936f1894ade49a7937a01d403786c3136e1ab42658489134d53a6246924aa9934ebc3889360a77f04c42c149a78d8a269a8a6c715292a3cde16083e89a870af450f83e70e260d1c0ff91f926610f8638b83e1277d15462a88a6697732ee43668d4294ef0f0479b415182a20ee453b806f00e2067a53bc1510ffe29dc38a857f077245341a294c90e3a57fc9f587130e1e1c54a69c6b90d7e0c249df54c9868629da9a8c6a9091a1d243aa9350a8bf1c74b28857922c1438eb048b970b2a2e22602c033004a4dd494492e497f3)))) (q (q (ReplayFast.packedGroup 6 0x3c9e1ff8f21816a178c0ec4f0982c2261277cc1610bde4f32724c5d9224d29d6ac98a7482d31db40b44a09a7c228249374e478dc21b8c0754e238dc2504c29693129aab22fc2be4d43864e0cbc0754c2381f64c7a4d0c1b313412f760ab969695574544550c13126d52a1e2018207283e462a541c33b272112061ff848094fb5a6c0eb4199852e066253ac5e102ae28c42be4a718e3a09b445f8f2494db07dc0eb4a678bc2480c99e814b2b3e188430d805b0a060abc49c49ad866626b2007c00f2299297e007945e94b3003ca534a51801e519a524c00f292928e600791609463003c9ff4a2b801e2f7209fc00f027d289e00794229447003ca1f4a1d801e47a250bc00f2361283600791c69413003c8ad45bf801e16fa40fc00f103d2816007949e9403003c5554039801e00e24fec00f235902ee00780ba93ef003c9be49f1801e57fa094c00f025127a600797ae93c7003cb2b49dd801e5eaa4e9c00f269526ce00796a0935b003c92249ab801e5bda4d3c00f2b4d268600796e4933f003cb814855801e21524c9c00f1845260e007969092fb003c9604973801e59924b7c00f2cdd1526007854892d3003cb354961801e546a4a7c00f2b29251e007959c925b003c9004925801e4fc2487c00f23552406007938691f7003c9ce48f3801e4a2246ec00f2579235600792be91a3003c92a48cf801e4922075c00f01d5230e00790f6806f003c01b48bf801e43ba42cd69b0739208e03893308f030e145c14481816a0b8a21fc431055a0c4c9f9443b806257621e2c3f11a850ee615e9571064905ceb4f80e1820a0cd2068c0d107be5c1a06fc5370c0d034627183110d7a18cc9564075801e5254b79803680e71c5c038c00f104501be007962c80cb02a4a354029890224d2013c00f02a659c2012c11d02e50066b3a8172801f003c88a80e0801f006445f80e107720094007815b076e1e02007c075117e037c0148019004e0a3400791b30931003e013800f01c2037c2f1843e804f038406f832d0772230a007c0df01c20cb401380750eb21c141fc80d12e920774007806526e61afa032c0d101be038419680750eb20fe40ee800f077201cc038806f2a5201941e2843b11aa26ca21dce251cba0dc449643c580321c7c06f80e1065a009c38d8257085a01cc03788d080eb22fc07083f901be0ee4216807500e601bc01280190f020edc14d843b07560a340ad84c910b22a842f1865729160f1427e843f00ca233c1b888d19caa37dc735803f2e65233e07080df0f0210ec00c83b9117e00941db815b00de01d414d84c910b22a841fc948b09fa178c21f8065085a397471894751bf9019603a807300e201bc0328e491c72388c7238df11c86025c28c80f7007a06240f291a105ee38ea42cc06f00ea037c3c0829b099200641dc88bf004a03841db815b065a03442a68858878b037c070832d07891e067ea8780918701c40378efd136522fe07083f900ea01bc38e88bf119e284446184c70c2a49ba467c8bf01be01d4037829b099522fe2f0871d01c2037c21f8487091a178406f80e1065a01cc0378019004e22fc12b82a7097a254c46148bf81be0384196801901a202dc2f083f92bb51e061dc80df01c20cb44d9440788a23f3a1dcc0e100e201bcad140e387724d1206fc0df01c60384039806f07820aa2071c0df080e1e0446180e101a2009400c854d01c6056c8c98859816e5b12071c07500de132c03982a5004e1c7424685d912c2244a06fc0e100e201bcad184070f02216425e88c301c2038c06f926f11a24cdc304440791f6101a2a8c76d0899101e45f80e1076e1e0420384bd1421101e03780e1076e01cc150824f119e1544203806f01c20edc03982a1049e23723c0c8f30f0223ee07083b7129d23ce3c0892501c201d40378407099a1ab447981510b4a50aa479c6ad01c20edc46784070b3e442a46ec59f14a122fe070807300de0edc15447818f0201d40378a4909991e06492878101c201cc038806f117e0eaca9482a905421004209868d0d5a1a9c11888dd14be29b48978a5891bb1b0c4d08a710676355245fc8bf00e601bc87082a504963fa245fc0e1117e0eac47986c712f922fe039806f0032009c15482a10d5a095a3c0c92500ea01bc26686ad00de01d42638729128e227c8b8833911f6121c45f8781120d22fe19c80e100e601bc00c802704ae0a841e088dd2a9624042d188be91f701bc03a84cd0d4e1ca44a3889f22e2590c2f0896911f6297c4878a5892d31c744b0c0e1224e230a47dd54b0d9223ea46ec9f72be223724a3c07500de1d0434684cc924b251c03a807300de1ab426482a50912092c4f186cd1249254e3b68620929f038449ec76d07f211321cac157072a1c542bf491f923e0daa46ac18302fa37ba467c0e100e601bc19688ce91a327a446a859511a1247e38a8f9c91df174c99a48eb9e12061c7dd48e9abc61c347ce48e587e65152470d1990f124c52463c513093d23162d884ea90b31ab44a343c592e61b2c47943bf848e0e52070c3c501c20efc35686a712c10efe3538a7081c3216403980750d0e0efc4d380e301c2037c038806f254a510439d8429118a23a45438983144e10240b08eff031e3efa462c3bf01c201d4039868701c64a9446288e50b3a288a462c73b00e601d434386cf077e01bc46288c711aa) (q (ReplayFast.packedGroup 6 0xffc9a34f2d81ae0cd25f6c303055125a602c805d03b904fe4b4813f171b1a345c64b9f8d1a4b3a5c6c48d259d2df653986570ace15a48b14a8f8d9a2fb24b4c13f0d1a46ac34989690c5a53b45be85a3151d2df609f868d0c5a53b44b495130b4605ec2ce8b9f0d9a347a4b4cb7d23561a4c09f868d0c5a53b44b48a8f8d8e2e324b4c68d265a0944ab7862d29da4b3c38d97b30e7609cca13845b12d23cb43638a8e96fb46ac8d6813f0d1a4b3c31694ed0d26122436386c516f946b609f868d265a0944ab7862d29da4b3c38d97b30e7609cca13845b12d2544c7968595173e1b3456f51ab827e1a34967862d29da46ac5c784890d9a348a8d5c13f0d1a4b3c31694ed091216545ce86cd1a5d44f62ee876d2279468652485c8a327093c9724d77aeee35da57ad77b1ad2169457a516384a2090401b516188320e628adc0d501d21552226d3b7089944d604683b10555442e2cf85951a512f5e5eb840517c1274e4e9864ea1ef1234abe50af875a106c0b783989fdb35b42cc8d5e833f59440cf4dbb83ee497a6acc493269e5d5a69dc5e71ba1319e63397691aad2bce69d8d590b3a2bca6cac1311f8534ee2d185951601334623e8972983f17443af4bfda8b636aa565c3f90bae06d456580b72e712c1e11686bc95f3034cae849c380b60772449d60d1acd1fa620e841f01d505160ac81448c7f181c0fc85ce8b7f009c0ee44d9a15e16542ce8af8873f0e7c6ca85a5160d0e7e2cc9364867f07fc075426788fa00da09fc267127a0e7c34a833f0d22367c09f859d164904fe1cf8695067e1a446898d9f0e7e099cbd9863f1aee16fc60f84d919a21fa46dd8de70bde04fc38686c91fd9136634886951b3e58f439f87e91b76157c89a88b309b2379a3f4d34321ed18fe19f839f0d2a1a442ca8d9e89b317bc986433f867e0eac5048266867f09cc39d8267073e1a54bd98d3b067e224c6008b030b46356c26c8bfd0d9e1a546c48b032c7a5ecc3f486951b4e33dc65b95010676587ca8a8765031618fc45985b3138534ee885839f0d2a0cfc69d914d8b3a2a9a69dc267073e1c9c139873b0d2a5eccb028ce50b3a34ec5fe8b0f0d9e157c8a6958916594536bd988b3226a1fa45645135a2e20cec8ee863f112d1fa63f4841d083e230c30c961b11b9442e4498266a1ef1b2489a4267873e1a4434a82671b9a16646cf50e18d962efa86ec5e10e2a25a483fc48f26993fc66ad85a316052ff62f082730e765ecc34686850e22285c2be426784ce0e7c4acc69511f723ec6c8859d162d23ee2d285991605099e1cf869504ce1cfc1d8868d011a5f441398bfd054e4b1c39d88fb2f665814515833501a636940a589589fcb168c58f4f2d811a0ec4bd9868d11f60a9c4fb803708ca132a0a2c145006d04fe04683b12f661a344218f2d04de09ac4619357091e11f445f813f1f393cb615494bf06261004218943722ed34ae2e886210c3617f44614c678b3a16545784bfd8e762ff2602c7570c412ff618083031e5923ee1a596d48c3b47749b791ec873f0e7c30e8d9911f60ec404681a3029616546b8461d8d26365c3498bfd076202340d1814b0c392ff62ce8b1c8c3b16546b744d99a7611f499b439f873e5ecc26c861d1b32301447dc59d163d18761cf893d073e18746338fe511f6167467a48fb873e18746338fe504e61cecbd9868d1fe22ff41a383f30fd2107c20e88c30b3a355c6958487099e131404584ad11f52ff619f907f0b3a2ff465a8d2b082215340989621138541fe2ce8d569fe30e7c30e8d75264a121c2a6922717793f96139873b2f662bc45918aff15aa1c8cb028d3b161617bc7f28ac70fd210043b388bb105a54427f2c5ef0de6462269dc71d0aca3f948f7815512e5319e1d88a09112518762d1861c927b0eac50447e9868e34ec7e9461d873e5ecc63384d98756136449e830108360ccc07588c3095a187446e87e884cf42ac19f826698cf30142ca8afe980b0e7c449c3b104e61cecbd9868d2c0a02340d181a12fa20a9c0a3813b02de25a4502803724725afc342821f061e319c2568893258603ac30c81bb2c350e7e1cf8dc72a8e30146b34d3bad360e8a602d6110d8a34ea19fc73b07520ff419f97b3180a0e9c139968a9fcb1c742b2857f091e11f431989e2873f0e7c2cc8d9891e702340a595b4873f0e7c1fe86932f664dd43f392e511e658147f2439fac1e43747f886930b32365c133c2730e760fe41d6868d011a5f44153832d20fe1c4438987050c6e099c1cf927329ae05b40a3941aa0ff0eb4046907ea1bb438486e50ef82862962870d0e12c1e09cc7f88c671a2e167c2cc933d1aad319e13997b30d1a581404697d1054e4a5418091f3066a4b1c6338a2a9fe33fc4870c3b12c1d3fc67f890dd8d2616646cb50d58dda10c27f8cff12c1d43462cc8afe9fe309cc39d8347073e05b4bd9868d2c0a02341538a2b0b323fc2855c41307565502841d2072d1541febd9868d0e7609ccbe8868506560ccc370907f083603aa83fd7b30d1a0aa41cc833302de03aa7f8c6c717312ef63638bbc9fdb204c8994fe98d8e2cf25d7cdc70d8e2eba7f2c6c7176d3f661f896ea9fab06949cb4fd1826215fa7e7c3c10aa13eee37986e72b090e36177838c82fb05f4ac847df86821f7c50f81b710453cbe2ed86209463055cac98a311f39) (ReplayFast.packedGroup 6 0x1b243618c4c8aa303a4796413d868225bc456813c87eb40e437a9052876f51345bd43a5895e131a09ec7132aba25ba071c3b707ea04f449280e3011a06847f88fcf0aa20cac0fd8dbf074904f649295c9027911369b986930d2a37721b4d1f51b710b7e36e868282a3391c343413d924a0fd41db82df22d604f4972823f22ca05443ff8369006e27ac5038a530b2628a21b4c3f505be4b9411f83b70fce24940468369089a43fc89d95650551113616f86392dea1f9c222d55d16f50da631c960506564e84a7542df888a249416f8369076e0fd41b693eb0ffe01bca94950916f5111649287ff07ea0b7c0378639006a02341db88cb048e1a0453b898b088a44ec8e1955d089a53c4231845d098d262e046898a8d03232c1af8247124a1ffc1fa82df00de02341db871f0ed6262ca94845d08d61a0439e498b8c720ccc13c8291274244dc35f84ab08ba262c2645137806600d4195951e9197249404683f5076e44dc19688cb25120a8289bc2df226e1c3c38a89250ffe0fd40378639006a023438f94d32a12118c22e84cb098e1a9c5dcd15b2a8d24964928bb8a7cf168c56e4bb9876e2ee41fa83670e1e4f9c92285b8aae31c4c38796eeaacb0a442215563898a0a5c263511f8c7252cc88f86e4aabb138435f4bb982ae2ee2360c6390d8154a631c86b90d7e0c24a94555981160aa2aabd5a90b955556255920b2b711a0635382a90d02132a9fbd3f716f5553e36386c3176d4e466a786c91bbd47a62388d7c9b7f093c5bd4da98d2a1a4c5fecb1d0b4635ba5dcd1150b712dee5dc86c70d8a1b0c5bd4bb997721b243658b7e8dbb2ff436e868f2a5a47a236ec6dd1b7e179c6d14bfd9b521a3c5fe4da98dba374268ec12913fa1ae2558cab10d8e1b2c6ef498b8066281434393910a5613842aa414f9a3a262c0a785e71b51551e16194eaaa8b5c4c22e84e50aaa1312aa0c6c70d962c7a901c71329d532ce03894ea84a7480c1218253196510aea0790ac874b0e94890842aaa672c7c2ce8d98aa534e7c35f551fa74252f2a8dd69b0731544638794d2aa1f177c2855509813e138403754f192fa53c2861d5090cba197c8615509a0e2196c83d54ff93061afa907c0fb241d53c689d86bea9d7022435d54bf86120b0aa5ed4b32212022431c911ea9671aec35e809f00e149ce9398446a94f14a430d47739b3636dc2f78de28d071dcc6c88dd50bde1a0a3b9d5e90ee61a0a8e1c0e92385527e0ff837b01d210aaa4ac6af0ea1520639b83bd2b052df6356848d16f921fe43f8740a8eb51d4674547d8d4e5c4aa3ac59519e9278e50289e2a8d35c4c2825467aaba315aa2fc40d274518c6a3684930c62095452c545b8d863402a2ccd750b2a3672a21c993288600da68fcd210b32347aa2bc55f2aa92fce5fd8bf10b322fcaa2ad713098d46de2e281f9236d485e8b194f8923f1d5c1f98a66828b485c0a28243123d2da65b486c719ed4d063948741113a202c19e840306ee06149a05443836e29b45115441a44e260cb314bd797ae305217fc2ff04ed50fe07f817ca86f1b1c5ba5435973650ae3638d9ea5b705d4b418176a0b303bc96d43698d5a0da2329c6ad0ca51f7e4a887de8203040482c53f181864fc295bc0ff256d4e1e07f9386a48b564c9224f598eda45521dcc3f10771103e354840e8723024c7ac41278722049a15ac56705690e2e396838a9393272435d54238a225f72a0fc3c703391df6035877ca8371484aac521d85de48724f4c09913d14b6e02392da90e307b443852a1807a4a82a09c04115794ffe01f930895d7063457553f18182510a9f4c0fd2fe1031e0f380c68ff703f43fd49ddaf9a2772579caf32e894ade28992b6a70f079cba947af831a1eba4d3d599134d32a61f8938695832b042ca85a315852b06560859d19514f86394963b273b1b0c63f539588f61ef29c8c46d0e1a1a229c3caad2ac94df602f849894030514539448b88f6122c5004a4187fa290286cc24d00be0db21dfc6210b710e5637790d880df0eec4b7806e828b123c23e8145117e3e721a1c3bf072a4fd41a1848f04cd4b1eb0796129597034c5654add95ba167468f526f8bca49ba4cfd5dd258d01be4cf803100dd4dd63ab82dc86d3093c32983bb06d204f442a53739bc21a446f35371811a49ca492c3b71411194e3898343068a2494329536f85b64dc29b2cd0d0d22344a9a7c1751e0615a47ce534d9b321a446cf5345af462c7a939c1a1268a613a3ffc24d029a1ffa465c3bb065a091c4654ff18eda47fa672cce51fe131569a6927318a94d362cf859918a1320609f8c7b0d2232025fdc59f0b2a2fea8a6d14d18013f3e1fb832d1f9d4d2e6b885951b314d1e2b38a72a68b068c08e81a0a66b0ce461952c7a1e21a5444952c383ee47e2960d52d17f94afea5994bd257b06cc15f80ea985f4774aa48c2ea51343a416e52738b2a318a7f6cfed0b3e582a92ac4cd099e12ac24c4b63837e2d8c2e687152d4d2d8e0df85ce968b2d145b152498d222bfa449d54711251b7636e85e92a1149160ab83fd14220d9c247847d12dd338e0a581a2994f338c2018ca6a473480c126823f1965480e1fe92f306da054c4b74cb387fa009c4b78366958b32cc2ce8ac4a4031b3454c489b849e226a8f4cdb90bce36728e3c7230ec946c6400880b227146b608e9828a357))) (q (ReplayFast.packedGroup 6 0x7ec1f243458d961b0c5e2425f816a4e52126c24d031e061477f424d9e1a061c7df4151805e0ff495c824d01c61b0412383bd07760d0c500802f07760ff40a8824d048e0dac1a281752572038c36084230e2a1c3c12f86a71c460ef41a18633076e207c255868905020a1c45692552ec61554305856b148224921dbc3fd07760ef4057930f0b71097e35382470c66178c4838481016a122c140987d0a1509361fe802f077a038c1268a31076d093601783bd0776284211fc25f047e09345bd85e32816510c13e876e872b0434127436187c610a41f181f707d1054654092b9005e0d741b186e3004e12ac1dd8f0301c61b042118a07077a055c31986a706c2022c14c828702a222b4bd386870d1207140e882ad0d6a1c342e78201086e17fc30b8a01155e2b341ca892486c32a0495c802f06ba0d8c371802709560eec38f81530d82281c0ab83610c661a9c07183bd24aa132c22f845d0d7e1ae415686cf0dc216d415283131a864e9c9db89770bba07640d28a01155e2b343c388a31982336c9cb8cb895032dec503c157005e0d841ae83630c661a9c1dd83bd01c61c7c2f1875f25721dbc13e802704da08bc81986e308460ab42a68a0117222abc5038acc94eb29d46454a07940e0e565608ce51482228c1ca878694eb05c42ce8a789483319c34a8ce494232e4436388ff99ca33e2465c1831fcd22b61fd82e48fff14dc30446e38c6609b49d8467d8cfa2eea360c34112a218cc123949326620af41978aad1c8d19f63638dde8ca7524c5bd402f87fa00ba31acbaf09b31b2c3618bb0888b5c9c30d436d82b2232a0a4c63b0291093eb4f8334839359b4a824089811209a41174199833210342048c8c8333309c2028c3682932b94038413d9492172a017c02f2242093c0e48341265e0db2037d04b030a3f7a017c1c92c2e01bc997802f039204f491c93e311fd04f639e92f3049e4cbc38f920b08d622b45bd406f805e072438997b72472008409e924d029259840cc806f09b24c3a09ec7132f6e48e40108445048e04f46df44d9a6de02dc3178a74888b0724b0b87132f6e194c389802f2f6e48e40e4827d1482038c4928a0115e6339426c86d1114500be0e4802f06824cbcbe7836d92a248e41b3cb7b04fb11ec270854d2fd500be01797b3247100be25586350d4e00bc99792f32f9e08fc1b3827d0d0e1b8c161844486cf18d4353802f06ce0504979824d047e4cbc071871f0d8243fc31a9555099619f41b646c185523cb49d094ff2ac50db622e86c086bf2cac3638a9a805f07242ee802f02925692017c02f257248e2017c4ab06be0db49f586a70392038ca5c827906da52e413e8021005e0d140ba84230cb2177409e81d7261e3bf405b817101a643d42748f171f5a42c484e90b3007a02022b5cf1d20ae3f9ca3f8fb286bf12ac35397c30d9e0d7c0ab834502ea038c21181c90ad64cb450087ff2f42228e6728c6711461362500ca01191515ae3b49480833317740a481992cc111860dd85d70ad613a42e7436581d254ba0e4c3652242093c4a8834124724cbc0e4949716f507261b2895106824cbcb4b9121049e038c38f8a1113ae11841f292bf0392071429593f6942356041b2834126722f742dc41c983920f92230d26b061e54ba1b2c36524725b642f18a8086cb0d94a4b846088cf35bc6ba86d11ae111861b28a1108c2119c35c4c238cba196c83e4a7581aa2aea508c3650c721ae431c836514ea2ee46118a1101165512508c45d006a132417f82471421308e3578a7497731a94a864a7588ba139453a84c50996042c2aa4a7588ba038c3b784e514ea091c9f5843703a20b9414e93b7098d29d622e8a7516f5284631c803517710d961b284611422178cb6c923908b622b2508ca1124722a069e788fe94eb093c2534a1186ca12a6233846d895612a2230c09f08c648e21b2c46106ca11b4456847b24722a04af648ad8bc65b5cb27889ba47218e4456955c88db038c1b2876f220111861b2809f09c248e21b2ca112452226c922846d21b2126401a845f08c20d941238c91048e1c7c39b94d286cb284435783650e1e1d3a502c03f18451ace6638d09080631da236c6af14ea4bcc1b3823f049a0504359846d0e1a4cbc5028689192342b40749546940b43fc35f46b38e161acc3a597c7140911b638f846d0e2e2a0491c4a758e2a1c3c389874b08da5f1c91c49d781aa035c37246b380e21acc4eb4a119422226c99c8715249a1c4c38f9510942329d42dc489b9422493444d8b7a94232844997870f2bda28449f5824701c61ad43b782e303a210da53cca79197528465088dbf25e5284638795ed013e48e422e8a110b7130ae3978765234622d253cca79081a30ac6484f319e6237aa796c68724c60aa26a2c4e908d929de3628d448953118c25490ac829b1b0c3648d4e80df29dca8493e3029a01bc11f8639152d36e6bb78d7c99f733ecb2c8405081230a253bc24d27510bfe15582ff054d05361b68365029a1c54387871314ed2bd613e868895cb02744ebc0db223d23fe4eb88fe952f1afca5f86b894ef1c7ca8494d2876f1dbc1db4a538d2a5d7a514d541152e2a62503c6c719f128065668aaf08121362226c44d288927ae3618af493171a3c5954925a7221b143618d44919722fc50047ffa08206147eb46dd95ca1b143648b1e8d03) (q (ReplayFast.packedGroup 6 0x474aea4d459fe22eba6a0c1dd05b21afc35d85312d1934b640a91491e292ebe5ee91e1113e0fe4691832d102e18f43408b8f2eda08c4a498baf05b9330666089929a4718f45bd4d0998ee16646344cf9847a18d2672c46f0c95336e8698665210127a63ea8f2881670fc415e9493110a310404c80b3129e269c1b289e899b31b0c6044cc9910a3264059894e998f0af41b04cc18582269a59fc6c30d962cfa65dc6cf131d0346271832507721c440684baf855a2eba65cc33b266918de1a68636995f43cc405838a99530d1c64cd32b22da524a648c5b1220d323640691710c8a5522644c6c716710e9e36583a686bb04fc1ae4c87805e31e65c78c78958b0f043b6808d158931e660c8beb8d8a2faa5d7cbaf17b904b6186812c8c6f18ec81942f786e20bda13ac63704e9310631c955c8053159c014440f881e4d42538c02f14e130f60178f24986f00bcbaa45bf8bba075a1fec3fd0b7d04b629a812c986b03fcc014c2d88a6508a03acb8100e9034606894d0984f03a4a484a2781ae289a17bc2f7239d27a608289e8983f1b146a04bfd83be18025eec6c90d8635425dec817253d2ede38e8e4897675a9c3034baf8d021b0cba6931a93430af41dc923b1fb214c44d04b97857a4cc45568e4729d52e3e364930a9703026c04f85cc9307260c8d04389815e5aaa155c38905552dde09d80369387051c4e14b738bf6139c9164b71a94e18825b6cb6d286e34ba5b6c6cd0d8a2e725aec26b20652d5e6cf86c51a5909d61a4827495bb2b749f3859515bd2cd638d913c8923124423f89928fcf2cd43f34b49836e075a572c02f151f2b945478b3e966b1b1c3628b4895cb1b143638b34958b49cc0e4875d0c3527261f882bd13912b0e0fc80ea9583391c1c74aaf8eda307a54ac68d26592a462e885ca9147228c5ab86c516c12a3606995ca95031b0c6704635857627221a1cab10c6a091c540859f06852a065588635048e167c5c546718ce25bc2508ca110e2d29ee4b084cc942308bc45f4a07874e2eca500d187237e520a4bdc4dd01d5141e28384db01d5254602c936e915b22b469186cd171d22b636386c516e5228e36686c71945217636286c319b91f9e5a886cd18990eee1dd8ac48ad7230c31043ef8d92348a1dec6c90d86328a1ddc5a50b322b0a1d3c3a70b4a166454843a7952a16745cb43678ad62e043628bc282831b343638ae681131b145bb402f86ce0ef4017834122425a5c0449159028221721b3c02f07de02248c987e7077500be04483a70fce0d9c01744df8bc6292426f93212c9a59540e296a314c50eee1dd8ab090bb1ce4b45827f0e9d080eb1f9190805f080c01787e710ba2dea44dcc411bc5207e135826f2a8d1b8e8f48d4e8917122c01b46c1894e2dea359c6bb0d7a18e4275456b8d9a1b1c6a7455b943e071444243bb90ba0eea286c50d0d8a4802286cae70d8e2a3226cd51b07c9122e5248d4488cf5494b6085ca871f52cc04e8071071e00da1ddc08904065bfc1dd445f8e1a10de260857a87770eec1fdcc670d8633921ddc3a901110dde29b90ac86db5154282436787fa178cb6c889a86bb31ec3498c7886871b1c6b842478d861364365859f171d08fe11f86c30d962d8211fcb5d0d8e332a101c3a70111057e3628cdc82b30564363823e82b32dbc3618b6c82a71acc6168c3c82a336cc67e414d890e14320a2c1850865022642e808881c71b1c5e0408982a2038c01783bd0e3e05340a28ab107f602243b792c9124902269e783fb048e4fd40444145829a054c12383fb279e0d0a044c14506ba05641b6807128f20aec044415382a2054c071802f0776080c0af83672a661a443658b6115324d045a8436796de08fe3658d0c8407038c0a8815302be302c23386930e8222748798b712745057e1b3954f21c105360a9815101c600bc1de83bb047e091c10182051e62322c1fd872b058a10dc5958ddf14f629fc68c8c871afa335c312833d029a117c406882911665bb41bb8433086230d417c815f01fa1b5c8c1445f902e3cecba6972b0ab60ab40d28f391b8110de9d188b31176205c416939b1e6654fc3618c7c840b5dd46f24203847e0fec123802f077a054c0a880e31816080c2268741113e229c40b882d040a336468d953f191108161028f350e82229c416889f102e54fc9ce42058d863442101c151181608fc1fd824702a6038c01783bd077610dc1de83bb01c635dc245845f040a1d0444f88a7102e20b41014205880a1024619420387f6091c16283bb084a1b5c36c856b2a7e47b4b3e897b12fe2adc1028203230515ae1dd8caf0b462b22245d365188632646768d0d0e824f7c206833d0c4a227436788af0e024c642f2855b2992340221bc4370d261b4421286c3168d10de21b8c0b0e82227c4538817105a122c3618c792a7e3322245c6c31a1508fe01783bd156200bc1de815302a2038c1dd823f08cf0d145de8de0886f117c34a8bfc847f122c6058741113a43cc5b88425047e0ede36186cb1532168c5c7423f86ce119c9d18fe482a700bc1de843707de2544071871f02a608fa1b3cbb70d8e37620a9c43706820fbc4a880e3005e0ef438f836302a6050403883b706ce009a245cda908bf4d142d18db886cf0d9c3b7940b16f510de1a080e3048e0af4a49832719510ede81982c104d20d821b5d6952676) (ReplayFast.packedGroup 6 0xdbc2ff8f19214a1cc43a08bf9aa162fe2798c70d1e6141868b285b904d6416c8304f198bfe053c78c97a0a0fb1d549e25061a0ba0eac20983f90bc2075c20e857ca0bb0eac221505b82aa0eea829d0710a3e41da097c13f084901ce0978072a07b1aacae2503ba6a647c417047eba076416c83086ef2079122e50485b888db11b4245421984320bc43f5503987fe449245bc72b116d40ce29590ac9fe31da4a474fe5ae2648b25a0cb410d8e30927efc81f22c2551a7dfc62d29d53eb631693ae9e8314b450e4f3b97c6081c55144418e721a74220944f0c561c641399427240e116c8b14859868e21641f24f39ad3e52f25cbc4e9074e290220ed0fd2d7901961a3932b143e107479a8b97065e019253ec02514f93cd631c81b700e228ac05788849e67481c01b445f88fa28ac01b845f054535de26f83ba86930d246bb496189be11ec1dd450789ba5faa26fc155231d1066b4d9556821f121c2b284df04d60e6420c841b12c2555c0e2810f0a0d3cc638887152105137e47785652a56050c26f80369e5f1384b274f25805225cc24a81550b053c5e35382730e760074043848f2d160a9c38a95689dff30943478c2097ff02341398d41215e0ccc5ff4e4987f2017a6a9c347265511c66a984711b0136ce0b781a09a5b174c6964bff8c662ffa6bbc23d276535169b093af06225c1c57c81f914a1350635397d09a5b1594aab4d1fa6c2138c1d34d099e821d9a67cc2732aa132ce8858d1e98ab017412b4bff8e7609cc3538e470d092c1e26e8b06975f13743f443a581ae153c1d24b5d868e2d7253ad765066929c615d8a4094a709ac11e82a28c6b17840a583ff2afa5acc99e848f0e2222fc6a0863493575d8435f86e12d1923ee14e8297120d17ee11e89f127b228aa22fc26b08f6117c1504063815e0924043848f02aa018a23dc031069209acb4543bb99a226aa13ec4e108f65faa123d171102e34b20b2c16507760594123827d0a9a00bc91383b7816a0ffc2f1936b1e62076213ec24727c605941ff805f26d604ec038854d175d05960b2854d048d05961a283b72aea1cfc017827d0792091c30585e309da121c9a1881308224d3cb6b87bd07865fac38887150ad207140e784dd049e186430480e503be07fcb538a75208242d48068fd7213a061407f8093023201a4794921d0fa61f5c85d87bb10ae1b9453881650a8a1a9c52945c18bc602c4a7b43b7876e09f6123854d068a091c79787572792186402f85fb005e178c31e827d011a2ffc62a8071006e23ec10f829516be1aec9ab8501250607644d385c091f7091c1a288fb1e5e1d5c02f827d2792178c30c85fb011a315401b807126ae453c2998cb303b207e43044cb382e61404152826d074d23ee1238f2f0eae017c13e93c90bc618642fd808d18aa01c435383a709ba23ec65984c70a0217040ec4cb3848e1864b8983a698ab04ec536819b0386075a5ffc08d03912fce5c190b88777577401483ff005e5efc9b583bb028625cc5158bb7857612025d7c3ff244e598ca2084e319f12d7e12b821f250127ae88b86b90d7e02ac528499f836e0fa22fdc4e30bf617f488b80ab01d64174388807103725c1a47dc0711b7e49ac66043a786ee1ae2123c02f048e1a5447d863d005e267c123c247074e0ffc97689eb0052178c243881308222aac0aa8481057622fa4f5c24713d52aae11e824921de28aa54fd1f724690e9e1d38247848e57745558a9f0e812aae3918d08953f227c8b88bf31556315206fc3f31b521c4406f4345805e0d12520c5d7299a01d21e1c54f22f10d1654f834507862edc31e8fcf14812a7e1a2869511f623cc87843c3953e0f0c1a24a9f9fe22a7a552c0b529fa178c1fc8db0953f2a7c4ac8344953f3fc412397ad153d091eaee8246953f178c05a9739065a392477f4a6d836e04ec0eb43dd8bc60fe4a45973902765a4a1cfc52b0d710d165d78d45090e35145d7834526d6050c1fc83bb2f96593c270803705763c921a2cd45068a1db45d783f928990d161fc8baf1a8a0eecbe5839f068a00a466043bb82aa57d21a2cbaf1a8a121c5d785e3068a160c6a243459a8a052c0988345077645cc54f439f9a8a5f2c5d785e308022d7c1ee8a6d2686105c3198db322fa472435d86cf084a0e7a536c3dd08023514be58baf0bc60fe48e1917f293e29b450b8d771e2e227c8b88817068a22bc5fc86cb1a5a49645ad4a6d8bc6075c53696bd25350f766a297cb175e178c1fc873f0e7a2a9420a83dd2bea075c8ed81b719650f7638e814302aa01c4a7582c107ba2f6e45f8072954b2d7c2008baf0bc60fe478b8aa5073e44bc47d4b5f9a8a57745d7410f8116043a552c89d1016227c5af8aa5179e2ffc8c58bda96bf205c8b886cb1a5a2d7a798c11f1b153cb614f84c49e2f47843a08d098e5234226a2cbaf1a8a02d42f197391e2e476c792c32d27e53c5e5d78d45016a178c77f49a1934251aa77fc3f9065a53f422183c11b6139268ed93f29b7f525c35d82c1006d36ce723897a80bf051cafa403987f21c4cb56863b0c7200e44c98db300be522a6d9c63b0c721c4c2f1944b00721adc2854da989c658da087c0ab0666153c087497b8d761ae415f897a81bf178c27193af29a22d8c06f4d7789c64ebc6bb8e47215935166a282469afb1b1c8714d778bc6138c0da85cc9a9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d9c01d8091205603b42a493e910f641b40f18fc9014a13d483985c5038646bc1ef90688a93034c06a80cf0a4214748389073280617142a4912888771e2c3cb843b20d5088e086906b05de042c7898067020e3d9c01d8091205603b474284b120e21484b1487890f164fa443d879720da079c0f081e320ee3fec7e4822308771f9483142238216088c0d1969a8447049408580d3019e52bc093839713ee482c111911d14be170c21d4b55804a3e92593ce370ebd120e241932c8e671ccc20486d12871120e2718d40859702d42ea848309c64ebca3c86bd0e221c4c382870b05725c1c16589f705c929c60ed82ad2a450ade0dd82bd056d23460178bf48c0b205440091c506760ffc24082ad07aa069479045b7880605a224bc13f115d120e0dc856d2e0d10fe39c964a847b08f4ab6442b9002454220ac23d14810f161ff82e505ba02bc538432984622a52167c31b2ac10b2e2f1966311a21722122c3ff1e424dac08f82cb0c5a125c4828245176e00da165c4831e5d0ade1e294ce81c7038c6698de50d8e2f0436194291bb508163aa8cd482d34dac0988815100245c48e28829087e4a7a071cde920ba038c68a820523ba59248b8882902d1081610280e31a2a0adc5e0831b1bc90ade6f2820504620c4c86c420581c6345420284310c3a20a41188817253e0ab41678bc10902420a0b4c0e31a2a47b41898353055a0b2c5e083ff02d20b749e18d4b01c634542028c21100245c48e28829253e47b415682cb0d922f043508dda82d347b41898f21120e06945aa40e39bca105407185b7065205a46e7820519a60adc9f98d4b0a7a0fdc1f381bb1b7a03a406a855529521c4c38a80e5005e110c2248de90c0a1d542f482e1038a10ac2c08fb707825d9c6bc45b781c60814669841526560af49014415840a334c071841520c2376c15e8fbe840b37a410285b71af22cd46e790811906103419e90f7164e3c246d045b7840a038c2db8dbd1bca2fe485245b7a102320c206820521c2373cb6d88b3102e21a4ba685b7055a134495450e1966a081286cc907214b1b146a540e381c63792841cd4b0d8a3792840c055040941863618de4a0bb00bc61047df998e4cac18787de9fbf322c0b28b469e474ae47234eff861a43a4a754e4988de4b3ca554cf9809e18542a693ba95131714b7e433f8a520cfa4f8cc110d1e3032134cbe30d1e2f92113c269044e0d824dbc6c71511264e77f8c1a92f71c944db95368d831cfc09f83450791150604a92ca89b303dc8fd9210875f4464791427d8dd615020b6c7d10f8a04640d680838b6217fa02ad0e70c5a24141d5802f007246cc42a83af04820d2c0b68cf91fbd00e60418055068e5f14855802f26da0afc1608413075e392401c89930d72117c13e4083aa8606dc1a397c52f2e21545bd4055868e5f14017841320c2550c0d981b713e20fb41a397c520ba1d549b686b50d6e0eac1609797066626b44bd84e5006e015414284d913861b0202ad543036e4db416083472f8a06cc4d684e5006e14b415f833313fa015401783af010613224f8d05d0eaa4db416097972a860fb40db89f121020a444b492cf1aa942061a397c5005e104c830d67b075d41761f683ab0826111a1d3c3a70b91136620983ed068e136282dc155117d40be8a988149fc70584b6193cc9f9b1cbc1ba965322bd095619c84092bc1091612a8245006d3e6e2f591889e4b1c2c38996cf2d990fae4a783ea9e33088487d4f178e2e447409589f09e2301b404b851923793bde17594629de707740ec811f2e29281e3658a069de3053c1a2836986d24b046ce4da9830a061c7884d55843e00bc12b4d47ad4e18225b1ca1f0e260c924f5c3f30bae138c6d494d116c61c1c388861513d535069548c27273d33761f8862d28020af424b8c41134e253c1878cc697f318b418893af09c60ae422f966295a7052c48f930e956b01649dd8614909b13dc886884c95534cf4386874e94a7144427788b0949b00f498f49c18f6e20ec2c8851f225651ea4b0c04100f65e0c07b902e8e43351c625840919b90da696083688aff3e6c2bf818103163bda2bfcf9b1de23bca2bbcb1b156a102456944df9fc615da245c60f15f911ee15c82e288db11ac275445f8a561b9221ec5df1e490ebe08794e907560ebc245410f875628248b2810f0b71099e2eb9556821f1c7413383ab0bc2043c19682831e6210f421c8398887b5a6cb9c88130c5d043e1d582670bc2117c38e8f31086e021c0878a530775043e22f83ab04ce45942f0871d1e6210dc1518231087a110c20d802502622584390810f075617fc558813f0e822fe4864445f88be099a087c10f16f5117e1358087077510f638e80871aaa09ac798857c84cf45941d582670e7609cc8558d410d4e11ec196832b054e0b0c12b85b9003a3c5cab5968b0bbe55c49fd84ad220e4aea133d1650b720eac133845f0e3a3cc4b0a846d087a2932236c3ab06660cb41cc969b07f205542f081d9102602da133d1650b72099c135905a84cf459413385b8883b2aa454d426784d60eac20e954308260fb442c870d036e15fc26f8266883b117c196833307560fe42f081d703ba10744e0858088bf45942dc916507564184154868d054208c482e841b0e3a3cc4b0a8131004a01747e681430bc23c640878b7b047a117c2368a2a9e33) (ReplayFast.packedGroup 6 0xb0e00087130e1e034c742817b00323fba110c00101aa033c16282d10592418c834822100c2253c161416b80021c4c387871501aa3a1416282c902d508460c28fc882d70f84834400f8c26003c080d2111e25001e0f280071ece042c83a803b0c26008eb14800f8f1e1f549194007821641d408181051e2641ac815842f03ca008a000c0071e2610ec7b3902b031e042c83a8613020a41ac03380ed0f9a41c4289800f20f60bbc37781012fb2213c000803d10f63e940f081c51ff5003e0038f132056063c908810b20ea1f34838851308763d9c2fc906f00b6001c789902b031e184c082906b02d603b4742878f0f261f5442b981920f2003c108906c801f035c06980cf2c360dec93585d10c4219ac3ab876d24be170c00747cd8bf241bc0038f1308763d9c815818f021641d4082906b02d6116c9718659096641e437a98730f221ff443a88a90d2e1a64836813f068a58ca2fcc0071e2610ec7b3902b031e042c83a8613020a41ac0b5846f03aa25843c988570202294c83d907308c64b8c33784ce887710ec81545458a2241ca21dc0071e2600ec0b5810b20ea184cb14818f0f161e3c3cb87d523ae3fec2a2906f109213b4279843a8a8b001c789803b2c521e2c3cb810b253a41d2003c1031ece042c83a85f920de13dc00390712056184c084906b01da4a743cf88570a8a1bd425d90788bf3001c18bc4b520e1001e0818f67012240ac084906b02d6042c83a80ed0bf241bc00384ed09e641cc22e9735151216c47fd81e1062e50b40d68fa5022204647e4819130510c5e289806d0c261f348cf87c310ae03343e7928f062e083a003c10b20ea144c81581031ece034c95b885310a246ec3cb94711f4a2134003849f0b1a21ce7e48191004921360818f67109303b405245f9a056040c7b3810b20ea03b427b8047256e4e2442845499ff610eeb9b907283ab40ac082906b02063c4c085907520e2144c03680ed00823c3c03d86590f121e4c8e6882f10ae0754377907b255a41b40f2967324ea213483441d5821641d4815810520d6144c03680ed12f2150c839860b29323fec04981e103aa501c52f427d8a2e09f20b5c10b20ea41dc3069077087641c42a48f6720560244036810b20ea145407681e70bf230d406391bd109e05ac29f8f1309ee0424837906b0dea193626090788bf317e408590750a2a1934789810920d60bb4174906d20d221cc42988512376212435a907308aa13cca198ae909aa16447fd85b11f920f7c0e14873821641d4076853f09e6213635a90728c9b042c83a851501da05ac42984f90a7d05ae01d816a8bf3042c83a851501da17e4839845509e64ed22fcd07b0c9a41ac0848f13205601b4085907501a622342fc88ab10a64734966817b16aa3fba2fcc64d20d640ac0f381091e26042c83a851501da035c36986d5109a41bc5e0885310e614fc2fc84ed0b62503a5e0c0d32376473494c92cd1f9205ec5aac18916a92236789803b205602440859075018e1e24b14464d812201b4085907505de1bbc61a902a8a9310ec838806d20ee042c83a810520d640ac2a49073012e193483d82ef0dde30d2326d07302063c4c085907520ee2234326906e911b145402096308c9b41cc22a902b03ce0414835806d021641d428a80ed0c9a41a4a0391bb243d193602d9073020a040c789810b20ea22345e082d90c9a35525e0cf13304a418a446c10b20ea1e2441d8bc12441152681581e7020a41ac036810b20ea145407685490f26473442b94070202297a2a4d02b03ce0414835806d021641d428a80ed0a92040483d86b520d2501c5fa91bb11192fd6815810330363c4a446c10b20ea0414835810120f6040c789888d178319644eb4549a056040c789806d021641d428a80ed109e30845fa920502f63fbcb4d8ffa887741dc21d854920e62f047b38c21820a30825e0d077087615248398bc11e260424610d06b05de0ba452fca5f20f52f068158bc10f1e1f549f64bc1984240aa2a4c10b20ea14542a4885310a247343cb8bc120d604140848f6720563c4c610c03b2c512f06085907505da41b45e08f67253a41bc91a8bf9896a3c4a5e0c1031e2640acc39941902f63fbc8e58fa48a93042c83a80ed0a7e13cc2778f6720de04145e0906a8877042c83a90770a2a10ec7b38103020a41ac2a48f132056042c83a80ed031e2fd60338853109e4734063800100f5152608590750202606483d854920f110ee21d902a978360644fbc4b320f110ee048810b20ea41dc28a843b018e019c0458f128877042c83a80ed0f12213c29f84f720de12d4789803b249d088e0348fc88217041c0858f671e2610ec966878b0f2e088c83d810b1e26041c7b3810d20d627dc8d78a5e976f0b2452fc6b520d127de8398a5f13ee41c252fc7891076088c83d810b1e26019c0838f67012240ac086906b0a3250ccb9693e90b0e196483692ad20ed27de111907b0216043415485498cde275a21dc10b1e26063c8154223821a41ac177810b1e26019c0838f670076024481580ed2c521e2411190770a46079c43d422381da043408581071ece40ac111906f1e2600ecb14843b0f161e5c8e6818f00ce41ac2a48ffb03c241648d780a315d647948399069058a3e94290805d20e21adc81f8d548a931e2c3cb8789044641bc086906b05de042c7898067020e)) (q (ReplayFast.packedGroup 6 0x16340e880a50f321e543dd89c123a241dca4c8ffa83a3000c090810509fa3d9c0b6c0f12055048e96680ef25b1048600181230209042e04685b8820b003c83780ed020a01147898041024203b408280451e261e3c3ea810b03fa41dc9f6902a8217042c00180ed020a011400784cb0a4e3c4c837902b254e181c83b410b81da04140228f13001e41bc83984530006014c25b90710a3205b47b392cd09ea042c3c48587105e41dc26a852903fa521a0b6d073000612dc8388519001e41bc00080ed020a0114789804100ce025c04c81c520563fec07b9629254e07843c4907710f614a40fe816b85ce03aa082d07300063f240b584b7098641c4789858d020905ae7e4800302d6162c2c6907720e212e47899073001e41bc076805320b23d9c0e881c5034216e4a6d95c10e9d05ae7e49073001e41bc001805302d612e48389433107a21043cb912323a23fec0e2902b1ece011c078946e82d73f2483981051e250486789805300fd0416007906f0082014c82c8f67038a40ac7fd89652c51003e0018053097e12c47899071001e3f242c6810520e6042ca198f671082448c0e28120820b3c4c8388fc90b1a083c091400f8006000400784fb02d5003e001902b096241c483984bf1e26003c83b852903fa181a007c587020a4fb2001d0750422000c83b80ed2056003c022816d1f91097641d87b7093e004c0b3400f9e2641d4815800320ee003c83782a704ba3d9a153c0ff00a600ec966878b0f1e1e5c3ea80a52726475c276854884bb3c4c028d075038a3fec0f09292800741d407680031f920114789902b03ce4a4a001d07500a607c42c582a71e2601443db81672056000c12e42a7a0ea003c8378053096a41c4153902a80a3014c07d87a0801f41d4076805120ee40ac0078fc9008a4a9c789400f81fe1454306800f1ff604648e0400f838a003c7b34051a05611bc07682c31f9207f40229791098d011608e805103220112161c2c31e2605b604681e320ea03b4029802f2e2a047c94b816d1ff50b0e83a861301fe014cbc189e90f1d0a9e07f861113821f3c79442638c92418a110c33923624542107c0530a0613ec7b3810b20e504168ce943281db03b483a810504c641bc99b822120e2131c10782238b1a088c0c88fc88443014c25d8f132f061e4c42b821114a641ccb8991070cde13b483d85171161083e131906f020a03b483a857100a6083c83884bb1e260884bc1420f84c641bc07690750ae2014c934820f1081098e08280ed20ea014c2bc84b320e240ac99e861304462bf2110c78f041f20cc10885a8820b052c83c80ed20ea014c1078221091a098c25a810504222c4c4ac8b18820b444c08282031fc9098e076907500a641c41118adf15fa14f458142238b0e163483b91ad1f91088683a805320de4cdc262910720e613bc57182118c2640aa107d07901da41d40298813090e3564386906f099e1d3c0179227041e418c147906b0dea49fc815420f8c8e4b1c20e41d583aa5df459041d58d22262a076c14b01da4cdc082417589723c4a091c00102d5041602985ff020903b60768001024605ae2928554824703b400084b120e215c4839812320ee14a42aa412388aa014c649902a824347447fd410ba47a4b32076c14b2056121c2ef80531d0a41bcb6b8935266e1c3438881231e6205d47e480ed1e26014426184b913a641e43a790710d1216345809249160903b62768571008258a43c4878b0f6e1f6423980131122162c076410595f641da029c053205503b62ff907681572544153405380a6084203bc4f71231014e0bd969b00a6062c7d2405382f60474c148e8502f6063c789802f023a5c54029907120ee2b3c03b84bf098241d483c86190c22161c0ba8d832e3604fcabb8dd680ef04740bd818f1e2600bcb8a85e1239605d468b857a80a7178425a857b1e625732022c02f02b5000621d80011ecd003e27b91e72539001e03690708003042c83a800720ee00040768103020a3c4c835902b00ce1844007812720da110c21782ed270e1f3c13186191369003e0859075000e41dc8158611020603b47e48fef1e521f4c8e68100800f001c83780012056014c085907501da003c084810320d63d9c27b929d0f361e7c3ea8857248641ec1d7906d085e184c107400f801e3fec003906f000240ac029810b20ea03b478982c312c2010496e87890f1e01e47b387c30faa0414106906b0c1610bc894906d0b62049c0d6801982323f22007c00720de000481580530e261c3c38a810b20ea03b406a8e85001e3c4c161806712c24b748e68f67020a075405480ab20d60f84a01906920e61444a03400f800e41bc000902b00a61c4c387810b20ea03b40698e850212040c8358f67008e13dc94e816b0f361e743cf87d50ffa215c921907b075e41b421782ed041e082c191817b0a760064111877e800f003c0038f1302063d9c000902b00a6042c83a92970fae215c03b804508b61174838907309e64ada03bc10b20ea003c815800100a64a5c3e887970c26001c78981031ece042483580ed255e029411084f308ba41ca029c1e503c641b40938fc8808b040c7b380010e1e1c540678e85008a010c8318fa50242014a007d02b00021c4c38780d31d0a05ec0c280191f91001e815810b20ea01dc16180071f92078c00740078002049c83680072055) (q (ReplayFast.packedGroup 6 0x12e478980f9015641aa00cd073013e000c7d28f13007a019c0298001014a41d4306851500f65f643c4878f0f2620ec3db88471066215c918853f1f9213b4093812320de15d491785a920e2441cb8985b11376133c32c866f01ea41ec07582e70dbe17cc00c89f310f5049e437883b0a2a183483980530a5a14c4838907b0b0e1baca5a86630da2231c2d686d30e8217d422b9205228d048e05290750c1a3c4c28a805300063e9401e807b0f26215c29f84ed281e16c4789907500063e94029803d00f61e243db92311f9203d43c9885710de20ec30685152fb2048c83884cd0b0e1a3446384a50bee17d422c81f3116d048e09389f681eb000c7d281f501e9029678980010a4a02942aa80031f4a00f402984ed09fa048c7b340a58a9a182c0018fa51e2600f4029807b0f121e3c41d87b710de20cc9188fc9014a41bc2ba922f0b5e41c488384b70b6241e409f937701eb3fec6c3902a814b182c78986030b62179404f80031f4a00f40298001097a41e4258907120a6161ca0d85f720f607cc92d906c80ef004c0b680031f4a010c02981230d9a2262009d07500063e94021805300260abc7894013802612d483a84f920ea41c407a80031f4a010c052879f10ae4adc8154013a0ea41bc02980031f4a4a743cc87b101ea15d4943801300ed0abe27c8122854f5c240e14211800650647d2412180063e9408a805304224a1c0908f1284bb00044fe852500063e943e3925104ba41ac4878301079909760018fa5022a07843e381ad0b62014c07e820d0c161494307860120ed088e0298303061e41ac0e8906c8423000c7d281e11dda41d407b8aeb20de180c2d88d86841f07840018fa5022a3f241078f1301ee4a8457587c720de06b42d88602841f000c7e48fa5022a014c25f906f250e1eb43db942503d312e483841d181fa49020c8c0031f4a045428f80530b0e21c42d8860320de040691795c7250d006600c84b5003241d478980fb00063e9401e860b00a60004259807b20f21e3c3c997b30faa215c08081270a1e145c0758bed20f5049ebd980010a866064375906b07b241ea080c60b0c3203b602981fd01da3f22028d783242a294a00cd06f20ea182c0298051003241bc0018fa50aea014c25d90790ea22bdc96795fb15e1014678997830f26133c42b8a5328fa41ca00cc4bb26ad003e02096288007000c0078f67024e014c028906f003241d481581c51ff6078430580ff041a1f4c8e697831e261f5c42b91bb0f9e18640c8810120e2088c93441018202441c29f84ef20e50646029805120de006483a800f1ece40ac0e28ffb03c2000c30580ff041a1f4c8e697831e261f443e285b1266e5cec0228fc88203145c288907b020241ca093c05300a241bc00c9075001e3d9c81581c51ff60784001860b01fe08343e991cd2f063c4c3eb88570f9e13b430c92f10a7e145c83d8101a2321ad483692c520d10066028906f001e3d9c81581c51ff60784001860b00a60064789804101ee4a4200cc4b9000641c42a6805120de1144036800f1ece40ac0e28ffb03c2024c0e780570006014c0008e85016e040416d93a50c2a418c8349077009a085c9178c93107a15c43ba80450031040630580531d0a41ac07e820d0fa646ec917812680a3003c7b3902b038a3fec0f0800300a212c4080816d897e3c4a080c60b00a603dc10687d30faa4734080920d20c5040691285031d0a19b416c8ab520d641a4829927a80a3003c7b3902b038a3fec0f080030c16014c83a80ff041a1f4c8e6810120ea014483885132056000c305805301fe18640ba8fc9032246b2028cbf9001e3d9c028902a820b13b428085450a7d003e001860b001e41bc0828f13205605b483a80ef00a64b34153878f20ee1f54a1e416d82da3fec81581051e26000c04d80ef0c16014c00092cd0f161e3c3cb87d5041a4fb40f2907720da14a450688d520d246bc835416da056041478980030c16014c8eb87d3239a4b32082d02b02da41d4001800f20de041405085dd0c16014c30c86210eae07640fc84b520e2144c439817583c63ca42c6825d0f9d05b60078121897e41ba082c0f5008f12fc83a400f82da11bc00185dd1d0a003c7e48047020a3c4c0228191269e3cc42bd41059ff6000c3058053259a1e3c3ea91d72055011e0078fc900063a140e3902b020a41c4228804709ee41d40908f13254e049e30a907682430644b4d4047808e014c09189191e2615c40224105a056026c0078fc9023a011c001860b00a60004742810509da02943cd87d5041a079c0f2907720da14cc9bb91cb024e0e5c3f481472bae119415789e2820b40ac02380030c16014c08280a50f2a1e6c41787d5041a03240f3907728066124839410589ee13d483a817520e5003e007858d20e2011c001860b00a6048427681048243000c023860b00a60484082c0a5020a1e6a090c15d08de014c27b84f520ea41cc25c91071e26068425b933711321b1c724400f800628240238053024221043cd800f253a0294838907509da13d483991070b6205d47fd81e9070505d6a01907720564a9c0ba41218006182c02981058faa03b6794902a801f1144023860b00a6514424f943320ea0324290907320f640ac95782c524c62edc835400380a603b4001800f20de041409084ed09fa3d9c02381231e2612e402290711f92) (ReplayFast.packedGroup 6 0x3d9c3098ffb05ae41d4575922520dd0026023907b008641b483b800720e6000c7d280010156002403b82ed05e641ac528828f03f2418c7fd811501360a7425f907920de191c2298e0b08ee20e43da409b80063e9483b804720f60004021906d0156002403b82f314a207e47fd811503fa3f240f2805320ea184c5778175062e41ba004c00720e6000c7d2800900da41c405f9075096a41bc2ba84ef013502fe03681e8815741dc29b80031f4a014c74280ff01e203f483a8f6720d60264094829d03fa41e4147819d097e33e4831865720de4edc32384110aea2bc203bc04720f6010c83681e5000e41cc04b87a30f2e21ec3e780131ece46f441a805303a24a5c8359075053a12fc83c807720dd004e0f280031f4a014c009926103a2082c162906b085a498a027c067009d011e021906d05f607940039073012e000c7d280471e26019c01e80f7009f4604b144047809e41bc021906d05f612d4838806d008e07940039073012e014c942404f808641b417d81e5000e41cc04b80031f4a15d40288f13009e00240369071013613bc052c4b920e9026e003907308a6000c7d2804b00a611cc41b87b30271013e0039073012e010c83681e505f60144789804f01fe03c407e90751ece41ac14e907900ee20c441d97e503d101de003907308a6000c7d28575009611dc239864709da2544831404f800e41cc04b81e505f60144789845300063e942ba804b00a646f43d193230f6220d48d487cf08e613b427a8f67009e18bc16281d1250e41ac00893a5246e41a2028c06701ee46040074043a0ee001c83980031f4a00040ff80430a522404834805120de012c2ba845300ee3c4c0d1806701ee003c3c4878b239a20bc3ec847309ea3d9c04c88dd20f61504a6e81e103c616c47fd8fc9038604943f492d680ef000c7d2805120de15d483b800720e6014c000807720f6446446e8f67013613d484281151ff501de001805120ee07fc00080430a52240403b88d5013602640e94077898641ac83482f520de41e437681e92fca196caaf4051808605b40018fa5007a41dc021962900a201dc7b340518f1646343c491d3239a03dc0018fa5007a019c0ff80010a522404834840100a6026491288dd067e2354162907b05ce41ac91b854105664dec00881e1026d010e83b800720e6000c7d28053000241d400980ff0c263d9c04c88dd20f6010c789803d00a258a4bec906f0f121e4c377805b23a6215c8358105016e4e944a882c520d2418c10b92368087004c7b3907501fe41dc003907300063e940219071014a41bc27780c70155029683a800120ee004c7b3809911ba41ec07f804320e2001c8398455014a1932055c4ef1621029637593792376214c94740438002026446e907b03fe001c839853301d60c0483586ef185a010a00cc63f0bfd001e00c80a5000e010e25a906e800f0294231852d000e3fec055907703da000c7d2811500863d9c02992870f5a1f0c0d685b109d613f483a8aef20550296055907720e2161c829801900063e940038ffb022a010c7b38053020241bc28084bf20ea183443884c10b6241e49de90c30d0e18646c74019815641dc0038ffb00863d9c26880010032048483a852509fa0294838978b032102ae0018fa500863d9c055850120de15d402584fd20ea13b40038ffb022a014c94387b50f6620e43c784792f063c4c05f82970c8641e205fc00300863d9c055850120de3e940038ffb022a13b40299287009615d43da883904c611e2055c0ab20de40ac0018fa5000e3fec08a8053250e1ec40f08aef20ea048c0fe820e8157001c0218f67000600049e084ff0fdd001e055907500863d9c00390770a5e1714a08906f00063e942ba804b017e3f248158613287d02fe003907703f2171429780431ece027c0018001024a070c05f93012d0a1fa460140bf80863d9c00390772056072c2e281c3024a14bca08906f03f2000404f80eb015641d402780bf09da049c15f8cc111ba52ca093c0031f4a15d4025844f08c611cc83880c7906a214c95b40bf80863d9c027800720ee17140e1812503f2027c31787ff1045001e055907500863d9c26880031f4a014c30681212056079c05f80ff041a1f4c3e787d70f76218442b92311f9207d409280c720de1404455816b0a5a001c093416b813e00040be80ea818f03fc306805303ce08343eb88570fa621843d887cf013e13440018fa50002382c45580090016049c0b580c682433c4c07d8018815704842e38e850002010c7b380ab2cf200044fe81211d0a00040218f67015641dc27e809f09a2533481581e7017e05f478980f7003105f6173804f0c5e00dc16282b9042651e483482b12b0e088a05fc60f00063e94029844f08ba118c83790710aea161c05f41219d0a00040218f67015641dc27e852500063e940299411220e13ac8379071089e528481540ab89fa17140fc8a890066008431c81cb21ea02dc998861523a9010e0018fa500020284021902b01e202ac009907702423fec2e281f90c0627f4837857504ba3f240be860b293109762e282a703860fcc987915a824340ac055907700063e94009811503c2083c0fe81230f62382c090906f0fa2180c3e2927682471f4c12e40ab89a202ac02980f103ce183c009820d097e1f4c83791bb245e07a2055cf1301de0062052c4fd096e)))) (q (q (ReplayFast.packedGroup 6 0x2d8c96186bc8b5f15a42b285670a82018c01b41eb868a07ac0b2938283d71b242fa85af0ba20fcc0f581650d962de469486350b3a2b8a2fac6c90b5e17441f981eb02ca1b2c2cc85f48ba31b242d781650d96174469489cd0beb2dd431a85a515bd17460b285af0d961b0c5bf8ca3189a34f44f08635150e2b9a2d7c6c902ca32ca2d6c3ff0bae0f144b48a408b531a5424b457986821f7a2a4c63d02ca2dea2a2c16b102a1102242c48504c5145e0aa8143038a145c2a1d1fd05c900ae016802b0a2d150601a853b8c7614ea29fc09d0a3914ee15d851c8a3f050c01b451d8d764d6c35f451b85b21afa28bd2ed006d13ce6d484f28a2b427c858842f2085144eacf9359283a416a288ce2f0ebd13fe7a4858d1f1113e635489d889ef14cc97186a3112913d67e0818f1e0113ce782818f1f8913be8c58247101913560b5902f0881134e035972e89831b143648c7a89772cc4599840d168500260049088894b1b146a6449f8d8e2cda24bc02f0705121640a821088f300bc13141e983ae24e460240a588ee04c401780a5026a11e40f4892488f311e4242934d0d26365a242c59d08ed11e609f81650d2a1a446a4435d86ba1a5423c8c8086bb12141ae81611b2d1216348869306ba11e60b0934c83d310440f48db92ef205943498d6e88ef07545928b1d0d2a038a239d1dd0421114e0178ef2888706dc6208071134e4b0c35d43c9805e0f22220c4430882114c56344658df6116609f874086531ca48a088a12a920ca43a04453848a2a2c3638ac888872afc3628ac888831b0c564443b890a25ca20ec40d2b5d0f862ee91aa87b314dc00c43cd8e5256da107c769041d07460f281d081330ffc04c439787e629b21c6c63b16b90d2e1a587a681bf27ac06f4223af92088a1c1c0ed18490056370801486631384aa243239702260a0a4c63302910bce3949561081208c41794317807e238477b43018d5655bc1d987390e3618b44829305265a4b3c09b8441103e350422e8f3285eb08c48d942f3952a1e0a173c13f23c10b0e2028168856731cc6e884091a09098e1318c10854f1c94a62426385860acc6098263068a303487382a684c70acc131805518190ace1598c0f054e098c1328c0c85670acc4f882db18264c1415342db8d263042159c65917c20a9c1628945182a1cac16d8c1317aa227c44e88a7102e43cc405882d05662f34a8c94d90d9e1b5c2f282e7042259f48f690eb2dda079c10cc0fd04310b9e15382bd28023f649988c0d06ca1c440b2935d0d650ace608865905b6304c5ea889d21e60aca16dcc1105870a9c361930518190ace60a93a3054e10046a98bd6855f0fc466342a796761b1c608428f88fe24a2131c6c3182109763ab875514e908461088cc50d8a1b1c64f824516b5088e2ef86308423330c3618cc4841f1dac0a9420b9bd6101468c41ed8ba24e2a0f4c13f2ef106ae3568d58833b53f43b74191aeda05aa0bec48d125105ae0b5817d153905aebc98aa302d62a9a0bec6c5154d05d62ea856511de0714b83416d80720d120b5c245136d04deb4c8650824f1caca1c4123a172405484a90a703563dfa090d0c3157104163af870907c5040678195cd291103fe78192da81eb391c4c740f1897e2aea076cc0101da16545fb40ed81da2a3c07890e7183103c65c780edabba4532064cb3f1831031e123889e817f1b1c3618b8b0d861b1c2ca8b98817b178c1ff80b514e21202056c72510fe199a055c13f23c2229c4169531025d008601a802104ad029660b8992813703e41984099815e0b8203bd1b923b9014678e88cb20ad013e6b48051009e2e2436193051acd01466b58051013201dc6b34099809e439c5c4407782ca1b246904053880a04ba028cd6b00a2339c6b6813f00a632ac8f18405092e079c09791e1114e20b421886e913de013c29189f30719014e0278b89027e27d415e8d531ada10048f0812f114e1b3c41694010d7a10c46b383130d9251ac69080ad175d01466b486c300aa359a027c6c71ad1012e204943880875a54b9395cd0b95008e6ab8aff0b423632009d44920bd002629a852b0989001eba390b880070354181979c800340ac004800120ea184407f800720e6146c0018fa5002641bc025845309de14fc429883525e9004e01190710002002483a861103ce000c7d284b500263c4a011c001001241d40f3800720e6014c22a8587118e21043ea92968003001c8398097004641bc004851b03ce00040288f1300063e942ba845300a612e464990708003002402780011e2612e403b4001809e0b9c0048043000201de2c390708003000c7d280010a4e48c4bd98fc901d6001c83981f5297603d2027c0bd009e3c4c0018fa5004641bc025800900a601ec3c788330c1e4e12027c00720e6008c83784530012000c7d280530972528483840478c160832021d1230f1e0842011c00903ce000c7d2860f02da004e01e80228013001c83980090a3214448389075002612c48374013a0ee001c83980090a3a41ec0018fa500263c4c01e96290f1e1f543c587d90192143c000857508a611cc27a84d31ece361c04c8ffb03f2088c0754013800e41cc004851920e214440524009808e41ec021906d03ca41dc0039073012e000c7d2800100123c4c01e80f72c52013c3c5878f05da0bcc3cb87d520d6294400980ed03f2) (q (ReplayFast.packedGroup 6 0xb2c8f982e08597024405d80951eee08147b9815700ea0ae47b64027840a055c03a80bb01221ad401387390e6e108c42d971321d2090c0e781c3071d009e0ab80750d6a1c64013935304864dfca4d92ee848708140ab80750176024c0488f5b1ebe0ae47aa4027840a055c35a80bb07fe023c049809128f21adc16585e3292e5aec1988f5b1ebe076c7aa87610262009c12143318bc60ffc38c949728f2055c03a80bb011e070c0d8948b07fa00dc09890cd00c6051c121833109ca2004b8d8545049a168467d438f86fa0cba165c20502ae01d405d87190122441c275846d00660b2c0e19693065e052427f837d8292024415c8f8b0b223d2a197c0911f0a3e047a28591142628b42f48a0e859708140ab80750176024c0488f5b1ebe0ae47aa837d1ea50ae63b0814914ae179c521420580ea17fa0dcc3b31ef9055e05d8157011e0af4a468f352455055e047946b057a48ac0d98d4280eb0adc2eb80bb07fe023c03a8245040a4a342b283c52a5606e401b854306260774098815704860ae44d186c313390ae6300826312663e6c49f4243934a18044ad4205805e01d405d83ff011e025c048809509c617541658a631ee20c2422f9265076d06d610289be80eb175c05d83ff0126024404a81b500ea3d3cb5d8f55040a1b143334205950a10144d141b5882a26fa03ac07515f2035c2eb81b9040a02ec04781b52c9a13a4121825305760cbc2d6425387fe0b8c12981dc8487593427485d707fe1c640ee81471482150c15d94792212182417141b587fe02ec0da903b0bae023c04b8091012a171c7b88f831f1e0aec52481490572090c53e42b9812e02442c58f46829326bc5168405132901d605d81b5011e025c048809500ea1c442e185c71ee23e3c50e86b905723e1c791845f1f1a0524b4d8f471ec6164490441498122025c1e38f7c80eb023c05d85d702920ffc03a8243828e07720a4c1b9036a0ffc0a48243006e150c15d94792d3e3c8ca754243837205240da803515822e5a03ac1b9036a08142eb80bb07fe023c20c81dd08a611ec9c7896904a6090c03a838f09d20f6223dc08f012e024423d80eb260a139c7a38f631dde060c36e4253a71e0d8c12942058bae02ec1ff808f0aca4cf41e281b503721474b2684e909ce0814aed8516840b147438c85d722060ffc1e281b901aa08142b2964d09d2175c1ff871902aa01d40a482bb05c653ac304c7371471145e1ff80eb03ba055428b81492d3d14761ff83c5037215942eb9499003214dca3c81dd02aa0e3a1e2c5d703b10cc60498097012a26d45198211009e545c89f40bb817602d419883c50a3a18443178093012e02543628609135118461ff80bb06620f1405480af016a1844317c6c513a118460478093012a287c5b182bd069e292ca59900307ce23747f9861120090f160498097149e26fc5428a3d0c5e16ec2f4886d117253644bf8347143d0cc605d8331016a175c31c83c5150a26fc0498095056e268c89f881d11763cac51243c5816a024c04a82b7082a195c335900320320b6416b83072d820f12335c093012a14f44f3898d227e207445d8f2b1395195e05a86570a7a199e4f384051319195e1ff87190126025c04a901d20060b5c35a942f2012409437690110e8e408a31cca4b151a5a92318c02f1265105636289a8866302d420a40bb81760cc40da81b9015202bc0a486b90d7e0aec5288a40866302d40498097012a0cc420a862f0d8a26a44f38609931a18244e7462f8126025c04a89bf150a268c51e8609903644fa272c093012a471427289b1148644fc4cb44e5a38a219c0498097012a16ec2de9355134910564e886c5149d0cc605d80af036e03d60a4832481770cc4a4c80af082a139419882d90d4202d405d80f50a3b2a1436289e681eb024c07a89b9133a28d450c8405272d03d688382d914961c6407a885b0e6e18cc4d58f172ac503d63958093012a182436485eb1352599c4c640bb816a15040e281cd015202bc04781b3036e03d441180bb2f4a29646a9851d13721b244d4451d8a3a2a143618a6e8a3b147429dc6c90d86277a28ec09312ea27e49e58a3489cb0cc416c86a1016a537a198c0b5011e3cfc234833129bd11a605480af016a0adc0d981b7057a524c07a854102923ce2198c08f0c5e3cfca4c8a4b015202bc05a8095066218c49ba91f30a76290488381c309d6147407485310c663c94357885b04ee421c16f90310c22426a198c0330c7212a427484e508d243d432b86b5095218e43578bb90661195e0728719296653ac39b8c3d0d4a4a9229dc0a9016a14eca3c81b509ce3c8c8844631839a02bc1ff871905760b5c35b803721f204ac38b87430e721cdc3a296c88c5f073438c9102824b5b84092460994321b0c51241cf9ed23e643328f88824b58748bd85dd0ed2585c32b854b0c36073c0e381f9024a18c426187490c121c2c2e290ac824b04943a641cf8bba1da430d83f322f6198c0e7862f13fe007431881fd0e9918c60cd857f0c61198e42d8093012202547a7839121fe1ad47a68f5f0cca19747ab84b71eb9195e2ee97188c9b128c4974649922e1b1c53045d18ba223c2321c8f70c7f1b1c4d1463191821b1c4734601917a532a2fcd1150beb17d453486c314fd17d653f85f5048a1b144f245f5924e1b1c53f45d18d8e25521dcc2bd0772) (ReplayFast.packedGroup 6 0x25c0e6875f04ba0ecc8599045085e4282081c093012e043400e8719004e0d1c39c846b036a01d405880738d6e15bcab3401d8362009c05882bf068e1ce403a801507e61c640478093012e024400e8033036e33042ff841f00e61c4408183b5201e3d4c80986b50596405c80881730d061bbc80341038bfe06dc0478093012e56843aa85e3038611b40758f9f0722407c0818afb1e0e06247fa41c3836e007406b940d03a501ce00e808f07e600cc66081b7068e1ce438c8093012e559c039834b0d6e1e0480741b5804e02c416083470e721c6404781b512e600cc5ed41b5836a06c402d959e836b009c2f081b101621ce41f981db07be0ecc42c848f2af906c60d883b30126025c048900f038a3df20d8c02701620b041a3873900ea1c64047846b0d6e559cb28905b0add02c6013801500ea00bc1d9834707e60fa40db87390e32025c0488095211e3dac2359213212606c483281b50162016c61d84a706fa291c488823704c506d604a8719068e1ce404b908f08d6023c1c680368363025404b908f01223dac02c82cb06fa295c51985ef1425038609a804e80eb009c00a80df00ea23f4362892080eb1b1c36689de804f02ec03a8027002a03841d98093012e0254807908f2a4e42cc20281b481c301d439c8027002a025c04a821101c210041d9908f21fe41141cd842f04565a74850410d8766403a070c093012e043480783b501c23fd2086c097012a0434a9383b3211d043604b90b3076a4144070c207088101d60138015012e024404a842300ea043447b89a512ba102484b8f8313460c6c85482fd01c1043600a81cb002a009c03a8423012e0254202810d212d0526363897e821b024c04a913f103a22ec08689711e5625aa086c093012a44fc40e88bb2a321b3c08689112af62422086c6c70d9608b46138a6080eb024c4c489c5136a257c8ec881d11764b544d740278126009c2f281c300ea04344c4895f23b247ac968410d804e17940e1807508465264049810d04222574204973f201a081c1e388c8821b005404980952cce1cbc0e7897080eb009c2f28015017601d40d840bb802a052203ac01502ae070c00a807521fe009ca4c85e5012602ec41481cf13460c6c2188435080223241da843f200e08acb4e40bb8126025440b86c7227e268a03ac0272932024c04a8075138a269405d8423130e100c7ff4075804e52640498095021a01d44c48093012a108c4af840d1ffd043601394990126025408680bb084625742048ffe821b179404980952cce1014395872f0e5a3ffc21181ff084e0c2c7fe8ff9070a4fc47dc4027802a055c04a810d004e40d400a8205138a06d4103909911da090c2114205812a04340139035040a262410388c90486108c4ae84092131090e1da9092840b009c04a810d01260814396966704860ecc8494243812a090a102c205135d090e211895f081a4262102c015004e073e04a80932cce101439581cf10b506c6049809511f223dc49596670e5a2422013c0150396009c48885e91216248436284e311f9009e31f801502ae00540d8885b004e072c2f48015039e26c44df84e30829073e049809507a6205c414967d0862081c9328242804f043400a8095038608140ab8027039e292c1d9837d99364242013c205004e073a102c409081a26220e7c95f080a2572013c091012a009a0e1c015039506c600a81b102ae070c0e5c92b0d8e2a120e1c093012a17ac395899529c226ba0dac92b0d8e06d20d8c01502ae06c4102410d821a549c00a86b50d6e070c0e7815706fa05cc0e59597036a1de43f5861321c9072e0e58719039a1d7c3a390490c2643121bec6b50386073c086952701223e147cc8f95036a1bac3578f96839f070c35b86b5021a292c0488f992a4e3e1400a90ff036a0e547bc86ed1f2e024419884b7039e216a198c73729f506c636881b0865f5c4c09042439182233418d88e6838700540ab8205036217ac363890883631b1c495410d83621ad40d880150126024404a86b7021a3d6c8138a4b204205cc80586ef150a26fc4d196670e5a2892086c1b1002a43fc0e1824305fa043419a42cb89fa27fa121c2431496003406280c3012602447a68f5f1eba3d4415cd2ab0cba4aca121c01514961a8c33141c38126070c121860f1fed090e00a8156838706c435b801502ae070c102ca850bd628920e1c53d0d8e23f449593af0bd2242a0d8c093012a401491580151496400c306815792221b1c527414991f21b1c4df40bb812a024c03ac3b31ff9009e1d98f6a802b005405d80270722024404b80951ee2055c03a8f83252a283203ac097004e024405d81491f2601d40ab820505723e3a0a4c0bb0122025c0138157072236ec7c1807503863d1c1028f8f0b16052200ac07502ae02ec01383910386081404b80911f1e03a4a9281b11f06178c00a850908be149c1be41b18122025c074839103863d1c7c795251f0606c429a838f1f0d06c604b80911f1e3e4c9b3876114de1b244f34027840a055c03a80bb0e32024401380e901ce14c429684270596090c0e1937f29361adc38b87390e6e0cbc42d90e906fa073a013c20502ae01d405d8027059648ac0488095011e36ec7b683c509024fcc6a181b106610f1604a80912456070c7a18f73220e3dbc1c7c59102910cc62708a2a859702ec915815707fe))) (q (ReplayFast.packedGroup 6 0x25c04a90010d7e047c03842fd811e140425382cb015a147a165c2fd002909d619c86fd0bbe0054047946d04ea0b2c2808a59015a0bf60b289748597025c04a906706aa3eaa13ac091012a3d941aa8004815b005409f808f006218dc31d82751b7e096442d86cf0159055e0a4807522e2023c1ac813128da055c45f838d002a0594324415780ea45c41ac81312535052600e88a7105a45c404782bd02923104664823115420d6a0a4c01d085a0adc00e8075114e20b48b881490462326438a83370e260d644e48fd0829345c4a14886906ae1bfc29d81038126025c2de8a3480eb205c0a4815700ea271c081899101a20b2ca1489f88207532c08142cb80ea05244e38157114e20b44f6810310d245c40498097059608c4a8e835680eb05240ab88a7105a21a400a8093012e024404a932700ea0bf419e82a7146a00bc0dc82bd02ca04fc05a93f31eea0a6c7b542a784620df401782a686fb0344271881722e221f400a835306ae088c0b286fd2c9e04fc672433d812e024c4349327102e0074216833c8697532c15b898c85fb025c0498869264e205c00e842d05fa0cf64e782b7131a532c017893685fb025c0498869264e0afc51a82cb005e06d2165c015003a0d4c0dc8ca902c90afe40b8015012e024427180d1005e088c0b280b5120e04fc7c8829b1ef90a9e00a894b051f1b0c076407582ae205c122802f0c7a24dca65807482af04948d9825d02ae090636389df0482094404b809310d24c9c316808f147a138c5249637152d097648186c71405049632481250c921b2c0abc8fd0362025c0498869264e242c40b94cb01be23da0a4c6c90292055c12e91b304cf1b3448b425d812e024c4349327102e45c411886cd121600bc47894cb06b6365447b4243803a10b48d98a35056e00bc111415782ae00bc40b801d012602544a59429039724c489f895a82af052404b809310d24c9c40b801d085a0d4ca6586c502ae28d415b822282af50a44d14149902e27e43668903005e24eca65942913210496365890280e7007421682bd1fb20adc092401d839600540ab801d00e629841a282e7150901ce0e5801502ae01cc51e814923c22a120a4c02f12aa00540498097027e2a545cf897f0462092c49095490d9a20044ef886709260522116c02f1295072e00a801d02ae072c22c8345045a090c36389171f9e291c2cc8a188487005446f859d143108b600a81cb02ae1d045c6869310b6544c11686c5139508b60e58157002a116400e859d0b3216544698ac5009d072e00a8723039602ea0edc02f125d072e00a87230e52261c0e5801d002a1c8c01c89a48397024c04a95030462072c36180150e4629ba0e5c0150e4a072a0e7c093012e16f44b64073802a00740ed834500e60fb40e78a610e362abc52785991449073e00a8157039e0a9c42d41cf802a00740ed8345039e28642ce859911be2b1452341cf803a01cc1f6871b155e53e4120808f04a229241f6828f10aa27740e0841704cd01ce00a801d03b60d140178073129624bc498895b002a1cfc1c181cf103a22eca2f841d10b61b3c1328fad151d01ce00a801d03b60d14017815700e5081636388f480e700540498095040a216c60587410d2629844d180732365081600a820523c21a341168223133a25d440c881d067a103440788bb07162862116c093012a0994a7c84830462540c45142058126025453789a500e653e20edc02f02ae007400a8093012a04fc173895b150a1d04392885b21562694a81823129f21b0c00a815705ce29ba0abc01d113e205c0ab81db040908ae4ba95491295088ea6a894a837321a440b8093012e06d411194cb0371088e43488171322532c0da4205802a1cfc530816d1346532c24b41db805e227c8b8805512aa25fc0e9c2f52a91072ea7c885a83734c9c4cb41b58126025c0da4157803a055c44f81b9002a0d1444e90f3102e023c0e5897514de1ca40e7899d057a073420089a1016a1b144ea41cd8eca4e8c0e641cf812602541eb41cd8d9e5d8442d41cba1ce06e20e1c98d044626420dcc015068a1b1c48b88f52366227c43491710126025c11881b912164c9c48186c511fa070c3b6892b0b7624420e1c5df1236552447841b983721b1447e41b98c5a3eb4188830901be4e7a0dac93b264e25020abc01d0d86227c02a8817005e252ca658039133900764df81b902ae26fc00a81c3113a43cc4e281b51aa6100409793a3003906d60e1889f102e06d20e1c01502ae0b9c4e241578c6226fc0ab81b98d8e23e20abc35312be00544df808f037226e4194881902ae337420a41b9802a257c39489bf0126025c34a8741113e205c4348157056e26c42de855f135d06d60178156836300bc47841579266532c4c44149a64e280a092c3650d65040e017893a817700bc4ad40b18d9225d203ac98d28522752039c2312a05005600a85f4803b32ec42d40158bf2049400a801d005e01d405d80b1146625b44a08a4300e60ce41e388d91e12283a00ac01d00ea02ec00a8103121625b4521958110b628f4086c31b0e65040e00e80bb016300540ab81030162072a081c14911e902c62048093012e16ec89696da80e725b42048a42804f04d412a401d80ea009c38c8739068e02c40da801d020611ac0394103812e02440dc80b1004e040c1ef81b1057e02ec00a83f30e32) (q (ReplayFast.packedGroup 6 0x544c36686c5115a16545ce4275827e478422c87271b4e19dc09f91e108b21c943938da31b4e544c97040858bba02144e183888017002c26940178016005a133c00b0fc5097600588628487002c3be42418016486a116c00b0b0908ae00595be8447002c98e4205801652120edc00b2809073e00593aa839b002c41f41cb80161dc20e1c00b0f55033600580cc8373002c43d41b580161ea20d8c00b0eed05d6005918282cf002c88d4157801646120a4c53706f504963658ef4821f1a7c315953d2b1a18ac38d873b095619fc9038905242d040e77d88ea818b1c4c387829715e9030ea528d1a81830d941bd40bd8d521224327870b0e9d02ee5d486cb1b6902e696995aa81631b0c5d240ad8d8e2eaa04bc6c3012b1b1c5d240939b861b1c5d690e70d61024604882cd05a23a52048ce6d059239ba047c7530eb611249364075992e0d8c9454073805e043a023c04703d5015e2948ac28097319c6cd401daf2a0074590400d801a2cba00ec675048a0d7a00ac131017900365959307002a0034220401586be1014595802f02d605a4339400d96561b1ca148a9a80170054025889f00e6002c047807521ce24aa005c015003a0034025889f0e521d040478a95046201d4005805711661024a8c86cf0dda500478f81b0811f01d40058015003a0034025889f0e521d04349885b0d2a015c4598917131e5534537400d8016015c00689752852081203ac6c700150036005804b113e00549fe8986801725fc02588b3113e20a44068015003a10b439f800b018a03043948741150a1024a8c94d90d9e179400686590cba01d4ad58373173e4d9c7e5858b21d200041e4817b02ce1f0443c93ef0c1e17dc04785b10c061862047c015005e0b6a006c04b003a20a4406800d0016031406080c30db6222c3dd87e104c20dcc2c5814502cd01d600a804b113e1ca43a0880d2a6e1974ad5822c80af015c4d280bb012a00744c390eb1032450400a87870096227c3948741101a5bb405c800d018601d4a9b86952a9644c203ac095002a00744c390eb10320ca453740578096227c00a805723c201d40498095003a005439194e1009620a48f686ed12fd01d60498095003a005439194e10096227c406800d018a030cb7687870572478202bc04b113e005400e895d23c222cca8c88292c561bb44d1404b805e015c00a804b00e70b9c22c87271459012e03a8231024a023c442949302ae00742168091056e02bc0da801d085a0adc2a0831307e20af403986cf06060d843898325125a259c0258a0a8123007421680b2811f205c00e80930122023c3268930811f024403a823102ae049402b881722e2005404794cb1322257439491510e8204c454a822302ca16bcb0a409180ae205c00a82e708b21c9c49f94cb134901d602b8015020601d409281750122258ca1480b0812345c4aa4812510d202b203ac097024a00540a48175285201d40b289f880eb05240ba8125057a45c400e842d002a1cfc0488095285202d403a8ad307923daa0dac869002a1be439481ce82eb015c8b8801505ce1164876895a8293015c00a81038206205c8b8801d01260522081c10308b1025e092801d085a025c15b815702ea205c0da82230d9224dca65898c836b055c125812482eb049412282a6812f025c0498869264e15c402b9171002a06d4521954905ce25b20abc097012621a49938571024a015c00e842d002a46cc0ab82bf0372290c17380b282af025c0498869264e049440b801d085a090c36489370696273a092c175005e070c0ab86cd024a097412091b2838708c48d98175024a1b241334175805e05d402b80150386072c49089170d2a1d04393890883971b1c4aa823714c1070e0ba81570d8e1b2c5304175a36608c401781570d8e1b340d589de82af015c8b8801511e255241ab846511e905260a484a32996076a0a4c9312a922572081c81722e2024c04a86fb07aa0d5c4984075802a07ac1154057805e01d402b85d080eb01d402b889d21e600bc15e801d002a1cfc49f838312b61c9c0e684010812354c49740ad803a10b40498097056e24fca7a894080eb00bc02b8817003a024c04a81ca80af205ca6580570c8602b402b835300ea205c08182310292238c111414980ae205ca6586c31345040e2768817299600541a9857110d245c443e8093012e0d6c1ab954902621bf437f895d038604fc111864b08de05d42de8996815b015c40b94cb06a6263436688f70d92439c111405780ea21a48b88093012e052402b80ad020608c41ad835702621bfc47781570d9a16f44e741578126025c0ab4103815a015c0a4807510d245c48d985e122ce09d4165810284eb0fcc04788ef037611840aa8143129e3cdc01b40ad80ae052403a8275236602b4165c6cb0d9223f213ac46f046209d424680ac84eb00548b883570dfa552443e86cb0c9604fc47a40ad922e1b344ea405780ea121c03a917100ae08c41ad8131056a0d5c37f808f0bbe05242c088ef0ad2458c13a405780ea177c0a49171015a1254253916700ae138c13ac8690126025c13a40578bbe45c424a916710d2024c04b950f00ae23bc13ac1030d96055e2de890a815b01d4014808f00ea177c0ab80ad058209d42438a5884eb023c05682c10a3d02b619c86fd011e09d419e82fd2456047c01b91b3015a0b2a19ec08f0126) (ReplayFast.packedGroup 6 0x48bc76092ad07363adc08486b51d2e49c4a048371022239040fe8178821337ec02080031d4e03e475e8519282609040ef858d295e390207dc04704fe11bc26540cb8d6a0b82023c003096e0aa4186867f08bd00e675c85031c290096020803f1ce9000e1ea8003050a011c01280030eb61d4c07d829b24e6009407d800305360a440658047215e00e207dc08d0049032e353800280ff224ca63404787d2000c14882850d4e0094046829b008e1d6438381a1007207f40fa81fb02de172c16f827c8073541401c836f1cb600046fd8e7101ee0f5c01f80cb05e20be474b8ec502521ad49568ebf1d7a39942789414808f1d643a9861b039236cc2b540398e061c241cd9504804b000c346871905361a9c142829d0522396c0008dfb1ce203dc10a803f25fa1e248cc8039003a042401240399bf6396c18987590eb61d4c39880470a2201fc01c40479cb60c4c3ac875b0262075cb4d80399c825ccc9518782800700e40018299008e03ec6f981832d3605fa0c1c003053203ec6f98039008e5d2403f817f830a37c207dc0390006011c07d817f00fe061c71c417f8eb21d6c71281d702fe5a6c71c40fb8072000c0c7804680ff1d643ad871d0e3e5a6c6a740478532011c1e98e691c0e01fc305803f28ba514c72681e12d363942023c719003a1c6c09f926d065a28a2001c71900721c6c7618e5b0006077c07d8dfb01ee042400e9211027e1e3c3ea804721a20832084cdfb1cb61d643ad87530e3a1c7c0c1818903ea353c28840fb9d861c143818283000203ec75d865f0d121c6438e8af281f71d643a987190e3a12e41df40038e3200e4761800303ee009408482830002093c071819b01f5093e01c8ec3000607dc38d813f02ee0d720fbc0390e361c6423b400380721c6c3818003004a388c6a18a288007000c382870305065804c1940259cb61d643ad87531bf6060c0c480250a21066e32f865d1d7614d476240fb87d203aa03fc7190e3a16e201cc03901ce035c074870500fe34748a7407f81ce035c3828f40807300e4382807f25fe093c03f808d0eb21c1438187090eb61d4c1938d430c3647fc0fe81f90342066c140828d010a076409d93ad274a00dcb0194ea80ff1c6c38c807f1a8603ec0fb8ab085ff1c746be41f78e3a1c6c3828707017e2dec6a2868281f701fc38e871b03ee181c07d82fe83ef01fc6a183d881f70ec4760407f80721d6438187090e321c1c072807f0762210c0b78ec3073a04fc0ff8467029e3b0203fc039011a05ec3ac870701f60a04146807f03fe07dc2e582df03fe399c7028ee71d1e39ec908803f042a1e2c3c8877b10ea0cac38d871d05fd01fe0bd871b0e3a01fc17fc1eb112501fe17f807e8657191411d86c70d3501fe38e871b0e121d6c38c807f2d4e322c7678e730c8a531a03fc7090eb61c647668e051d1e39ec645803f042a0f9403f93770f12392c8cc92a285ff1c1c2f2967905bf1c6c38c827881f700e4046937101f509f638d87090eb61c6475b8ec12d4e0fb213cc14f03d60da207dceb70e361c243ad8719034207d41f283ec807302343ad8753078200e44d6844708362b14201403986561d6407380391186254a01cc3c11d860cb4046817b0e0a1c6407d8bff007204fc16f80e31d76197c40f800081f7039c7618333065a0cac3ac871b0e0e09e416f80fb13fa233c13e42df8eb21c6c38397130a6609f62e482df1d8103ee6fd8ebf241e1e4c42b878901f6039c7618ebb09920bfc018801f02f213b4720827d13823b1429b8ec085ff1c6c38f891305fd09e607387590e0a1c0c3838659095a1a24aad8279025214dc3df85c907fa381476c8e7b1dca281476f4403878210b40bd87590eb61d4c38389ad03be111c1bd81f70b960ff473384d91c090ff638d87191de1060e0c18e4080071c1438180e900050fb664581eb168d0fa6382969e87b31c6c38c8ab0830737ec0c18e5a87af085497492fc87ab1c14bdb43d39cfa0a3476143c58e5a10348a543b590961ba4ab040a988123f8a038c0a9015e354c1a387e9143e52340db807087230bd4bb64073af5a01ca1c7d461044503ce07982d106390e36bb6833c871309d444f9171054e477411f425184a246ca147c02f051d0d361a68f3686bb0d747204385805e322204ac09501750df62ee910286c71c2c3879493057a2ab4a468d4286bf1b0c6d2432f865e4d9a1aad4d718aa00121a5c9ad03fa220a19ec4c118950c8e26f82e705970b2c4a4413d970204f206ec0d901ba181a181d53906450b36239826284970b346cb943504960b346cb932d059a1aac6cb4223aa3253642918409067220b44048785086210ccaa4913901fa079c11142fd8d564442173c2cd1b2e50ac5cd824516ad0b363618d9e8597308c66d42bf85960afc6758ced04ca4e6215fcced057e1b4467842bf857e0b341738cef26be0c0467442bf99da0afc9af942919d10b9e67882cd19da04bc20082e7068e1b1c9958b6685cf323c678935f19d20b3409f802f17be0bd49ee42cd99da4e6467682bf059a4c1467742cd859633b41668ceb187233c49af96f919d250a464742db87e63302166cced273233b413282be85970afc67642c9a1b6183c82b42bf8d8e2d9a15cc99b2a9107460f282ed03a21f5406642a7967e2cf436380ec852f0994087951302fa0a5c1d88adc852f))))) (q (q (q (ReplayFast.packedGroup 6 0x39bc2038e8280c3000c07c80ef1c2500e600182a480333b7476a922f1dd1003e7638ec9245e3b32005c7590eb614a400580cf01b2036c9e489b28017000c0058e07000a39f401c8ed31cd2003c3c887fd054a000c7598ecf085e0bb4384875b295a1fc40798ea3058a387c18290ff020e015c1f2400b800a00e401284b7001601842a6807501f201f43c4878b0f22473441787970ffa006473998891ca5006607c84ed0a52029c00c82ed009a398470684fd1cc649e478885b117f9006629487590e0e385c27e801880eb000c2a684ed096e00140128dff1be637f470080fd2fde0bb40f2804700da11446f684fd1c0614647888157106a1b2c23a4061800a009425b800b000601d403080791bfe37cc6fe8e011bea5fbc03684511bf60a246fb821501421fe43f081b1294661dc088836f1be2064c96b40a185da1fc407982c52e9637b203cc0030eb61d4c224871b01f201f43c887fd00f239cc729842f10ba22a203cc0f900fa1e248cc80030eb61d4c22480791cba396c1448e55062e61dc1b78e39032649b203cc0f900fa1e243db84b70e12063c0268ec71d92114475b82891d0e0c5cc0682eb045a0dbc768811124da064c721816702c6474428c8e4f1d9617140fc86b50f9101d6001875b0ea61124012871d00f201d46ff8df30aea5fbc15f407980061d6c3a984490e3a39d47398e530aea10bc15f407581f25394001875b0ea6112403c8e5f1cc216342288e5b1c720a240fe80751ca901e60c6871d014215d403c82bf085e3b22050d3091d8d01e6a72858d01f21c742288575057e10bc7218eb703fa0a247438075862e08b41b7811102f101860128e311c4a37bc026c1e5085e063c03c400b80061d6c3a98449096e00147558ead1bf239647548e6f08a203dc00781e50f1220ec8cc8ea705123a0c10a94a330ee505c005836f1c7e127493694e5032638b2012c0251bfe01346fa40478e3a1c6438d80030eb602841728342807312c425e80051cfa3b3c76d80219c0e00fc0018eb305da39a40f280210a323b8492991a51c3d008670380031d6603e41204011afae5f82002c039000a09ec38182950e0a01842588689008e003638290330d7100160108039000a1d643ad83b126ee577a002c005122a0082002c00d000a1a3426584a924cd0016010817b001a5ecc346803900061d6438d87050e061d4c38c871d04f61a140028193002237e471f8e591d0603dca3b8ea900ba186c0658eb08023008401c800d04f600140c987050e061a34342865902f65ecc3ac871b0ea61c6438e80111be237cc03a805d0c363814065cda500fe183c2c586951b2501d66f98df71be2000c38187090eb61d4c38c871d074637f422497ef06e207bc15f8595188901763ac8753061e07fc2b581488023008401c800d00ea12ac13d80050326017438287030d1a1a1432c817b2f6603e4c3987890f1e1e448cc87d50ffa032c07d8011043e2dda008c0f900061d6c1708e811c7a395c083978d28ee078c0088e99104223742c58ea081f70b141748320819703e40c9805d02f61c6c38c871d0e3e095c109978d1c763954794860b0685001638287030d1a1a1432c80030e361c7c6f78e2d1c6638a498b82eb0f121e2c8cc87970fba09847158213000a0d5435a8e35024a4c42002c0031c5a0b1416c800526221ad471a40758d1a03ea010c00d0072032c01080751bde062c6f940758e3a325c08e8df1030a37ca010c0cb00061c6c38e8187021209ec64b8075023a0b1471f8e3b05d60082084c0cb031e063471240cb8e361c6438e871f003a1b04633402180421fe48e69873262e061c722402181f21c6418e842d079204fc00e8187031e38e2006c0390462000c3ac871b0eb61d4c38c871d0e3e032c25b97851c0e3acc02080f900422c9c13d8e9105d64c543c4878b0f221edc3cb87fd0212325c03a811d023e0b147268e51063a061c8cd8191001904261e087b7233204240018eb30326393413d8e911cd2223c1b780f902f651dc76781e305d6019c09491d11ca207142108e1f235e3a8a094c58b2e263b9c770928326463baa084c0031d66064c726827b1d2239a4447836f01f205eca3b8ecf05d61c1438186590d0a098400888910782162c9418ee68043032c25b8e0700063acc07c9785008200e438d871f031a01ec3c491990212008413d92671d221964175826100221eba084c0cb096e381cbc2804100063acc07c818d00f61e2c3cb8705058a0424b898ee12622146c70f4109800612dcbc28e071d6603e425587af0eb6000c9eb81111455032e06584ca81f71c1438195c281970a5401c40478e361c7422e84fb093100e602380030e361d6c38f8dfb1d7203ec13f821d1d86244c2588ebb0072196432d923f1d8a042492980ca82130b146fd80031d4e03e43828ebd0d7e0b6470a803b157a165c44c40399d7212c475d80031d4e03e43ac871b0eb61d4c38e871f00725f7c22e8ebd149a5cb428888452a421e4c0bd98728073000c75380f91d7213ec01c93d11d7903ee0238eb9000612f41544047808e000c3ac871b0eb61c7c7538dfb1d8a0bbc02080fb05523b0c10e86ed16ca0b14a6b8c5503b903ee6fd804704fe000425b80031d4e03e4762980d1d75011e00180fb0552011c38187091d4e37ec0008ebb01f201041758451262a1a9c3c4878b1076) (ReplayFast.packedGroup 6 0x1bcc47f40058e361c6438e800b000a1b0c03f4005800a00663a99154801b552463e400b800a1d643a987190e3a18846d2400580061c6c38c871d000a002c346800d003e37e401c82a5003219c470486ed2696377a00cc0050006002c346800d003e37e401c82a50e361c6401d8ddf0dda0064704401f80161a3400684cb000a000c38d8719003e39bc7558647054a008401d8ddf0e3200ec07180030e36113409686d11d69008634684cb2f661d6438d87050ea61c6438e8671095609c403f88c30a9a186c35c85fd2df9007e005868d000a000c1528005001a009407c800b00fa1e4443a868d09965ecc38d87050ea61c6438e801f0ce200843768e7f1daa191c03f854d0d761ae488383051a55008632c97b30e0a1c7438386990d2e43c4138827302ca230c35c8977220d007e005803b0e321a34006800500061c7400f802121d244d447f40218e321c6c6ef80030e0a1d6c38e871f05ba2f0cb1180211cea1b8c27e86be80771c1409f8eff28e5007e379800a801b12c40018047009a016c00f800d00ba03dc72c400d8eb6001401d800b0962041c38d871d00b6495c00f804d008e0034bb997b301f200f401f931500ea1e3c3ea806100ae3b649f68e6080af14a402b85bf0aa90186083871d0e3e362c0bd8e6127fe4fb4764833f1db100f607c810700ce12c4bb997b30e3a1c7c73b851900ea00f47138d8b02f6394cc3981d10f1e39cc3ea833f27da39ea01dc05b003e01340238005001612c4006977300c2017403c8e771c1e00ec03a407980c2007cbb9803f262a1e2c3cb80750fca386203ac68d00061c6c38c8081157a196491f82770b2e44d40ea405d800a002c00697730d1a000c7568e6f007e2af498f858d0cb238fc155827680b701340238005001612c400697732f661a34001871b0e321c74276854d0a0629ec03081df00b63ab4737803f263e3694347807e80b7018402d8e771c1e146401d824101022af417782ed0cb2161c73f8e73255a39ea02dc03f262a1e243c5882f0f2e029c70c851908aa135a026c047000a000c02684ed09f6140c73c8eaf00f2386a026c047000a002c258800d2ee65ecc001871b0e3a0134083925300b63b5c73c8eaf093200fc98a844f0f121e3c41d87d526f23b8c295855501d6182c0ef92331cc50136023800500c2000c0268e791d5e386c97e91f70fc901363ac871b0eb61c7422e804c808f0034bb987590e361d6c38e80471c06117492984fb009b4df40ee4047808e000c6fc80752f661d643a9804d020e48942aa80eb058a182c6f9861b0ff607fc6fe404d808e007c2588e01000a37d40018df9001a002c346875b0e321c741728ded05a21f943cc91bb2e5a196413b91351721011e2588e0108aa14640028df5000637e427685031bda029c2258794807337d43238dfe8043000c0488e131c1e0b1c7084019861a117a006c00b0d1a001401c400b80ea008400580050142032c00c84bd004a026c0268789107646640678003001a3ab47418eab08a2011a006d78f001a3a24228972d245e12847468e8f0a42027c02e8e928137001400580210142032c00c84bd004a026c04e8289009a1e2441d8e5b01ee063c75d8eb91e1e48bc2908ec100ba3b1204dc09b0f12013698a804c81370c2c25e883b019e026c74d8e9d245e1144b968ea109423a7c0ff8521013e230c0a48ea4819f39dc73a84512e5a48bc2508e791cf6148404f805d1cfd026e41d80670006085c04d8ead1d561144a5881cb0b1a044471f8393309d00660018eb31cfa03e401f801881970284010800b000a000c25b84b11d6639f401280f9003301f43c4878b0f6e46643cb978f1d2200641858e7d00063acc06581070fca387a065c09d067e4b7c5068ee71c9a13cca328e5081431c6c38c871d0142002c0658553001e07fc48087050d75032e32c926a81430d7c03f4021804201d63828525073d008670384b7097a001400586a724d6382406582891bf500360018ead2f1e3a2a005c00b000a00343538e7c801b003400580210d4e3b6a010c075097a008476740758016003452a404d800658a472c4047842a505a006c005096e000c7038eb31cfa3b3c01f804d1cd1002e005800f0019006604d8ea2801f1d4c3ac861a801b002c002871b0e321c74023915b08be036425e800d1bfe37f47028e0900fe1d847f68470801b001425e8025096e456c22f800d1496018403e87891076003c00c82fb0142033c1448ec0808f0014001875b008e036c172404789da1d4c005800500061d643ad8547008e041484480d9097a12dc01280f300ea37e2079c0030e321c740798eab1d5a3ac475a85210b0e1e9495a40f381f201f43c4878b10761e5c007801905da033c73d80a71c3a036e525800c81b3000c7038eb31cfa3b3c7738eeb01f200fc17680cf83e6148c12040478e0a151c8568a4b09da001400180471c0e3acc73e8e1f00f32a7c05340478e0a002c2a390ad149613ec3838d1f000a000c38c871d096e01e406794eb0d760c340238eb11b4a0bfc0a740478e321c740238df51cda383c3d292231cd5011e0238ded01363842067d089008e388203cc0250e0a1b3c35d90ff00f2032c17780a0819737fc7008df5080e37da050c06100fa1e248e6883b001e028476c8e8b0a46073a050c0670a4260340dc81f31d1d01e60018eab1d5a)) (q (ReplayFast.packedGroup 6 0x1842f180972c4e110403c82370c3a0c6c587407981222a4c030807500f22acc11882cf161d025e030861f00ea2c2c559862d00ee1aacb68409181222b84122865481231b145874077881201dc0488aed012e20a445984330c1e536204bc40922e2205caa49151012e08c409980ad08620c4c1698a9307fe0b74a9f82bd088102b6104882b104e203c87996812382536204bd15102665524024823111ae1024397833900c25cfc79e8593086617b410d882b101e5a0400b855d2bfa19043148b0b2e2e2c32048c40904aa4574415880f011f0604b404077881228bc0278b090b2e57cc09a880122e2088487988292a325364218843305f2079c29180fd04b9009e04986c7169e2e1c5498027174501d603080771fe201dc03080752dc22e9203bc0771b6a01dc0308075260a2ea203bc07500ee023c9828060811f01845d1840f170e164c5ca4077812601d45d28077197a10140b486f080ef28dc03240758d8e01846da86ab2b8a0182039c33b0135018603a8061017600bc0308c09011e28fc03a8db500e609d4032889f197e45c419d8357046202b43648d3680e7023c03080751b6a05943c640618d86024c03a802f180e28dc0308cff00ee023c8f0889d114e43cc04b803b197a0194039403b880a00ec8a24077811e04fc03a869518da018467f8fbb012501d603090e700ea01dc6804075a366023c03a809118de09d444f9171005e3024482823123ba0d6c65f81311b12033c2ca8d64819f0fcc2f096af1692458a048d1b3046201d404880930d8e023c128890521ce2d3c09f93dd16b20a5c5d3802508020b6c23f924a8123439c1c240758126023c873802f081201d451d8c0917520ca4179882b116a0c64219951929b2079c291822b0faa0bd4a7781850c1e3ca203ac08f21ce00bc03a82f3191101d60478409004a439c017831b16722e9c19494f9116a08c4a8c86ed2ed901ce1ff8c6d00c233fc049857928c2088c603406180ea01cc0308dab011e16646c2406180e601d4030893d18d901862ee8075012201cc65e802f180e023c04983f9081a091c40688b3079a01846c240738d9601cc04ac6c3175101ce0678091005e0254047834500ea2fa4196802f00e62a9405a83dd2cf5033e047834504ea227c09f80910126033c11893dd0d1604c4364936b1939033e196890700ea4e3204ac08f068a04fc048802f0126250c4cc86cb27ba243411893d2812302541968075011e05b415e93f30121025603a808f02da025203ac0cf01b2439c4ab807481b3023c1288b35120a36bc06c868d2ade167c21d8d6481b3023c02a839118dd033e01780a79812439c644408f814e023a065c3f3068e1fa41f192bd1fa502e62a38506815b2a8430240a79b821b0c6db8245015902960ae941e8143025c5d4409f913a229c879882d2a62471a04ec02f19b1026e453882d113e205cb3e91ed2fce5972048cd350d8a1e32047cd390d8a3702044c6c318dd019e0338c6e810303f40ba407d8032478203ccf3f161501de3638b6a80eb1b1c04440678d8631b2030c72d0b161d9a02ec6c51e7e34e202dc02f1839015e41288770386076c0358372809b0af41f883e7009711a4442404786b20116400917121e620a486a876480771c8c212917327ba1e0c36a8049058e46d2012c693225d002e349800b111256ac615880f0dda45ba005d29f0f0e207437688bb238d00165a3873f0706332c65c802518f61cfc1c18d0d168e1c8c0059439000a02e2005c73f168e34341c18ccb18f632e40058a5d0e460c5418c803b000a471ca8a88b3058e2ef2002c73f168e0e0c00288012e2230ba01dcc2b1e7a3f3429186db03ce21dc0da400b8e461a3439f800b06260c6401c803b0fee01dcad5402598f629746868025008a002e09384310cba002a022c7230d1a1cfc189803905d200ec6158f3d1f9a148c01ec0fd03ce05d201dc68d04b2197461b82312a2900e639f929f2c922064118880f2b5a30da012c7231bb218cc00f8021253e40bc40c881d102e203c45d88292b560f343b29177071610cc17581810226148c1024021855a1aec3679515248e30aa00fc723287218743c3943b0a46085c3f940198e461a4c37986e72872471c5f18c3f192a22cc19c8817185622241e74011968e30746f08d1118fe333c34986f30f0e10c4444800b9056203cad540058706366463d8cb9195d000e00280210986002c25c955b0006023438c871d11fe2bcc00882871d8a3a9c3768ec2801f196c173400b800a002c149801f004a003c00580050e32006400e818b053e39a2012c01f004a1a3400580050e361c14381871900721a2404680a480730a1c0024025800a12e4010c753000a1c6438e91550215007e0058005053e1c640078019003a1c6c38e8025004200e400f8e270c8e35cc2cb804a803f00143ac87530e321c74022801f0c3616e201cc0050eb21d6c3a9871d164e011473481851c99009600287590ea61c6438e84bf077d0086002871d1c66011472f81851c89003e3ac875b001e0084098801903ae5a6c00f4021801600140108195032e539a010c00f000a0ebc00580030eb21d6c3a9871d003e023c14f813f008a2c9a00fc00b000a000c3818709075e4bdc047400f801e007a005c00b003f1c6438e85b900330234002400b803200142618ec300063a9c38c871d011a) (q (ReplayFast.packedGroup 6 0x5b5c1f980290b020ad438885690122296405c82db069a36fc4be92c281230fccafa40798bbe121cb6b843d02aa121c1e185df2dae0fcc014803501720b6c160834d12fa110a014d5dd0052151c2a785df090e5b5c065802f090e177c04880290a9a09d444f9171277e01e42a240298006177c24396d70a0a1374049957d0786032c913809514e600a4388881f1e61025624392272afa53a4048971b140e4b1a049c0030bbe00bc24396d70d4e1cec139850530fa18cc27084dd29d202441e180cb244e170486e8a1104620e22048c4872e36177cb6b94e9087a0d2455840298052121c2ef84af1e5a0db2044c4870116153c8ca83a480ef1b0c1f740678d8a312a02ad76d1ba61e0a021c0032279001e0138067259e11fc03b87570c5a04dc99680430d761ae410f800713ba015406a93f9278229043ab87550b8a076202ac62d0d7601549964007a65a18b402186bb060e001c02ad0e7273d001e00192cf08fe4cb431680430d76087c35c84e7120a0c1c00387570eaa04dc181894f2d4e03ac02a841308724bacaac40558eaa087c18183070eae5a9c075876f0c2e022c10140438eaa18b409b8905008655bc52497a5074d010e00192cf08fe01dc00387570eaa18b409b932d120a275cab794ed10aa29244ee8d41297e4f04aa3969f061a015439e804280ab001c154808d00024b3c25a848d07320154b4d812315e62b3432f851480f3169424240778c5a04dc996890509c63eb4188821f14920ddc9b04067804e001c3ab87550c5a04dc967932d120a05f452d847f021e55bca76885500ce01e434397c32ec24c4c138939f09ce01da03cc0030c5a241499692cf026e001c0be8a5b08fe043cab794ed10aa019c52487570dc201e42da80890ede02449db8a14812355645658f228113000c55780892ab23c8c2fe81bd152102261ca8a1480f318b4482932d259e04dc003817d14b611fc087956f29da215403387550256031409e862d14b61d5c26680030c2a4ee2033c003149200bc25684b500f219ec97c92fb00ce253c78c8efd02822e4203cc00314925d8403c8679129e43fa03cd7610eae1d5415493fb274201dea9c81c1000627745d996a7155e288a033c0030e2e44744b7894f06a23c640cf4061a182161c8644007800e241431681372ade2924982802f0ed61d5c0f68755265a08c4967885508fe018418095812a8e4bac072969f2aae0aa40d2808d088205ac0b89196800f000c482862d026e55bc52493050eae07b43aa92cf265a215423f8061000e350439b80439e2e59440eb40078ed618b409b875703da55bc4828a490eaa2154967847f00c20c04211817b00860e9c003971304962d144de90b080c31dac3ab875513ba54e4ab380c080bf1b1466f400789ce13a43168905026e55bc52486591a3e4c140bd971300be275cbd291090dca422405b89dd01ca0c3418081770002001c56d8f7b00dd017e32c862d065e1aec975956721fd009e030911500c2017c207802719e60afc033859319f9019e013806100be103c15f8cf300ce165c568406785fa018202fc061222a017c013945a80bf009c030911519fd009e017802700be029c603405f804e027202ec2bd29520d841b2830f0d65009e013805d0d960252013c05d0d921b0c1ff806706de009c2168d37147e16dc65f82bd1e4e017c22140758006440a033c0612e36022402ec05d00c2019c20780ac80cf024c013805d00c2019c99e87150bc21da448f8a672dce2dc46a3406788120ce4013805d029601840338d851b5602944c24067881e018202ec0610e7e019c04980750d5201dc1da82311aba017203bc07500ee35942c98d8880ef01e46d786c70d8a01da03cc06105fa009a03bcd33048a2e8a03ac09300ea36aca9680670126102419c802700c250ecaf38fcd062608c412c82d3078e0a845d28db5054623ec378407580ce024c2048339004e01842ee87692dce4cfc2f29151279a04c4052406780ea02b463786c7169e091404840278126019c16280bb0c1602c403a807900ee009c6374079819e02c403c80bb0126018419c84091e12103c6c240cf816201d406c40bb80ce02c403a80cf01761784033809300f2018419c840901b603cc3b48fe30d8e3622079cdad021a36ba06dc09300ce02c403080db1b561a746d78807059d036e8bd8060817702c403a80bb01b3036c63740bb81b2018407987690bba01e40588093017601843b494c11ac1036607980b100ea019c04980d91aca358c0868c5281e702c403a809300ee31aa06cc0b100ea019c06c80ce81b71b1c03340d980c21da42ee80790176024a067c6c718dd02c63658066815b01d463640a186721024402406780c25c6c05680671b0601e42168c6b02a20ce49ed880d101e45c44159151012f062c2194067812602b405083ff012e01e405880cf0bc2019c6308d8504aa04c436493691a4d019e10385eb2e7e019a067c09300ee314c2c98c6081635c6c03040a1812e0282056c0ad175202b404b80b0815b000c030876906f9025e03080970ed20f8404b80790c7a01d40498b4f067202b205dd33f2be502b65a7840900c21da42ee8fe31729025e03c863d00ea024c04b8b4f17460ce42048f091729025e31e80610126091404b840f00ed025e03a8c6f01231b1462440798126024454980790d9a2b8203cc0911526) (ReplayFast.packedGroup 6 0x114bb640398a9a097c01c85fb244d00e60678480804315942b387110a7e16ba00fc54105762dcc4bb8d4305b9005636486c3002a007c03997b30c6a02e200fc01500e60b1431e873f00a60d14bd986c900ee015434686950d220314899963b189a354467085a30c662b9c046801f194a03541dc9331220e4ef4265401f88120ce400f8021062600e202ac6c900a601cc1a28015058a1b0cb1d8c4d1aa2276c67087410812227c44e88a7084a22bc40b880b105a148c02a8ca309465bb4b3e90eb23da078410c405587fe15e402a80ec80a7014c03b80952f66034400a83bc81a301cc13a889f10d20d1c6a982bd143e10040d2812f0d9e1af4268932701aa009a04ac01517b9014e0298077002a025431e85a30db9025601783ad00e60fdc13a889f002a2e3c196907d2cf610041234053802a2f743648275114e20b444e90f3002a01cc1628a81261a59f48f680530d86148c07e81e705de276c0ba407780ee0056039936b00e60a3c0b28275113e02d400a873f026204ec0a3868b0462120404a819d019f02d42a6911728821ad4a3c4015851e059413a889f00e600541a3936b02621a2c118855a802b059413a889f00e60024147881722e2005422085a326c50336846806480e71b2c03986c3178a1c8c48e89230e7e00bc1c18345075609d44528881113e205c8b8889d027e10b449e816d17622d84b9491dd00921b241198b7f019a096487f826f04e6207c5df86230e261c2c4bd86691f8e1b3c36c811708ae1af458381cb0362138c3fa87ed004e0c7c15885e92a0e422c849840106950336024836f00022804994929f034a045420082431a2e189cb838fc70ac6009a065c5c9004d026e567802680e71b2c31e81590a9209d431e802f01361b0c1c4823f167e01cc5e240c58e7e16a205ccae70b3a34ba04dcd2307e6037c0b2802704ea0d1c36186cb178a102c5ce409386de066465340478e46011c40140718672478444e90f3114e1c8c204976d071e015404d8cca80871d048f093e0801b01c4006804280e303ac5588dc91b36164c6b98ddf2f5a29da006c0b90126378c6cd87730e5a00345dd80710ece22ec41684310636377a038c0cf1bc500366f180cf1bc6366c39680930ee61d9c45988bb22e220b42188313018a29aca49946b046201c400640c5999a10b444d80cb156102ee96993da8127378c6cd80db0126034466640938e5a0314687802f18360f2c202833b01261d9c45988170175024e0178c1b0676031468784050bae16c42f285f3012645c440b835906ae59741e881150092085c0d281ad0b9a1f1c3ed823b058a138c9f240938be617c40628d0f080a182c396802f1836299441488b3086610c43b280fd05de099c066919f01e63c2c09a80931ae503ce2f9802f18360cec0628d0f080a1cb42d881ad285a15848178359055a200437b870081b7366c0628d0f005e306c6e480cf01b6477c63e88b3067245c440b915102623f0c66680bb81760f42062cab1124a000c075936b1b9203146cd40d19562034449240eb964237242cd8d9a8087010c68740e39f86009a06dc0cf1b92366c8ef88bb105a036c8ae8b2081b737240678d9b23be22ec41688b3102e45c41d48c1b0862036c66692e7253e477405d82c7004e2eec1ff80e281b7033c1f980db004e038e6cd9397034a531c2f0915681b7033c6cd80db083e06ec69694c681b70d1c4728fd31faa009a067cab1085a033c44d40d99e6a0c92049c5e11bc615944dd96fb20fe04c460d80931002205466683f303764f541a6892c8127366c4dd90f30e5a024c1f983f9038e226c68440939bbe5bec60d96b3164217842b2907f14d60eec0498ccd03760d32049c80b21e60cec1e28c7d0126038ca79876324de343a06ac1bb0bae0af415b923b15b2289c4be40cf880210246a98c7c819705a449240c5829652da05dcccd22e220542eb8131034a1fbc33e40b9805e306a058c6c915fd02b605a82bd110a51ac0328c4104920c9c4a782ae814f02b40534015a3ba20541188014815b439c5b440a799ea1b0c67b40038006591204ec0030871025600191048127000c8f740898006502a03cc003224d00b600182288053000c3af401d80061c5a004c02f00120074409870d2bc9002600e88130e1a1abc3a497c7003a204c3868029222a121cabe80930d5e159c0448079084604049a185ff0e2a1c442ab84110262103c2ef843d001209b4add8331012a12e4016850b038a0804791402d84da1d243ab91150bbe134427e86b5005a08f41188757222a07640d2809c814b3c2c108409d8846009c2de886b228215141ad824d16a612ea04ac029090e55f40808411029a07141008e468013007440986af00f200a4243957d02024d0c2ff91150ace009c2ef926705260a1c2898009012a12e4a34409588460c8c53c8153168a179c8434093803a204c386944681231cd41bc402db0fa0a941718394803b01e401484872afa040401684110a9a29cc7ac8a310f7a04c49138711079205cc21180911fbe41047eb90b5213a061400e85451b8a0594a9986f522e9024624385df2dae2df2016c4872afa01e49a180290bfe06ac13c8091090e55f4014802d03d64b1a016c48701262ac401a802d0bbe02d455594fc8123108c0484093890e177cb6b843c81230f247ef90b680f301e424383c30bbe)))) (q (q (ReplayFast.packedGroup 6 0xcc0ad8085013e002c081800c806700cc0528095128e0fac05c80ce820b5c6c00141038a5e031a080c003292a03e401c80fb80061abcac0874f099a443c101870d2e261d5406540f980061abc04695812e364644073950481e75604001403981da012c01c40ed8006411c0bd818503163f6c7d7971b1e050386a4a800281bf37541bf86c70d8a2ed41228d3e81b3000c004840f18f103460178bf6819b0ecc00140bf8d56000a055c0e104c5027604f8fd28133445400140898b36300203fc59b05cd01e67f0858b2195019e30790ca80c72c5459485eb05cd012e025965b1635012e2f7804a80bb178478195cd0af9016e2cd8597009d0156254984c809b36343618d90809717a457e40438d5e000a01dc72d0ece17942f7809a8073020c8624003800653a406f401f80fe002c21b400581ca45a2001c00300b6000c87380548007255c002804d000600e42ed8079003d00e66d2800580721b0c87380048073016c3618957000900d605f90ac806307d40d0402585ce17bc69d401b86721cbc79e4019806200d431d8037058252cc35f85311189000e021800300c606cc0db80250032033400d938123f20172012c0430006009400d83f3057a0f8cba787151aed0096995804300c60d1c04f81a50006006c01d886b116a03647ec84d10d9e4c9c01282bf2a3200e201dd14100860d0401d833700c6000ca9d801b0095018ea148f2700a9010ea14804300a9017604c882280870af405a85e301124fcc3b7809d00b9007e00f8063005e010c0b48382805b12c424780ab00be5ecc0168a172c2900b6033848f01561a3402f87372f661a240168cd08157017c03387372f661a3445f84b12b75017e02f8067891a037a02fc05f091a02ac1b7806709621a3425f8009151a456c88a842901e603b40bb80d081e74454346836f151a456c21480ed2d4605dc07980f91a0e029c2cd8ad681f310245ee40f389be093458140ab80ce5ee424680ab18f503b61e38aa881575ee4004868080cf1b0c34680ab00121234ae280668157017c258848d0d8602aa075c13101b7002c03f857c8157445400480ab02be002460f80090d1a456c22f836f151a44542148339264a1b442048c2b04b20b2a055c02f17d5017e25884bf091a036c02f8009190d017e346854b01be23a409891150ed200242ec805f015634349a48de081571a344748131222a1da42ec80ab08561da487980eb0ec61794b9840eb86de1a3447487512bee367488880eb164502ae68593491bb9017e34688e902621da42ec80ab0d1e017c8a8933f0949017e347911500bd02ae34688e902620dbc3a895f7222a02ac68980a722222b5c21580eb82c20ce440580910cbe13d2055c68d11d204c41b787512bee1da42ec9151267e369c6f386250d962f14888813122a2200440590f306721764bd994570c36179405594d91a862cb4081816127b60244217943081b71a3424680db2b8a037e004805481b7002406ac6810679034658f8de11a1a31ec204824c819f1d741ed80c6804f172c01340c78b9e009a062c4db004d02fe27180268173139c01340b1837e009a055c5fd004d02960e08026813f06ec01340958ada009a042c5d7004d01fe2e9802680fb089403e406587e6019200bc069002d01f6135822680bb5ed44d0403b8706017436286c30076091400240758b1a3f9a039c0b115bd01c6052826280cb0d3c4cf400da986009a002c0050019018e002820a80bb00145a0405b800a0d9a02ac005124901360028ab0808f00142d34045800a16aa021c0051a3100ee0028bee8073001462e4025800a360200fc00519ad00661ef9526802b5334013400b8aca009a002c0050016005403183ff001200845398f9d2f6611f40a183bb1456007a005c00b000a00542f0873f0ede01d200ac005001200545bd400b80160056a7480048017002c002800916f5002e00a90e70016000c9634011811a338a005c8f3000b0014873805a800b0fec02d90e70016001409f805b00aa00542cf85951b1a286ca2c800300e60194a3a803b1969001602d83ff00aa00540468025008a17749e480390022092400c800501aa01741cb83b9129e208c298940f08c64f1c1c640398462004602d804507fe021400c93c90bba00940058055002a165400280d5110a0134234805d08021fbc19b8cf528b24d2c0988046800b016c1ff8055002a2d1c0028ca1018e010a002c05b002a00bc1628005002100661c08038800b00bc00a8005168e016c1628018808b009400580150b3e519c6428dcb0e52102402287411f76371a022c015013e371a012c05b002a1cfc7e7807e8017002c02d8fcf002a439c449400b802a016c8738d7513f60b1402a8ce900fa35c40128c570672102403885dd07fe011c022800b026208c4656949d08d20772012c0151ae233a46ba802518620d1c04a4025827e00546ba805b00aa04bc012803b0d9e35bc4c78cac812b00546ba805b08024cac618407d809e005402d90e72c1901de4ab87e680b7016c03b895716d901de2ca805b12ae22b2039c0151b31016e00a80bf2695015602a895721ce2b9202ac01511a201540178bfa80ab005402d802f01da01545ec807317c61014363809f015601f2039c02f00060a9a02ac01500aa24f45628c6680ab00bc00a894d054e02b463c405381fa0742022c7232a92) (q (ReplayFast.packedGroup 6 0xc0078025004e00542b880010046132a013d37702862e0c013813b009642da012c57100b616840264023801a00bc011804b0196292c77940158026003c2b8804301721c3408a87570eaa04140708001001a000c07984bf09620054b5181770936008c070804b004a292c06540239fba42fc2c694e300450096258804301c2018c02580cb0a4a13ec05e93b705c2026200ac001001a12fc009800f0ae2010c070810501e600bc07280d3151a2aec1db80f8802704140469505000200340708a8d01a60394082804301e602340188abb1e4e03e2007c04301721c3408a8755020a0384000800d000603cc007979b001215f42bd805f151a4ee495884bf209643247d095050915003e02180b90e1e04543ab810501c20004006800301e600bc007804f0026009400a90c90a52014c5d9813321710096bcc8d6e802b042c008801518b62fdcbc08d70802b042c361970518ad004e30785eb209635ec008cd7f0d1e35d2007c04301721c3408a875501c2000400680090af64ee4258802d00c1001e36180e6800b043c30d4001820a14e400180e100860044003800f00025d64009800502021a3c04a4005820a010c29c8011000e00bc00180e10172003c38680012eb2004c13181150eae1d540028c711b1a371c19c86f5017500163478dd5000a31d2009cbf300dd0016017826300065d6419c86c31b22058477c80ff09de3f5c00a809f0421000608280430a72001c0078005022a1d5c07980132b2e0534935802500021974033904c804b041c03e8fb4800b041429c80112e4e03cc070800500a6001c02190412cd242e47eb90bb030a1bac58b400f800e010c08a87570eaa03840828539002203cc01280ff001e014c00290b90dd642ea007c0f301c2041429c8011004a0b9c003800f00f2015426f814d24d5003e08285390022010c07080f3001e1bac037402580fe3732007c539164a2c543758012800f041407080f3001e020c003815f004a184c824400781c2003c0418043020a14e4001808b000e052c09f868f0025001e0038401008602e438781150eae041407980848117001c200804301721c3c08a8757020a14e400880e101e60274042c3e321d2022c25a927d05520b54042408b820a03cc87480430a72000c0179535099a022c05e81210612059c5af80f905450276096813b0b36052a007c0070802010c05c870f0e1a04543ab8755020a14e400880e101e603ec25a800f0196027405b80b1017a0f8c0a3812c817b43a435a8120816f10043ab8163017a1ad41f140b1808604543aa80b90e1a009c065853901f6022c200870f0eae041400180130a7a1bd43478153027e03141f180b1121e40da04ec105008602e4200870f01e6027409e400f820a14e4008972701e60384002804301721c3c08a80b7017a184c821904d1f7a163400740bd88021d5c0b1815f07c643a409040b7a09601bc3098154800f010c29c80f3098a5c4c05c870b00aa1ae2002c0052665000e00180f3017e046405c870b02b204543278a5b01320044a748757026e19443aa802f000e04a405b8db0800f02fc05c870f022a1d5c003870b0c9e55bcb5684908133456c04c80f080ff01fc5924007817e045405c870b0c9e0564328956f01e6001c6a0954708ba03a405e88c4808b01145e980c6828f166c09d40938126051c62740398276166c0a44011802200e20b9c0a718ca2c0c65b8a831b2105c6299816f8bc212bc93e85670af5026604c95ce800740f400140ad813202b2049c099012505b6b0c80028187026406140bd817a000a0b4c4f70005059e04c83b882cb13e40014163841e000a0afc0990565057604c938082b34c0c001407d813201f20abc09904d1055604c857682a70264390415181323cea0a7c099055d02ce04c80b2829b02641b2414b8132054a0a4c09914f1051e04c8198828702641b5414191d2000a09fc099168d04f604c8b44827702640b84133813233ea097d6e1000504b604c95008257578c0014129813258ca093d61d000504968bd80028247562c001411fa4ba000a08cc75100050456887800282271d2400141118e8e000a087c769000504363a28002814f0264053410b81320afa084c09919c1041e04c84228207026468641018132340a07cc099066903b604c842881cf026456a40d781322b5a067c09917c9031e04c8be68183026462140b98e9e000a052c09916dd025604c8d06810b02642a8407b878e000a034c6c30d8a1b1c62b8c47048a2d2a029c0990181011604c8bc7179100e604c80032b0257ac04686af229e1c2c26791912e26116c07480d715760cd4981966326fa068a019c07b10ca011200ac027018e14bc1bd400d80060034b8d8014801b000c006949501f200e404f4015813203e4076817128410036001800d292a1abc07c8039005e026c00a80852baa009c3ab870d0e9500360018099208e003408094950d5e03e401c80ed218e0dec30390b503be07e40fe90111fb604640828171079606bc3e387cb05ee1ff4000828321461bcc454400d80065c6c04c8003292a03e401c80ed06ca42d40b8800d013e4042006c099000603e40768365216a05c41e5800d1f5e039c0bb8fdb022601a40f2850f0202525401c81af0f8e014c17b90a305060002006c00301320404043949501f200e4bd980ed005e04141b290b502e2) (ReplayFast.packedGroup 6 0x4142cb8c648013000400b8009000a013c082800118b63144396816d000204cc614902f102a0ab440090f30eca4e8c367976118b1005e00285a1000204142cd8c508017000408285a100d1002600080050012041462f40098b2e00140828c68800b0004002810b0b2e029a002d151100245c440588290012002c2cb8da70d861b143638004801700048a891711052200440580091afe4544400880b22e220a400480010d861b146ba89571a490026b408409028900166988d9d048a2e82000c00100320a2a001c151040e000a000c10500420024002859b000a005c083860b0106036c0008009003a004c09885e1001641fc06e8019023e00bc02184d50226080c156870f0e160054025822f07750026002860b002e020c06d80010032047c0b8800929d2041c053814905ce007c0098072803f0934103801f0096415c827865f2059005e0028107002e010c0164017802e178400c80050292179c01480da802f0014083801702f60174010959700560932010c0090041005e0028107002e178430585712b2e41540158f1b01ee00b425e8583219e0004020801d006500b6acb85e10032044c164870d005a15ea015c5e10032130c25f9635022500a601481c701350016002814b00560064021811302821c340008a73005a12fc2798017802604ea002c00529d2002400b802b0741005e00281070086178400c857102261c342be857b000200b425f80511fce3c7482b804701ee078c42f80330f6e236a002c1070032005c00285e1003a00042c1857d097a048a00ec009003a12dc9dc84de803b178400c81130e1a15ec258802d00ea434a002c1070bb2001400e8031005a12f40a090d3000201d2018c01914e61c340218112803b0064258934702d1005e015847900560844083857106a6591c00e8031002e00d40d381a901be17bc01d905521ae22cc8b882cd090a01240c596b51dd900d680d8f150bde16242c58819228631da00bc5e1005600640d29377002e137c09885830afa12cc09140318056026c06d81a50262005a015c0192dc5007604185e506a6037c3968767116645c407584848033043ca74800929be041400c8107007a004c02e802f001253a401a810f003a036c098802b0dba09342cd8027014e081c82b83f502e60222015c10500120064010d4e901261b2409f401d820e020c01c9596803300640138015001253a43294019807a008423e848f002604140178757006a00c42668055029a05bc00c802b129e18cc00e4019804211f424780090eae1c542b4800b2d5a006401b4055804211f4247875700a900f6010847d091e004c082805d00121d5c01a810f151a4ee48ad84b1097e00b407684f3007a04ec02ad59905b500f626f90db0916415a010c7550af60024a74802116f5005eacb8070801f041400b86d1001e31ec8738076801f003c00bc017005e1b44009801b01b22fda00dc16b0b2e300200bc01b00c21b4436780790036005c4598339101a0e2c0534017802e006c39583390c4a225c8b89151026200f42b9810a807b029c2af80da8037006c0358061002e189419c86d70da21b643958409007a5a0403380551052225c2c7805e8037018400b83390dae1b4436c806f2272323400d406f802e189419c86d10e5601ec1ba880d112e01bc0858559014d01ee03086d10d9e01e620080a51fb2030a037c0090d920422030c6cb002f1b4400b8103017e005c36886cf03a6200440593670672004c06b80a706de196436793db02c20244b8987610cba19947f5972721bd005e03083390e5601e4330825b00de5a0403d9141110e55248a8823500fa50ec03f858f03e2046cb4780170f7215748c6813880ff06048a8407d80c201e403d91412afd01ee39586d90dae0184330806f2d02102419c882b116a10cc21894d903ce0c64169835710021c042c7811b030a0732037c40900dd01e62048339227201be406880f22e220acaa9406d901a203c8b8881710560ae2031d4931fb24cc415e815d0e262ab2030c6d100c2040c87380a480c31b44031806080ab10cc02a843080c70ce436b86d10db21cac0314067ae7e0154a1d40638812004c03390e71532247403140678026102452e8b1f00c700f49ed4061973a439c6cc405f8672029c20486d70da21b6439586cb00be19741ba8a210079017e053872b0812189419c86d100be10c44149171112e0d642ab813100262c0c09a96151ab5017e053872b0db21b4436b84090d96006c035803d2d02096c312833906260154219973f014220a40f8823122e2205c44b8359022e2e74a498cb70b660e1a02ac1e3010100f63c2880f117620ac3b38433007a10c200dc62506721024395801b06ea3f340f38811101e22044158669086201b40404053867222cc45a88bb22e2203c4168359148a5a02026c5a101550006afb800080970a1c000403582220002018c10d0001009e14c8000804b0a040004023851a000200ac2930001004e03d8000801f000436186cb0c7a00bc06680d516a226045e880c1058602b4619400d98b204d45e740038d86033a000c04301721c2c0708001001a03cc00185292772020c01a4003805e03cc00180e1001e009400a80130ae2010c05c870d022a1d54000800d0046149cb8984af0196548402590bd0aea3ec2011c0e1020a010c08a87550eae02e4386870f0026))) (q (ReplayFast.packedGroup 4 0x4d4085810f024a002c19c805328c20b9c2ee80a880170004085800d03164862004c001000a000c09a810b0266102462d816d0002002c055400580060014000804d00b62fc2002c00506de000c098817b021e177400484450afd0026043812b0e16049c092810f000604c42ee861b03d22dc48db90ac800b0014082800104c616845e54005825e041459886c717a1000e002802f0012439c63c8001005e000c004817b016a178c81c4003801204bc0048023004a009c082802f000a0054022810721ce0b140bd826300320b5c001902d1e1a3d84814803f01de08e43ed879901450066002802f04c60004004802307fe0b8c0578025004e04140178005002a0114083817b0032056c08e824c803304140178005002a0114083800921ce0b147d98fa31f4e3ea410381571111005600080092f6600bc082817b002a0c9c0128023029e02cc442806306c61c4c1a7948d064a574c9528c9101c50056004812f0012524c00a946b00b20af4bd98065145603d422e84631496131a00bc0010b36355a004c005002e00bc00480c8802f002401780050d863fa2004c02f0012001424f80050b36098c095870b2b622a3a004c00502f60004017801b01a10016002801700120064082859718c5006609780190012001408286c70b2e2d3200cc009000a) (q (ReplayFast.packedGroup 3 0x28a2004c40922a220048b890f3101620a4a8c94d92d0210c4219800f0a460bbc0f880fd00ae1b6a002c6dd000700bc082800500060024006800b024a00040878003026a317c19c880d22e20d5c1188d5f02c204c40bd8d7b002a0594008400b800204d40058d5e802b000462f810b0bba05b4099810719623f9c036969b0fde2e4a006c0010006001409a800918be357c08591a7196205b4005c00100b500260008005000604d408580090016316c04780010006001409a810b101e20ac04b400b800200240028003026a042c00580ab0d8e4574103882724321b0c87991df002e0b9c1328b848017000400480050006) (ReplayFast.packedGroup 2 0x86004c00280030002255c2864005a1ce00060018009000e000400285e3001200bc001816b00160ffc05a96250d862c8c1618441057a019462082528017000c5144009800600bc0b58b2d0012041455b400981ae002409886dd26d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37981 : (runProg 6 (evenMask 217) (s37981,get4 s37981 0) p37981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h80 h84 h100 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37981 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,Z7337,(R u1 Z4 1)⟩,⟨(R Z754 u80 80),(R Z4578 u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1553,(R (R Z5387 u107 107) u120 120),Z1553,Z1553⟩,⟨(R Z2449 u107 107),Z6002,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3789,Z7603,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1001 84),(R Z4724 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1743,(R Z5500 u120 120),Z1743,Z1743⟩,⟨Z2659,Z6402,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),Z4214,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z4871 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,(R Z5629 u120 120),Z1957,Z1957⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6757,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4360 u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1370,Z5266,Z1370,Z1370⟩,⟨Z2187,(R Z5788 u127 127),Z2187,Z2187⟩,⟨Z3331,Z7002,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3610,Z7389,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z4609 u107 107) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1600,Z5410,Z1600,Z1600⟩,⟨(R (R Z2506 u80 80) u108 108),Z6098,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩⟩,⟨⟨Z247,Z3860,(R Z7691 u28 28),Z247⟩,⟨(R u84 Z1017 84),Z4792,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1788 u36 36),Z5536,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2696 84),Z6482,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4243 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z4892,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1996 7),Z5710,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6867,Z3018,Z3018⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4410 u120 120),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1392,(R (R Z5284 u107 107) u127 127),Z1392,Z1392⟩,⟨(R u44 Z2255 44),(R Z5809 u107 107),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3382,(R (R Z7072 u28 28) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R (R Z7444 u28 28) u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),(R Z4646 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1650,Z5438,Z1650,Z1650⟩,⟨(R u54 Z2567 54),(R Z6194 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z308 7),Z3983,(R Z7752 u28 28),(R u7 Z308 7)⟩,⟨(R u117 Z1067 117),Z4816,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z1860 100),Z5564,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6558 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u78 Z472 78),Z4283,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),Z5206,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2053 u36 36),Z5738,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6900,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z644,Z4462,Z644,Z644⟩,⟨(R u84 Z1437 84),Z5305,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2330,(R Z5835 u120 120),Z2330,Z2330⟩,⟨Z3430,(R Z7195 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3727,(R Z7488 u80 80),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R Z4683 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5473 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,(R Z6322 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z328 71),Z4030,Z7831,(R u71 Z328 71)⟩,⟨(R Z1126 u118 118),Z4851,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1903 117),(R Z5605 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2863 117),Z6666,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z503,Z4326,Z503,Z503⟩,⟨Z1326,(R Z5232 u120 120),Z1326,Z1326⟩,⟨(R u57 Z2099 57),Z5762,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3231,(R Z6937 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z707 7),(R Z4544 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1490,Z5345,Z1490,Z1490⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z5861 u120 120) u127 127),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3501,(R Z7256 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3570,Z7348,(R u1 Z9 1)⟩,⟨Z778,(R Z4586 u127 127),Z778,Z778⟩,⟨Z1560,(R Z5394 u120 120),Z1560,Z1560⟩,⟨(R (R Z2453 u107 107) u127 127),Z6026,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u100 Z185 100),Z3818,Z7631,(R u100 Z185 100)⟩,⟨(R u84 Z1005 84),Z4768,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u100 Z1750 100),(R (R Z5507 u120 120) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2663,Z6418,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z366 71),(R Z4219 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z4876,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1974 u118 118),(R Z5637 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2953 121),(R Z6782 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z557,Z4371,Z557,Z557⟩,⟨Z1375,Z5270,Z1375,Z1375⟩,⟨(R u44 Z2195 44),(R (R Z5793 u107 107) u120 120),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨Z3351,Z7019,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7402 u80 80),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4616 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1604 u127 127),Z5421,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2521 57),Z6118,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u78 Z287 78),Z3866,Z7699,(R u78 Z287 78)⟩,⟨(R u84 Z1021 84),Z4797,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z1792 100),(R Z5542 u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u100 Z2706 100),Z6498,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,(R Z4897 u127 127),Z1210,Z1210⟩,⟨(R u71 Z2012 71),(R Z5718 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),Z6887,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z618,Z4427,Z618,Z618⟩,⟨Z1423,(R Z5289 u120 120),Z1423,Z1423⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z5816 u107 107) u127 127),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3388,Z7109,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R (R Z7450 u28 28) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),Z4654,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1656 u80 80),Z5456,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u54 Z2579 54),Z6210,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z315 7),Z3995,(R Z7766 u28 28),(R u7 Z315 7)⟩,⟨Z1079,(R Z4823 u120 120),Z1079,Z1079⟩,⟨(R u100 Z1867 100),Z5572,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6574,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u78 Z478 78),Z4290,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1276 121),Z5211,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z5744 u120 120),Z2058,Z2058⟩,⟨(R Z3118 u108 108),Z6914,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4518 u107 107),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1443,Z5314,Z1443,Z1443⟩,⟨(R Z2342 u125 125),Z5841,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,(R Z7217 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z944 84),Z4687,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1703 65),(R (R Z5480 u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,(R Z6342 u80 80),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z332 71),Z4042,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z4857,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1914 117),Z5611,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u54 Z2882 54),Z6706,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z518,(R Z4334 u107 107),Z518,Z518⟩,⟨Z1338,(R Z5238 u107 107),Z1338,Z1338⟩,⟨(R u121 Z2119 121),(R Z5771 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),Z6968,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4554 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1498 u125 125),Z5365,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2404,(R Z5868 u127 127),Z2404,Z2404⟩,⟨Z3517,Z7264,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R Z7357 u28 28),(R u1 Z15 1)⟩,⟨Z783,(R Z4594 u107 107),Z783,Z783⟩,⟨Z1579,(R Z5400 u120 120),Z1579,Z1579⟩,⟨Z2463,Z6054,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R Z7647 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1009 84),(R Z4775 u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u100 Z1754 100),(R Z5512 u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2668,Z6442,Z2668,Z2668⟩⟩,⟨⟨Z387,Z4227,Z387,Z387⟩,⟨Z1177,(R Z4882 u127 127),Z1177,Z1177⟩,⟨(R u7 Z1981 7),(R Z5642 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z6791 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z574,Z4383,Z574,Z574⟩,⟨Z1379,Z5275,Z1379,Z1379⟩,⟨Z2207,(R (R Z5799 u107 107) u120 120),Z2207,Z2207⟩,⟨Z3357,Z7025,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7421 u80 80),(R u65 Z31 65)⟩,⟨Z864,Z4622,Z864,Z864⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5426,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6134,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u78 Z291 78),Z3881,(R Z7734 u28 28),(R u78 Z291 78)⟩,⟨(R Z1046 u53 53),(R Z4804 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u100 Z1845 100),(R Z5550 u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u117 Z2757 117),Z6522,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z440,Z4259,Z440,Z440⟩,⟨Z1222,Z5193,Z1222,Z1222⟩,⟨(R u71 Z2019 71),(R (R Z5724 u107 107) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R Z6891 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4439,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1428 84),(R Z5295 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2295,Z5821,Z2295,Z2295⟩,⟨Z3415,(R Z7134 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R Z7455 u80 80),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),Z4666,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1663 1),(R Z5464 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u118 118),Z6286,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z319 71),Z4010,Z7779,(R u71 Z319 71)⟩,⟨Z1088,Z4830,Z1088,Z1088⟩,⟨Z1871,(R Z5578 u120 120),Z1871,Z1871⟩,⟨Z2830,Z6598,Z2830,Z2830⟩⟩,⟨⟨Z482,Z4295,Z482,Z482⟩,⟨Z1282,(R Z5219 u120 120),Z1282,Z1282⟩,⟨Z2071,(R (R Z5751 u120 120) u127 127),Z2071,Z2071⟩,⟨(R Z3123 u108 108),Z6921,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u78 Z696 78),Z4527,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5324 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z5846 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,Z7225,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3752,(R Z7590 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),(R Z4698 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1729,Z5488,Z1729,Z1729⟩,⟨Z2646,(R Z6362 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z336 7),Z4191,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z4862,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1927 54),(R Z5616 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2890 54),Z6731,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z540,Z4343,Z540,Z540⟩,⟨Z1358,(R Z5246 u127 127),Z1358,Z1358⟩,⟨Z2136,(R Z5776 u120 120),Z2136,Z2136⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),Z4562,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1535 126),(R Z5373 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2418,Z5962,Z2418,Z2418⟩,⟨Z3524,Z7292,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z7365,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z4599 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1584,(R Z5405 u120 120),Z1584,Z1584⟩,⟨(R (R Z2502 u80 80) u108 108),Z6074,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3837,Z7657,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4781 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1763,(R Z5518 u120 120),Z1763,Z1763⟩,⟨(R (R Z2691 u20 20) u36 36),Z6458,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z398 1),Z4232,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,Z4887,Z1196,Z1196⟩,⟨(R u7 Z1990 7),(R Z5650 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z593 u80 80),Z4392,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1388,(R Z5279 u107 107),Z1388,Z1388⟩,⟨(R u44 Z2248 44),(R (R Z5804 u107 107) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3375,Z7035,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7435 u80 80),Z35⟩,⟨(R Z885 u20 20),Z4631,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1634,Z5433,Z1634,Z1634⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6174 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3885,(R Z7739 u28 28),(R u7 Z302 7)⟩,⟨(R u117 Z1053 117),Z4811,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z1851 100),(R Z5557 u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6538 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z462 u14 14),Z4274,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1239 57),Z5200,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,Z5730,Z2030,Z2030⟩,⟨(R u121 Z3048 121),Z6895,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4447,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1432,(R Z5300 u120 120),Z1432,Z1432⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5827 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,Z7176,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R Z7472 u80 80),(R u65 Z67 65)⟩,⟨Z917,Z4674,Z917,Z917⟩,⟨(R u1 Z1675 1),Z5468,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z6306 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),Z4019,Z7789,(R u71 Z324 71)⟩,⟨Z1108,Z4836,Z1108,Z1108⟩,⟨(R Z1897 u53 53),(R (R Z5585 u120 120) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2843,Z6642,Z2843,Z2843⟩⟩,⟨⟨Z486,(R Z4310 u127 127),Z486,Z486⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5227,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),(R Z5756 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),Z6926,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4535,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1475,Z5334,Z1475,Z1475⟩,⟨(R u126 Z2386 126),(R Z5854 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,(R Z7250 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3757,(R Z7595 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R Z4707 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1738 u36 36),Z5494,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2655,Z6378,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),Z4203,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z4867 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z1940 54),(R Z5623 u107 107),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z2940 57),Z6751,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4351,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1365 u28 28),Z5261,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2171,Z5781,Z2171,Z2171⟩,⟨Z3322,Z6989,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z746 71),Z4567,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5382 u107 107),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2425,Z5986,Z2425,Z2425⟩,⟨Z3547,Z7320,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,Z7338,(R u1 Z5 1)⟩,⟨Z764,(R Z4579 u120 120),Z764,Z764⟩,⟨Z1554,(R (R Z5389 u107 107) u127 127),Z1554,Z1554⟩,⟨(R (R Z2450 u107 107) u127 127),Z6006,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3795,Z7604,(R u84 Z181 84)⟩,⟨(R u84 Z1002 84),(R (R Z4726 u120 120) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1744,Z5501,Z1744,Z1744⟩,⟨Z2660,Z6406,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z361 71),Z4215,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R Z4873 u107 107) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1963,Z5632,Z1963,Z1963⟩,⟨(R u121 Z2949 121),Z6761,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z551,Z4362,Z551,Z551⟩,⟨Z1372,(R Z5267 u127 127),Z1372,Z1372⟩,⟨(R Z2188 u108 108),(R Z5789 u107 107),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3333,Z7003,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3611,Z7390,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R (R Z4610 u107 107) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1601 u127 127),(R Z5411 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2507,Z6102,Z2507,Z2507⟩⟩,⟨⟨(R Z268 u14 14),Z3861,(R Z7692 u28 28),(R Z268 u14 14)⟩,⟨(R u84 Z1018 84),Z4793,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1789 u36 36),(R Z5539 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2700 100),Z6486,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4244 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1206,(R Z4893 u127 127),Z1206,Z1206⟩,⟨(R u7 Z1997 7),(R Z5714 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),Z6884,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4411 u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1393,Z5285,Z1393,Z1393⟩,⟨(R u44 Z2258 44),(R (R Z5810 u107 107) u127 127),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3384,(R Z7073 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R (R Z7446 u28 28) u80 80),(R u1 Z40 1)⟩,⟨Z895,(R Z4647 u127 127),Z895,Z895⟩,⟨(R Z1653 u80 80),(R Z5440 u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u54 Z2572 54),Z6198,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z309 7),Z3984,(R Z7753 u28 28),(R u7 Z309 7)⟩,⟨Z1070,(R Z4817 u107 107),Z1070,Z1070⟩,⟨(R u100 Z1863 100),Z5566,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6562 u28 28),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u78 Z473 78),Z4284,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1270 121),(R Z5207 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2055 u36 36),(R Z5740 u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3102,Z6905,Z3102,Z3102⟩⟩,⟨⟨Z651,(R Z4466 u127 127),Z651,Z651⟩,⟨(R u84 Z1438 84),(R Z5310 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2334,(R (R Z5836 u120 120) u127 127),Z2334,Z2334⟩,⟨Z3441,(R Z7199 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z87,Z3729,(R Z7491 u28 28),Z87⟩,⟨(R Z941 u20 20),(R Z4684 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5474 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2630,(R Z6326 u80 80),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z329 71),Z4031,Z7846,(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),Z4852,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1905 117),(R Z5607 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2864 117),Z6670,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z509,Z4327,Z509,Z509⟩,⟨Z1328,(R Z5234 u127 127),Z1328,Z1328⟩,⟨(R u57 Z2100 57),Z5763,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6940 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4546,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1495 u125 125),Z5346,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5862 u127 127),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3503,Z7258,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z7350,(R u1 Z12 1)⟩,⟨(R Z779 u14 14),(R Z4587 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1563,(R Z5396 u127 127),Z1563,Z1563⟩,⟨Z2454,Z6030,Z2454,Z2454⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3821,(R Z7633 u28 28),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1006 84),Z4770,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1751 100),(R Z5508 u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2664,Z6422,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z367 71),Z4223,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z4877,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1975 u118 118),Z5638,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2955 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u44 Z559 44),Z4372,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1376,Z5271,Z1376,Z1376⟩,⟨(R u44 Z2196 44),(R Z5794 u107 107),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3352,Z7021,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R (R Z7413 u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4618 u107 107) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1605 u127 127),(R Z5422 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2535 121),Z6122,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z288 78),Z3868,Z7717,(R u78 Z288 78)⟩,⟨(R u84 Z1022 84),Z4799,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z1794 100),Z5544,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u84 Z2707 84),Z6502,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4251 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),(R Z4901 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2013 71),(R Z5719 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),Z6888,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4430,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1425 84),Z5290,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5817,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3390,Z7112,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R (R Z7451 u28 28) u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),Z4655,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1657 u80 80),Z5458,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2584 u58 58),Z6222,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3996,(R Z7767 u28 28),(R u7 Z316 7)⟩,⟨(R u54 Z1080 54),(R Z4825 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5574 u120 120),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6578,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u78 Z479 78),Z4291,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1277 121),Z5212,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2061 100),Z5745,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3119,Z6916,Z3119,Z3119⟩⟩,⟨⟨(R u78 Z686 78),(R Z4519 u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1447,Z5317,Z1447,Z1447⟩,⟨(R Z2344 u125 125),(R Z5842 u127 127),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,Z7218,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R Z7578 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),Z4688,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1704 65),Z5481,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,Z6350,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z333 71),(R Z4046 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R Z4859 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1919,Z5612,Z1919,Z1919⟩,⟨Z2884,Z6710,Z2884,Z2884⟩⟩,⟨⟨Z519,(R Z4335 u107 107),Z519,Z519⟩,⟨Z1339,Z5239,Z1339,Z1339⟩,⟨(R u121 Z2126 121),Z5772,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),(R Z6972 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4556 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z5367,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2407,(R (R Z5872 u120 120) u127 127),Z2407,Z2407⟩,⟨Z3519,Z7276,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R Z7359 u28 28),(R u1 Z16 1)⟩,⟨Z811,(R Z4595 u107 107),Z811,Z811⟩,⟨Z1580,Z5401,Z1580,Z1580⟩,⟨(R u44 Z2472 44),Z6058,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R Z7649 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z4776,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1755,Z5514,Z1755,Z1755⟩,⟨Z2671,Z6446,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z389 1),Z4228,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z4883,Z1182,Z1182⟩,⟨(R u7 Z1984 7),(R Z5644 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z6808 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z575,(R Z4386 u107 107),Z575,Z575⟩,⟨Z1384,(R Z5276 u127 127),Z1384,Z1384⟩,⟨(R u44 Z2243 44),(R Z5800 u107 107),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3359,Z7026,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R Z7424 u28 28) u80 80),(R u65 Z32 65)⟩,⟨Z873,Z4623,Z873,Z873⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5428 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6138,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z292,Z3882,(R Z7735 u28 28),Z292⟩,⟨(R Z1047 u53 53),Z4805,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u100 Z1847 100),(R Z5552 u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u117 Z2758 117),Z6526,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z450,Z4263,Z450,Z450⟩,⟨(R u84 Z1225 84),Z5194,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2021 71),Z5725,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z6892,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4442,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1429 84),Z5296,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2308,(R Z5822 u127 127),Z2308,Z2308⟩,⟨Z3417,Z7143,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R Z7456 u80 80),(R u65 Z64 65)⟩,⟨Z907,Z4668,Z907,Z907⟩,⟨(R u1 Z1666 1),Z5465,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,(R Z6294 u80 80),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z320 71),Z4011,Z7780,(R u71 Z320 71)⟩,⟨(R u54 Z1089 54),Z4831,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1873,Z5579,Z1873,Z1873⟩,⟨Z2832,Z6622,Z2832,Z2832⟩⟩,⟨⟨(R u78 Z483 78),(R Z4302 u120 120),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1288,(R Z5221 u127 127),Z1288,Z1288⟩,⟨(R u100 Z2074 100),(R Z5752 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3200 126),(R Z6922 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4530,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5326 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z5850 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,Z7241,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3753,(R Z7591 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),(R Z4699 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1734 u36 36),Z5489,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2649,Z6366,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z337 7),Z4194,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z4863,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,(R Z5617 u107 107),Z1928,Z1928⟩,⟨(R u54 Z2891 54),(R Z6733 u80 80),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R Z541 u107 107),Z4346,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1362 u28 28),Z5258,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2140 44),Z5777,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3318,Z6979,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),Z4563,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5375,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2420,(R Z5970 u80 80),Z2420,Z2420⟩,⟨Z3525,(R Z7295 u80 80),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7367,(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R Z4600 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1585,Z5406,Z1585,Z1585⟩,⟨(R (R Z2503 u80 80) u108 108),Z6078,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,Z7680,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1014 84),Z4782,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1765,Z5519,Z1765,Z1765⟩,⟨(R (R Z2692 u20 20) u36 36),Z6462,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z402 1),Z4235,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1197,(R Z4888 u127 127),Z1197,Z1197⟩,⟨(R u7 Z1992 7),(R (R Z5651 u120 120) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6853,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4394,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1389,(R Z5280 u107 107),Z1389,Z1389⟩,⟨(R u44 Z2249 44),(R Z5805 u107 107),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3376,(R Z7038 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R Z7439 u80 80),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z4637 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1637,(R Z5434 u107 107),Z1637,Z1637⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6182,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3886,(R Z7740 u28 28),(R u7 Z304 7)⟩,⟨(R u117 Z1056 117),(R Z4812 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z1854 100),(R (R Z5558 u107 107) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6542 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z467 78),Z4275,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1242 57),Z5201,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,Z5732,Z2038,Z2038⟩,⟨(R u121 Z3059 121),Z6896,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4451,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1434 84),Z5301,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5829 u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3425,(R Z7191 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R Z7481 u80 80),(R u65 Z68 65)⟩,⟨Z932,Z4675,Z932,Z932⟩,⟨(R u65 Z1689 65),(R Z5470 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R (R Z6310 u28 28) u80 80),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z325 71),Z4022,Z7794,(R u71 Z325 71)⟩,⟨Z1114,(R Z4837 u127 127),Z1114,Z1114⟩,⟨Z1899,(R Z5586 u127 127),Z1899,Z1899⟩,⟨(R Z2848 u53 53),Z6646,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z490,(R Z4311 u127 127),Z490,Z490⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5228,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R (R Z5758 u107 107) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),Z6929,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4541 u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1481,Z5335,Z1481,Z1481⟩,⟨(R u126 Z2388 126),Z5855,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3491,(R Z7252 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R Z7596 u28 28),(R Z163 u36 36)⟩,⟨(R u84 Z998 84),(R Z4721 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1739 100),(R Z5496 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2656,Z6390,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),Z4210,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z4868 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1951,(R (R Z5624 u107 107) u127 127),Z1951,Z1951⟩,⟨(R u57 Z2941 57),Z6753,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z546,(R Z4357 u120 120),Z546,Z546⟩,⟨(R Z1366 u28 28),Z5262,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2183 u108 108),(R Z5782 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3323,(R Z6994 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z748 71),Z4568,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1544 126),(R Z5383 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2429,(R Z5990 u28 28),Z2429,Z2429⟩,⟨Z3548,(R Z7322 u28 28),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,Z7340,(R u1 Z6 1)⟩,⟨Z775,Z4582,Z775,Z775⟩,⟨Z1557,Z5390,Z1557,Z1557⟩,⟨(R Z2451 u127 127),Z6018,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u100 Z182 100),Z3799,Z7615,(R u100 Z182 100)⟩,⟨(R u84 Z1003 84),(R (R Z4727 u120 120) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1746,(R Z5502 u127 127),Z1746,Z1746⟩,⟨Z2661,(R Z6410 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z363 71),Z4216,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z4874 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1971 u118 118),Z5633,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2951 121),Z6762,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4366 u127 127),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1373,(R Z5268 u107 107),Z1373,Z1373⟩,⟨(R u44 Z2191 44),(R Z5790 u107 107),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3339,Z7006,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,Z7391,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4611 u107 107) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1602 u127 127),(R Z5415 u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2509 57),(R Z6110 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z269 u14 14),Z3862,(R Z7694 u28 28),(R Z269 u14 14)⟩,⟨(R u84 Z1019 84),Z4794,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1790 u36 36),Z5540,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u84 Z2701 84),Z6490,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R Z4895 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5716 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z6885,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,(R Z4419 u127 127),Z599,Z599⟩,⟨Z1421,Z5286,Z1421,Z1421⟩,⟨(R u44 Z2261 44),(R (R Z5814 u107 107) u120 120),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3385,(R Z7097 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R (R Z7447 u28 28) u80 80),(R u1 Z41 1)⟩,⟨Z897,Z4650,Z897,Z897⟩,⟨Z1654,Z5441,Z1654,Z1654⟩,⟨(R u54 Z2573 54),Z6202,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z310 7),Z3986,(R Z7760 u28 28),(R u7 Z310 7)⟩,⟨Z1076,Z4819,Z1076,Z1076⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5569 u120 120),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6566 u28 28),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z476,Z4285,Z476,Z476⟩,⟨(R u121 Z1271 121),Z5208,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2056 u36 36),Z5741,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3104,Z6908,Z3104,Z3104⟩⟩,⟨⟨(R u78 Z683 78),(R Z4467 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1439,(R (R Z5311 u120 120) u127 127),Z1439,Z1439⟩,⟨Z2336,(R Z5837 u127 127),Z2336,Z2336⟩,⟨Z3443,(R Z7200 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3732,(R Z7502 u28 28),Z88⟩,⟨(R Z942 u20 20),Z4685,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1700 65),(R (R Z5478 u107 107) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z6330 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),(R Z4038 u120 120),Z7847,(R u71 Z330 71)⟩,⟨(R Z1128 u118 118),Z4853,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u117 Z1909 117),(R Z5608 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6678,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z514,Z4330,Z514,Z514⟩,⟨Z1336,Z5236,Z1336,Z1336⟩,⟨(R u121 Z2115 121),(R Z5765 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6947,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4547,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1496 u125 125),(R Z5349 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,(R Z5866 u120 120),Z2401,Z2401⟩,⟨Z3505,Z7262,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,(R Z7353 u28 28),(R u1 Z13 1)⟩,⟨(R Z780 u14 14),(R Z4590 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1566,Z5397,Z1566,Z1566⟩,⟨(R u44 Z2459 44),(R Z6042 u80 80),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3823,(R Z7645 u28 28),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1007 84),Z4773,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1752 100),Z5510,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2666,Z6426,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z370 71),Z4224,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z4878,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1976 u118 118),(R Z5640 u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2956 121),(R Z6784 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u44 Z561 44),Z4379,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1377,Z5272,Z1377,Z1377⟩,⟨(R u44 Z2198 44),(R Z5796 u107 107),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3353,Z7022,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7414 u80 80),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R Z4619 u107 107) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1606,Z5424,Z1606,Z1606⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6126,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z289,Z3875,Z7724,Z289⟩,⟨Z1023,Z4800,Z1023,Z1023⟩,⟨(R u100 Z1797 100),Z5545,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6506,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u65 Z431 65),Z4254,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),(R (R Z4902 u120 120) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2016 71),(R Z5720 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3030 57),Z6889,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4434 u107 107),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1426,(R Z5291 u127 127),Z1426,Z1426⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5818,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3412,(R Z7128 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R (R Z7452 u28 28) u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),(R Z4662 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1658 u80 80),(R Z5461 u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2602,Z6226,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z317 7),Z3999,(R Z7768 u28 28),(R u7 Z317 7)⟩,⟨Z1082,Z4828,Z1082,Z1082⟩,⟨(R (R u100 Z1869 100) u108 108),Z5575,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6590,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z480,Z4292,Z480,Z480⟩,⟨(R u121 Z1279 121),(R Z5213 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2067 100),(R Z5746 u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z3120 u108 108),Z6919,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4520 u107 107),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1461,Z5320,Z1461,Z1461⟩,⟨(R Z2345 u125 125),(R Z5844 u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3449,Z7220,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R Z7588 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R Z4690 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1706,Z5482,Z1706,Z1706⟩,⟨Z2644,Z6354,Z2644,Z2644⟩⟩,⟨⟨Z334,(R Z4047 u127 127),Z334,Z334⟩,⟨(R u7 Z1137 7),Z4860,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,(R Z5614 u120 120),Z1924,Z1924⟩,⟨Z2885,Z6713,Z2885,Z2885⟩⟩,⟨⟨Z522,Z4339,Z522,Z522⟩,⟨Z1340,Z5241,Z1340,Z1340⟩,⟨(R u121 Z2128 121),(R Z5773 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z6973,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4559,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1530 126),(R Z5370 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2411,Z5954,Z2411,Z2411⟩,⟨Z3521,Z7277,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R Z7360 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4596 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1581,(R Z5402 u127 127),Z1581,Z1581⟩,⟨Z2482,(R Z6062 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R Z7650 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1011 84),Z4777,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1756,Z5515,Z1756,Z1756⟩,⟨Z2677,Z6450,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z392 1),Z4230,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,Z4884,Z1184,Z1184⟩,⟨(R u7 Z1986 7),Z5645,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6815,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z580,(R Z4387 u107 107),Z580,Z580⟩,⟨Z1385,(R Z5277 u107 107),Z1385,Z1385⟩,⟨(R u44 Z2245 44),(R (R Z5801 u107 107) u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3372,Z7028,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R Z7431 u80 80),(R u65 Z33 65)⟩,⟨Z881,Z4627,Z881,Z881⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5429,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6146,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u78 Z293 78),Z3883,(R Z7736 u28 28),(R u78 Z293 78)⟩,⟨(R Z1049 u53 53),Z4806,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z1848 100),(R Z5553 u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u117 Z2761 117),Z6530,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z456,Z4270,Z456,Z456⟩,⟨(R Z1232 u120 120),Z5197,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2022 71),Z5726,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),Z6893,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4443,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1430,(R Z5297 u127 127),Z1430,Z1430⟩,⟨Z2310,(R Z5825 u120 120),Z2310,Z2310⟩,⟨Z3420,Z7158,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R Z7458 u80 80),(R u65 Z65 65)⟩,⟨Z909,(R Z4670 u127 127),Z909,Z909⟩,⟨(R u1 Z1672 1),Z5466,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u118 118),(R Z6298 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4014 u107 107),Z7781,(R u71 Z321 71)⟩,⟨Z1103,Z4832,Z1103,Z1103⟩,⟨Z1893,(R Z5580 u127 127),Z1893,Z1893⟩,⟨Z2834,Z6626,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z484 78),(R Z4303 u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1296,Z5222,Z1296,Z1296⟩,⟨(R Z2080 u120 120),(R Z5754 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3202 126),Z6923,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4531,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5327,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R (R Z5851 u120 120) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,Z7247,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,(R Z7592 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4702,Z958,Z958⟩,⟨(R Z1735 u36 36),(R Z5491 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2651,Z6370,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),Z4195,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z4865 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,(R Z5619 u107 107),Z1931,Z1931⟩,⟨Z2897,(R Z6738 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R Z543 u107 107),Z4347,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1363 u28 28),(R Z5259 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2151 44),(R Z5778 u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3319,Z6980,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),Z4564,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1539 126),Z5376,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2422,Z5974,Z2422,Z2422⟩,⟨Z3545,(R Z7301 u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7383,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4602 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1590,(R Z5407 u127 127),Z1590,Z1590⟩,⟨(R Z2504 u80 80),Z6090,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,(R Z7688 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1015 84),Z4788,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1782,Z5534,Z1782,Z1782⟩,⟨Z2694,Z6466,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z415 65),(R Z4241 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),Z4889,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5652 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6854,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4399,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1390,(R (R Z5282 u107 107) u120 120),Z1390,Z1390⟩,⟨(R u44 Z2252 44),(R (R Z5806 u107 107) u127 127),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3378,(R Z7043 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7442 u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R Z4639 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1641,Z5436,Z1641,Z1641⟩,⟨Z2560,Z6186,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),Z3955,(R Z7745 u28 28),(R u7 Z305 7)⟩,⟨(R u117 Z1058 117),Z4813,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z1856 100),Z5560,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6546 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z469,(R Z4278 u107 107),Z469,Z469⟩,⟨(R u57 Z1248 57),Z5202,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,(R Z5735 u120 120),Z2044,Z2044⟩,⟨(R (R Z3069 u107 107) u127 127),Z6898,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z638,(R Z4458 u120 120),Z638,Z638⟩,⟨(R u84 Z1435 84),(R Z5302 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5830,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,(R (R Z7192 u28 28) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R Z7482 u80 80),(R u65 Z69 65)⟩,⟨Z935,(R Z4681 u120 120),Z935,Z935⟩,⟨(R u65 Z1692 65),Z5471,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z6314 u80 80),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z326 71),Z4026,Z7796,(R u71 Z326 71)⟩,⟨(R Z1124 u118 118),Z4849,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1900 117),Z5602,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2850,Z6650,Z2850,Z2850⟩⟩,⟨⟨Z493,Z4315,Z493,Z493⟩,⟨Z1317,Z5229,Z1317,Z1317⟩,⟨(R u57 Z2091 57),(R Z5759 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3209 126),Z6930,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4542 u120 120),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1484,(R Z5339 u127 127),Z1484,Z1484⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5856 u127 127),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3498,(R Z7254 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3776,Z7598,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z999 84),(R Z4722 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1740 100),Z5497,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2657,Z6394,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z4211,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z4869 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1954,Z5625,Z1954,Z1954⟩,⟨(R u57 Z2946 57),(R Z6754 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z547,(R Z4358 u120 120),Z547,Z547⟩,⟨Z1368,Z5263,Z1368,Z1368⟩,⟨(R Z2185 u108 108),(R Z5786 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3325,(R Z6995 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z749 71),Z4570,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5384 u107 107),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2431,Z5994,Z2431,Z2431⟩,⟨Z3550,(R Z7333 u28 28),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,(R Z7343 u28 28),(R u1 Z7 1)⟩,⟨Z777,Z4584,Z777,Z777⟩,⟨Z1558,Z5391,Z1558,Z1558⟩,⟨(R (R Z2452 u107 107) u127 127),Z6022,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3800,Z7630,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1004 84),(R Z4730 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1749 100),(R Z5506 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2662,Z6414,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z364 71),(R Z4218 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R (R Z4875 u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1973 u118 118),(R Z5635 u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2952 121),Z6773,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4367 u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1374,Z5269,Z1374,Z1374⟩,⟨(R u44 Z2194 44),(R Z5791 u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3341,Z7016,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,Z7396,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4614 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1603 u127 127),Z5420,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2515 57),Z6114,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z270,Z3864,(R Z7695 u28 28),Z270⟩,⟨(R u84 Z1020 84),(R Z4796 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1791,(R Z5541 u127 127),Z1791,Z1791⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z6494 u28 28),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u65 Z427 65),Z4247,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z4896,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2010 71),(R Z5717 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R Z6886 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,Z4426,Z615,Z615⟩,⟨(R u84 Z1422 84),Z5287,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R (R Z5815 u107 107) u120 120) u127 127),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3386,Z7098,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R (R Z7448 u28 28) u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z4651,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1655 u80 80),Z5454,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2576,Z6206,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z314 7),Z3990,(R Z7761 u28 28),(R u7 Z314 7)⟩,⟨Z1077,Z4820,Z1077,Z1077⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5571 u127 127),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6570,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u78 Z477 78),Z4286,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1274 121),Z5209,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2057 100),(R Z5742 u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3115,Z6911,Z3115,Z3115⟩⟩,⟨⟨(R u78 Z684 78),Z4515,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1440 84),Z5313,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2339,(R Z5840 u120 120),Z2339,Z2339⟩,⟨Z3445,Z7208,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,Z7506,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z4686,Z943,Z943⟩,⟨(R u65 Z1701 65),(R Z5479 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,(R Z6338 u80 80),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z331 71),(R Z4039 u120 120),Z7852,(R u71 Z331 71)⟩,⟨Z1129,(R Z4856 u120 120),Z1129,Z1129⟩,⟨(R u117 Z1911 117),Z5610,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u54 Z2879 54),Z6702,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z515,Z4331,Z515,Z515⟩,⟨Z1337,Z5237,Z1337,Z1337⟩,⟨(R u121 Z2117 121),Z5768,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6961 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4551 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1497 u125 125),(R Z5351 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2402,(R (R Z5867 u120 120) u127 127),Z2402,Z2402⟩,⟨Z3506,Z7263,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,(R Z7356 u28 28),(R u1 Z14 1)⟩,⟨(R Z782 u14 14),(R Z4591 u107 107),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1574,Z5398,Z1574,Z1574⟩,⟨(R u44 Z2461 44),Z6046,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨Z194,Z3824,(R Z7646 u28 28),Z194⟩,⟨(R u84 Z1008 84),Z4774,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1753 100),Z5511,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2667,Z6438,Z2667,Z2667⟩⟩,⟨⟨(R Z386 u80 80),Z4226,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1175 71),(R Z4880 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,Z5641,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z6790 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4382,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1378,(R Z5274 u120 120),Z1378,Z1378⟩,⟨Z2202,(R Z5797 u107 107),Z2202,Z2202⟩,⟨Z3355,Z7024,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7418 u80 80),(R u65 Z30 65)⟩,⟨Z859,Z4621,Z859,Z859⟩,⟨Z1614,Z5425,Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R Z6130 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u78 Z290 78),Z3880,Z7730,(R u78 Z290 78)⟩,⟨Z1044,Z4803,Z1044,Z1044⟩,⟨(R Z1817 u107 107),(R Z5548 u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6510,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z436,Z4255,Z436,Z436⟩,⟨(R u84 Z1220 84),(R Z4903 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2018 71),(R (R Z5722 u107 107) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),Z6890,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z625,(R Z4435 u107 107),Z625,Z625⟩,⟨Z1427,Z5292,Z1427,Z1427⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5820 u120 120),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3413,(R Z7132 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R Z7454 u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),(R Z4663 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1659,(R Z5463 u127 127),Z1659,Z1659⟩,⟨(R Z2607 u118 118),Z6258,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z4006,Z7773,(R u71 Z318 71)⟩,⟨(R u54 Z1083 54),(R Z4829 u107 107),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5576 u127 127),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2825,Z6594,Z2825,Z2825⟩⟩,⟨⟨Z481,Z4294,Z481,Z481⟩,⟨(R u121 Z1280 121),Z5214,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2069 100),(R Z5750 u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3121 u108 108),Z6920,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u78 Z695 78),Z4523,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5322,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),Z5845,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3469,Z7224,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,(R Z7589 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),(R Z4691 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1712,(R Z5485 u120 120),Z1712,Z1712⟩,⟨Z2645,Z6358,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z335 7),Z4190,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z4861,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,Z5615,Z1925,Z1925⟩,⟨Z2888,Z6725,Z2888,Z2888⟩⟩,⟨⟨Z525,Z4342,Z525,Z525⟩,⟨Z1341,(R Z5244 u120 120),Z1341,Z1341⟩,⟨(R Z2131 u107 107),Z5774,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6975,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4561,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1533 126),Z5371,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2413,Z5958,Z2413,Z2413⟩,⟨Z3522,Z7284,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7361 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4598 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1582,Z5403,Z1582,Z1582⟩,⟨Z2488,Z6066,Z2488,Z2488⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,Z7654,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1012 84),Z4778,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1757,Z5516,Z1757,Z1757⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6454 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z396 1),Z4231,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1191,(R Z4886 u120 120),Z1191,Z1191⟩,⟨(R u7 Z1987 7),(R Z5646 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6839 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z586,Z4391,Z586,Z586⟩,⟨Z1386,(R Z5278 u107 107),Z1386,Z1386⟩,⟨(R u44 Z2246 44),(R Z5802 u107 107),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3373,Z7034,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R (R Z7434 u28 28) u80 80),(R u65 Z34 65)⟩,⟨Z882,Z4628,Z882,Z882⟩,⟨Z1633,Z5432,Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z6162,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,Z3884,(R Z7738 u28 28),Z296⟩,⟨Z1051,(R Z4810 u120 120),Z1051,Z1051⟩,⟨(R u100 Z1850 100),(R (R Z5556 u107 107) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u117 Z2764 117),(R Z6534 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4271,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1235,(R Z5199 u107 107),Z1235,Z1235⟩,⟨(R u71 Z2023 71),(R Z5729 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z6894,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4446,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1431 84),Z5298,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5826,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,Z7164,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R Z7459 u80 80),(R u65 Z66 65)⟩,⟨Z915,(R Z4671 u127 127),Z915,Z915⟩,⟨(R u1 Z1674 1),Z5467,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2612 u118 118),(R Z6302 u80 80),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z4017,Z7788,(R u71 Z322 71)⟩,⟨Z1105,(R Z4835 u120 120),Z1105,Z1105⟩,⟨(R Z1894 u53 53),(R Z5584 u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2842,Z6630,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z485 78),Z4306,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5224,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2083,(R Z5755 u107 107),Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z6925,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4532,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1473 u61 61),Z5333,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5852 u127 127),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3475,(R Z7248 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7594 u28 28),Z141⟩,⟨Z969,Z4703,Z969,Z969⟩,⟨(R Z1736 u36 36),(R Z5493 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2652,Z6374,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),Z4199,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z4866,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,(R (R Z5622 u107 107) u120 120),Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z6749 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z544 u107 107),Z4350,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1364 u28 28),Z5260,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5780 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z6981,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z745 71),Z4566,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1541 126),(R Z5379 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,Z5978,Z2423,Z2423⟩,⟨Z3546,(R Z7302 u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,Z7385,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4603 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1591,(R Z5409 u120 120),Z1591,Z1591⟩,⟨(R (R Z2505 u80 80) u108 108),Z6094,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,(R Z7690 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1016 84),(R Z4790 u107 107),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1787 u36 36),Z5535,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2695 100),Z6470,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4242 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1204 u20 20),(R Z4891 u120 120),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5708 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6866,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4403,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1391,(R Z5283 u107 107),Z1391,Z1391⟩,⟨(R u44 Z2254 44),(R (R Z5808 u107 107) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3380,Z7062,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R Z7443 u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R Z4640 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1643,Z5437,Z1643,Z1643⟩,⟨Z2564,Z6190,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z306 7),Z3982,(R Z7751 u28 28),(R u7 Z306 7)⟩,⟨(R u117 Z1064 117),Z4815,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 Z1857 100),(R Z5563 u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6550 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z470,(R Z4279 u107 107),Z470,Z470⟩,⟨(R u121 Z1265 121),(R Z5205 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2052 u36 36),(R Z5737 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3071,Z6899,Z3071,Z3071⟩⟩,⟨⟨Z641,(R Z4459 u120 120),Z641,Z641⟩,⟨Z1436,(R Z5304 u120 120),Z1436,Z1436⟩,⟨Z2323,(R Z5831 u127 127),Z2323,Z2323⟩,⟨Z3428,(R Z7193 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R Z7486 u80 80),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z4682 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5472 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6318 u80 80),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z327 71),Z4027,Z7830,(R u71 Z327 71)⟩,⟨(R Z1125 u118 118),(R Z4850 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1902,Z5603,Z1902,Z1902⟩,⟨(R Z2851 u53 53),Z6662,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z499,Z4319,Z499,Z499⟩,⟨Z1322,Z5230,Z1322,Z1322⟩,⟨(R u57 Z2095 57),(R (R Z5760 u107 107) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6931,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z705,(R Z4543 u120 120),Z705,Z705⟩,⟨Z1487,Z5342,Z1487,Z1487⟩,⟨(R u126 Z2391 126),(R Z5860 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,(R Z7255 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3784,Z7602,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1000 84),(R Z4723 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1741 100),(R Z5498 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2658,Z6398,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),Z4212,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z4870 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1955,Z5626,Z1955,Z1955⟩,⟨(R u57 Z2947 57),Z6755,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z548,(R Z4359 u120 120),Z548,Z548⟩,⟨Z1369,(R Z5265 u120 120),Z1369,Z1369⟩,⟨(R Z2186 u108 108),(R (R Z5787 u120 120) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3326,(R Z6999 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),Z4571,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5385 u107 107),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z5998,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3551,Z7334,Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37981 ok37981)
