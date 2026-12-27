import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s24771 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506547) (lf 57349) (lf 57349)) (node (lf 15503646887) (lf 14630649946) (lf 15503646887) (lf 15503646887)) (node (lf 55530505183301) (lf 1035947767908483158) (lf 55530505183301) (lf 55530505183301)) (lf 16712016101)) (node (node (lf 81000833945388945089052676) (lf 819749693805658123) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 7527091331768779194412) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 6493920523659648335884) (lf 7449747535) (lf 7449747535)) (lf 2007221)) (node (node (lf 12013756563) (lf 1144026463994478603) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 8412670159695316156468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2031828) (lf 8560172040397571784730) (lf 2031828) (lf 2031828)) (lf 3547567)) (node (node (lf 12819095703) (lf 119858847760436) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244535) (lf 9371927876426256826426) (lf 35738356244535) (lf 35738356244535)) (lf 6913040483) (lf 3424567))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 17046683760) (lf 12416491657) (lf 12416491657)) (node (lf 1026937276964839556) (lf 1117012562409291866) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 630829)) (node (node (lf 647215) (lf 918833285130780683) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 9371810775139363586092) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 6272631652368769122316) (lf 62127843418185) (lf 62127843418185)) (lf 16577781943)) (node (node (lf 1237015) (lf 1008926172627337306) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 1144013269855240244) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253801626) (lf 828755801064947750) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260687)) (node (node (lf 123158188531870) (lf 105565599039546) (lf 123158188531870) (lf 123158188531870)) (node (lf 140200686117023) (lf 981890279399964736) (lf 140200686117023) (lf 140200686117023)) (lf 57731139018789) (lf 3522881))) (node (node (node (lf 10000343173) (lf 704523) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 981884780365135900) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175202411205714526218) (lf 1103509461987557396) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 140203773452463)) (node (node (lf 3288473613) (lf 100063074762763) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 981879284283686956) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 7010456383720266088468) (lf 5839167571) (lf 5839167571)) (lf 1810621)) (node (node (lf 120409073901723) (lf 11543085084) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184567) (lf 9150503894947532996662) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 8560145030894435418160) (lf 69825364451415) (lf 69825364451415)) (lf 3391773)) (node (node (lf 55528894275619) (lf 13690830920) (lf 55528894275619) (lf 55528894275619)) (node (lf 175926223028272) (lf 125351842578504) (lf 175926223028272) (lf 175926223028272)) (lf 13208400238713586335782) (lf 3391829))) (node (node (node (lf 9740205138888510980100) (lf 98959536390155) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 125351037157404) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448837) (lf 7231979435594699227144) (lf 5436448837) (lf 5436448837)) (lf 679987)) (node (node (lf 14027071633) (lf 981890281211904064) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 8043618184630142189620) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 828753600967917590) (lf 14832804051) (lf 14832804051)) (lf 1153061708313116862)) (node (node (lf 2214846487) (lf 102266124582956) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276699) (lf 1144014369366868022) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818512) (lf 8560199081786545356862) (lf 193520556818512) (lf 193520556818512)) (lf 3162411)) (node (node (lf 99517413499013) (lf 123159530176596) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595480224) (lf 9371972922318135263308) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 62129454243941) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 12416508069) (lf 126458870415456) (lf 12416508069) (lf 12416508069)) (node (lf 97926681079912863791333380) (lf 1035953265466703958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040681643)) (node (node (lf 112711552835717) (lf 954857684640038923) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 9150404810258172526636) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 7453151215494289850380) (lf 14027448523) (lf 14027448523)) (lf 8121147479)) (node (node (lf 29139004465171) (lf 1008922871206674443) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437260579116744491030) (lf 8486484157588052852788) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909840411) (lf 7674593220167616217120) (lf 52232909840411) (lf 52232909840411)) (lf 3227913)) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 9371972912422530613306) (lf 69823216705591) (lf 69823216705591)) (lf 1876195) (lf 3391803))) (node (node (node (lf 1089541) (lf 1138716) (lf 1089541) (lf 1089541)) (node (lf 15637881009) (lf 981879282806915100) (lf 15637881009) (lf 15637881009)) (node (lf 1884354) (lf 1035953266137808996) (lf 1884354) (lf 1884354)) (lf 69826438291535)) (node (node (lf 1433745) (lf 1026919677798285323) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 8412634126500250615852) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901283135817486237712) (lf 828753600296828940) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 206716307161192)) (node (node (lf 10604437650) (lf 1144034160575987723) (lf 10604437650) (lf 10604437650)) (node (lf 135802505322663) (lf 8412553067204515938358) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853205) (lf 909828290939273254) (lf 14832853205) (lf 14832853205)) (lf 3227925)) (node (node (lf 2617548835) (lf 12483166266) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 9371972915721065496640) (lf 140200551866543) (lf 140200551866543)) (lf 125909316706469) (lf 3424585))) (node (node (node (lf 11074117765) (lf 15033524320) (lf 11074117765) (lf 11074117765)) (node (lf 11745452195) (lf 102262098051100) (lf 11745452195) (lf 11745452195)) (node (lf 120410282221763) (lf 6272586614173472079880) (lf 120410282221763) (lf 120410282221763)) (lf 7584210993)) (node (node (lf 5435957257) (lf 954865381221548043) (lf 5435957257) (lf 5435957257)) (node (lf 3557187603) (lf 9150611975841031946284) (lf 3557187603) (lf 3557187603)) (node (lf 5839151171) (lf 6493992585651732906004) (lf 5839151171) (lf 5839151171)) (lf 1720444884563640414)) (node (node (lf 981886983952621706) (lf 12885426204) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16711622837) (lf 9371900852629469298742) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 936853188446388286) (lf 123710025195727) (lf 123710025195727)) (lf 3178785)) (node (node (lf 10773132750418740527108) (lf 15301640264) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691421873) (lf 136347495825480) (lf 106115691421873) (lf 106115691421873)) (lf 16040927463) (lf 3424599))) (node (node (node (lf 1138699) (lf 112155286536203) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 1117012562409111580) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 7453367386077380771848) (lf 114912724082829) (lf 114912724082829)) (lf 2007251)) (node (node (lf 1543675923) (lf 1144019866924613643) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 8043645206227906461748) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832804037) (lf 7010483408616565243930) (lf 14832804037) (lf 14832804037)) (lf 17249067201)) (node (node (lf 4228112411) (lf 116559775957036) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844221082) (lf 8412580091001303466042) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321437) (lf 7674755369545411149892) (lf 15101321437) (lf 15101321437)) (lf 3178801)) (node (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (node (lf 5033730115) (lf 981901274516242516) (lf 5033730115) (lf 5033730115)) (lf 62129454243913) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 126459138850916) (lf 11879637129) (lf 11879637129)) (node (lf 125908377247941) (lf 139646433362006) (lf 125908377247941) (lf 125908377247941)) (lf 15973564586)) (node (node (lf 918828891648401546) (lf 1008900880973791243) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702695) (lf 8412553061706957799468) (lf 11879702695) (lf 11879702695)) (node (lf 1695947) (lf 8781316788803793485836) (lf 1695947) (lf 1695947)) (lf 8523800631)) (node (node (lf 117110136283283) (lf 116555749425163) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503480342) (lf 1008905280094470196) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558295504352788506) (lf 1044936279357980704) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178765)) (node (node (lf 10625612834976808796176) (lf 116560447045686) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405495) (lf 8412634137495366893632) (lf 106115691405495) (lf 106115691405495)) (lf 15504007363) (lf 3244351))) (node (node (node (lf 4630585349) (lf 12214951990) (lf 4630585349) (lf 4630585349)) (node (lf 1044936280432230564) (lf 864790088797028380) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535120437257) (lf 1144039658134306916) (lf 44535120437257) (lf 44535120437257)) (lf 110621361578709332299202606)) (node (node (lf 1695883) (lf 1144013269854748683) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333678096) (lf 8265096202707324796972) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556881) (lf 882806691430170636) (lf 123709085556881) (lf 123709085556881)) (lf 16712130745)) (node (node (lf 1269787) (lf 1035953267949748324) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 8043645207327418089526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 1071957877524906022) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 11476967587) (lf 12885606464) (lf 11476967587) (lf 11476967587)) (node (lf 7084410014100092207262) (lf 1035940071326974024) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 9003056068993060733092) (lf 3244363))) (node (node (node (lf 13221798021) (lf 917511) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 105560632983580) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 8559982879317617229832) (lf 14698537163) (lf 14698537163)) (lf 7584161873)) (node (node (lf 9731940489) (lf 102262098051083) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 1116987273641852972) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 828759098391920660) (lf 14295916691) (lf 14295916691)) (lf 141304358887615)) (node (node (lf 18143888236557) (lf 15033171996) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 8412697182392592056374) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 936856486981271620) (lf 140202833862815) (lf 140202833862815)) (lf 3227941)) (node (node (lf 15369281699) (lf 116561923440716) (lf 15369281699) (lf 15369281699)) (node (lf 106115691323553) (lf 9150539935839179931724) (lf 106115691323553) (lf 106115691323553)) (lf 131407143526567) (lf 3440987))) (node (node (node (lf 614411) (lf 119856096296988) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 139646433361948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769924) (lf 8191291192222633558024) (lf 990906280989769924) (lf 990906280989769924)) (lf 2023603)) (node (node (lf 5570224147) (lf 954875276826345483) (lf 5570224147) (lf 5570224147)) (node (lf 103915996995733) (lf 1035926877187407924) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002017000365523092) (lf 828753601236353050) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1157564758855778496)) (node (node (lf 6375858207) (lf 11543642156) (lf 6375858207) (lf 6375858207)) (node (lf 12953559227) (lf 8265096210403906191418) (lf 12953559227) (lf 12953559227)) (node (lf 123710025113761) (lf 8560226109981379395658) (lf 123710025113761) (lf 123710025113761)) (lf 3309873)) (node (node (lf 10847144907794593103878) (lf 15301640278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235326147) (lf 1008922872280514644) (lf 15235326147) (lf 15235326147)) (lf 66527500738633) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 15637733513) (lf 15435956326) (lf 15637733513) (lf 15637733513)) (node (lf 1026937276964839618) (lf 8486529214475047567450) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 925773)) (node (node (lf 253963) (lf 1144008871808172043) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 8043645201829859950636) (lf 12819226795) (lf 12819226795)) (node (lf 1958095) (lf 7010456379322219577356) (lf 1958095) (lf 1958095)) (lf 16712130791)) (node (node (lf 116560313360530) (lf 7516897291) (lf 116560313360530) (lf 116560313360530)) (node (lf 105015777091735) (lf 9371972909123995729972) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 7453250307880231714852) (lf 122610245066907) (lf 122610245066907)) (lf 3326221)) (node (node (lf 123708011454623) (lf 126456051843126) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691372719) (lf 8412670166292385923136) (lf 106115691372719) (lf 106115691372719)) (lf 1876069) (lf 3375425))) (node (node (node (lf 2483200005) (lf 1138760) (lf 2483200005) (lf 2483200005)) (node (lf 1044936280432214152) (lf 98963563118620) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1477237857281671176) (lf 1103463281961631756) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 16040911023)) (node (node (lf 927837191354318986) (lf 954863182198259723) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12953460909) (lf 1035922479141011500) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322190992) (lf 8560145011103226118156) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 9445854497302812360888)) (node (node (lf 85231410240267290920763402) (lf 1144039658134208523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1044936280029069354) (lf 69825498701915) (lf 69825498701915)) (lf 3195163)) (node (node (lf 12013887651) (lf 126456722931776) (lf 12013887651) (lf 12013887651)) (node (lf 9371810785588483047582) (lf 125351037157448) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 61029942616103) (lf 3244369))) (node (node (node (lf 319495) (lf 16644137080) (lf 319495) (lf 319495)) (node (lf 3020251173) (lf 1035940071326973980) (lf 3020251173) (lf 3020251173)) (node (lf 44535388921925) (lf 855785093397463048) (lf 44535388921925) (lf 44535388921925)) (lf 974931)) (node (node (lf 10805715081) (lf 918839882200645643) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 8043600170231632674868) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647172) (lf 8560145015501272629268) (lf 186922681647172) (lf 186922681647172)) (lf 140203773386943)) (node (node (lf 1279039888305635340) (lf 16643981340) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 9371954895824997842998) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1144037465621381278) (lf 1044949475108126800) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3227943)) (node (node (lf 15369347237) (lf 125358016593996) (lf 15369347237) (lf 15369347237)) (node (lf 141300197630113) (lf 9150593979034708475980) (lf 141300197630113) (lf 141300197630113)) (lf 16040911015) (lf 3342687))) (node (node (node (lf 1663115) (lf 7516422155) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 8412526040109193527340) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 5903624713299868942348) (lf 990906280989720716) (lf 990906280989720716)) (lf 1108019663920054450)) (node (node (lf 14161191059) (lf 1035940073810214988) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 8486421107193269551156) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950549) (lf 7453277323980437848090) (lf 16711950549) (lf 16711950549)) (lf 3318163)) (node (node (lf 14966595743) (lf 12080185396) (lf 14966595743) (lf 14966595743)) (node (lf 12953559213) (lf 981886979388653626) (lf 12953559213) (lf 12953559213)) (lf 15101206689) (lf 3506485)) (node (node (lf 12282290339) (lf 17046683734) (lf 12282290339) (lf 12282290339)) (node (lf 14161633475) (lf 9371972926716181774420) (lf 14161633475) (lf 14161633475)) (lf 13282196226605860044872) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 136354072559706) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042054213) (lf 119854284357718) (lf 55531042054213) (lf 55531042054213)) (lf 136355080093924)) (node (node (lf 81000834017446539126980612) (lf 837764092583575563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 8043600165833586163756) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 828743704692031500) (lf 6375989323) (lf 6375989323)) (lf 2023543)) (node (node (lf 14161240211) (lf 116554004594699) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 954862084565925940) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2031840) (lf 8560199061995336056858) (lf 2031840) (lf 2031840)) (lf 3383707)) (node (node (lf 14966579351) (lf 125356405981236) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956091) (lf 9371954898024021098554) (lf 69823350956091) (lf 69823350956091)) (lf 6913024067) (lf 3473719))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 15637880997) (lf 139654620758136) (lf 15637880997) (lf 15637880997)) (node (lf 15503843523) (lf 1144034160576168026) (lf 15503843523) (lf 15503843523)) (lf 1957999)) (node (node (lf 81605370723245044590002182) (lf 954862082686615563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 94563771940908) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 7010501415318493364236) (lf 62128917192781) (lf 62128917192781)) (lf 1144050661371723958)) (node (node (lf 10256632915856606773254) (lf 1026940568519524363) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 7822257256844736544822) (lf 105015642841255) (lf 105015642841255)) (node (lf 990912328639266970) (lf 828759099599880230) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293455)) (node (node (lf 1008911880453079184) (lf 12482838586) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015911309487) (lf 9150566950839874437184) (lf 105015911309487) (lf 105015911309487)) (lf 6778560549) (lf 3547567))) (node (node (node (lf 11074084997) (lf 14630469643) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 100063074762780) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500821782538) (lf 134702523793446) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1144045712428351662)) (node (node (lf 5435957261) (lf 1116992771199516683) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 9150566939844758159404) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 7453178241490100633620) (lf 6107603027) (lf 6107603027)) (lf 140753864720572)) (node (node (lf 120409073868947) (lf 12080021532) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622839) (lf 8412670160794827784246) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451407) (lf 8560199074089963962416) (lf 69825364451407) (lf 69825364451407)) (lf 3440925)) (node (node (lf 29140078338053) (lf 14227767368) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028256) (lf 1117018059967332424) (lf 175926223028256) (lf 175926223028256)) (lf 131407277777123) (lf 3424597))) (node (node (node (lf 1188989885118226438) (lf 100059182235659) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 103915460059301) (lf 7516897308) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 7674701293364533772296) (lf 44535388872717) (lf 44535388872717)) (lf 1666396739890462770)) (node (node (lf 14027202705) (lf 1008911876090232843) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 8486340042399976734772) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916741) (lf 1044936278686892054) (lf 14295916741) (lf 14295916741)) (lf 1148553160883421374)) (node (node (lf 4228128799) (lf 105564659515436) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 9372062982216054931510) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818464) (lf 8191291221909447508030) (lf 193520556818464) (lf 193520556818464)) (lf 3195179)) (node (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933327044768) (lf 1035940071998275660) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 66527500755045) (lf 3539297)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 11208532105) (lf 15033303136) (lf 11208532105) (lf 11208532105)) (node (lf 117111747289283) (lf 125351842578518) (lf 117111747289283) (lf 117111747289283)) (lf 15235375275)) (node (node (lf 774698310208405636) (lf 94563771711499) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 9371765739143089799212) (lf 7449468967) (lf 7449468967)) (node (lf 1712335) (lf 7674512144379207122956) (lf 1712335) (lf 1712335)) (lf 8121147447)) (node (node (lf 29139004465157) (lf 1008922874092453972) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512784544503578662) (lf 981883682330198068) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 828759099197227040) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260681)) (node (node (lf 35736342749213) (lf 139650057355316) (lf 35736342749213) (lf 35736342749213)) (node (lf 96111964126363120197550110) (lf 1144016568390123578) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15369789635) (lf 3440955))) (node (node (node (lf 872488965) (lf 11543085067) (lf 872488965) (lf 872488965)) (node (lf 15637815433) (lf 1026915279751708700) (lf 15637815433) (lf 15637815433)) (node (lf 1884366) (lf 9150621013826612281444) (lf 1884366) (lf 1884366)) (lf 69826438291503)) (node (node (lf 1695889) (lf 98963563118599) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 918828889500385324) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487312) (lf 828755799320117260) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 25233924214)) (node (node (lf 12215050386) (lf 1026943867054456843) (lf 12215050386) (lf 12215050386)) (node (lf 135802505322647) (lf 837769593765707830) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853197) (lf 936849888703545382) (lf 14832853197) (lf 14832853197)) (lf 3162391)) (node (node (lf 2885984291) (lf 136351925076026) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866527) (lf 1144019866925006912) (lf 140200551866527) (lf 140200551866527)) (lf 128108474179749) (lf 3457353))) (node (node (node (lf 13221601413) (lf 15301640203) (lf 13221601413) (lf 13221601413)) (node (lf 12550791339) (lf 1144016568389681180) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 7231817306008113594376) (lf 13758980291) (lf 13758980291)) (lf 62129856913489)) (node (node (lf 3288604689) (lf 102260353220619) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 9371972904725949218860) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 828752501322055700) (lf 6107586627) (lf 6107586627)) (lf 1720444884563640382)) (node (node (lf 981886983751221386) (lf 589852) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711688377) (lf 981884780365398070) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 999903583229689918) (lf 140202833862875) (lf 140202833862875)) (lf 3211553)) (node (node (lf 10773348923200854310916) (lf 15435874376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691421857) (lf 139646433361992) (lf 106115691421857) (lf 106115691421857)) (lf 16577798375) (lf 3490135))) (node (node (node (lf 106507) (lf 116553869918219) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 1035953265466703900) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 8191237149027105013768) (lf 112713566560397) (lf 112713566560397)) (lf 2007219)) (node (node (lf 1812111379) (lf 125353654517832) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 8412580087702768582708) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832803989) (lf 828752501724708890) (lf 14832803989) (lf 14832803989)) (lf 17249018081)) (node (node (lf 6375596059) (lf 119858310889516) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844155546) (lf 864793390553235514) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321425) (lf 8560199085085080240196) (lf 15101321425) (lf 15101321425)) (lf 3211569)) (node (node (lf 56628540137507) (lf 139652204838996) (lf 56628540137507) (lf 56628540137507)) (node (lf 1614019) (lf 9150566961834990714964) (lf 1614019) (lf 1614019)) (lf 66527500755017) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 15637815463) (lf 15301738596) (lf 15637815463) (lf 15637815463)) (node (lf 117111747289221) (lf 8412724223781565628506) (lf 117111747289221) (lf 117111747289221)) (lf 15168258218)) (node (node (lf 918828891447050372) (lf 1026915279751708683) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819243183) (lf 837764096207568940) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 6051225687487578062860) (lf 14966972619) (lf 14966972619)) (lf 7986798679)) (node (node (lf 117110136283269) (lf 1117009263874179083) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091763) (lf 8486529193584326639668) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287405265141786) (lf 8560199065293870940192) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195149)) (node (node (lf 10625756950164884652048) (lf 12214517814) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405487) (lf 8486421113790339317824) (lf 106115691405487) (lf 106115691405487)) (lf 15504007331) (lf 3309887))) (node (node (node (lf 1409392645) (lf 12482723851) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881714614408) (lf 981883680853491740) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259970569) (lf 1117019159479058534) (lf 57729259970569) (lf 57729259970569)) (lf 13503584176538181550126)) (node (node (lf 1433759) (lf 837769590141796363) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 954857686519414828) (lf 11879702701) (lf 11879702701)) (node (lf 123159329751244) (lf 909828289194442764) (lf 123159329751244) (lf 123159329751244)) (lf 17249018089)) (node (node (lf 32437673631771) (lf 125351842578443) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 8265006136212335362102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008927827197329612) (lf 8560145025396877279270) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3293463)) (node (node (lf 12013838499) (lf 119859653066816) (lf 12013838499) (lf 12013838499)) (node (lf 9371810785588751548590) (lf 112157702848584) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1099004218327990436) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 917515) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 1144019866924613660) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 828750301493461000) (lf 14698504387) (lf 14698504387)) (lf 7584161841)) (node (node (lf 10805715085) (lf 102263910432826) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 1144008871808729132) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 882806691967041556) (lf 14698569923) (lf 14698569923)) (lf 140204310388959)) (node (node (lf 15944730714125) (lf 15301640220) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 981884781841825846) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144037465621479630) (lf 1044942878038360132) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3309861)) (node (node (lf 125905692565667) (lf 13690912844) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197744817) (lf 8486484170782192386124) (lf 141300197744817) (lf 141300197744817)) (lf 15504007335) (lf 3490139))) (node (node (node (lf 1155211) (lf 123151744991243) (lf 1155211) (lf 1155211)) (node (lf 846773498580123788) (lf 7527082324569524437036) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 936861435992506508) (lf 8560289124092278980616) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859795)) (node (node (lf 10134659219) (lf 981896874993221643) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 98963563282484) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470487) (lf 6494019610548032061466) (lf 52232641470487) (lf 52232641470487)) (lf 3227907)) (node (node (lf 10805829787) (lf 136350985551916) (lf 10805829787) (lf 10805829787)) (node (lf 12685107381) (lf 954865383100809274) (lf 12685107381) (lf 12685107381)) (node (lf 15101305041) (lf 8560289163674697580624) (lf 15101305041) (lf 15101305041)) (lf 3375413)) (node (node (lf 10847144912192639614982) (lf 15435874390) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 9150593983432754987092) (lf 1663171) (lf 1663171)) (lf 66528037642313) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 12416589989) (lf 136354877866086) (lf 12416589989) (lf 12416589989)) (node (lf 954875284410613892) (lf 1026940569324912730) (lf 954875284410613892) (lf 954875284410613892)) (lf 925741)) (node (node (lf 385035) (lf 819754091852234763) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 8486367059599694495788) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 7453178237092054122508) (lf 16040845519) (lf 16040845519)) (lf 16712130743)) (node (node (lf 954862087049461892) (lf 136347495612427) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505339063) (lf 1035926877858742324) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245001371) (lf 999900283352629284) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 123708011454609) (lf 12214730806) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691372703) (lf 954868681635692608) (lf 106115691372703) (lf 106115691372703)) (lf 6778806341) (lf 3408193))) (node (node (node (lf 4630683653) (lf 13690830859) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 1144013269854748700) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077006856) (lf 1103475376589717516) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 17114718415)) (node (node (lf 1187857) (lf 100061329932299) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 8265123224305089069100) (lf 11879686289) (lf 11879686289)) (node (lf 123159329751184) (lf 8560199054298754662412) (lf 123159329751184) (lf 123159329751184)) (lf 2105565)) (node (node (lf 85232590831888008332066826) (lf 126453166243942) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 8412634131997808754742) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701911) (lf 909828291610361904) (lf 69825498701911) (lf 69825498701911)) (lf 3244315)) (node (node (lf 15235113123) (lf 12885819456) (lf 15235113123) (lf 15235113123)) (node (lf 9371806279240076607646) (lf 7516897352) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 61029808365607) (lf 3260753))) (node (node (node (lf 1122313) (lf 17046683659) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 1008922871206674460) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 882806691161735176) (lf 44535388921869) (lf 44535388921869)) (lf 974899)) (node (node (lf 11879456905) (lf 954868679756480523) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 819754095744565300) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647124) (lf 7674755343157132083220) (lf 186922681647124) (lf 186922681647124)) (lf 1153061708850118878)) (node (node (lf 1279038238836817932) (lf 17046683676) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11584834533905444192282) (lf 1026920778115612726) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1144036915530023070) (lf 1044957171689521246) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260711)) (node (node (lf 12148056197) (lf 13691125836) (lf 12148056197) (lf 12148056197)) (node (lf 7121298999747529801888) (lf 8486529206778466173004) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16577781927) (lf 3408225))) (node (node (node (lf 1155085) (lf 9329049628) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 810742498443296812) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 6051198665889813790732) (lf 1695823) (lf 1695823)) (lf 2040053)) (node (node (lf 10403111059) (lf 112157702848523) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 918833287546896436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16644833492) (lf 909828290133966874) (lf 16644833492) (lf 16644833492)) (lf 3350935)) (node (node (lf 10671579287) (lf 112162266251316) (lf 10671579287) (lf 10671579287)) (node (lf 12685058221) (lf 102262098280506) (lf 12685058221) (lf 12685058221)) (lf 17248821409) (lf 3522869)) (node (node (lf 15503515811) (lf 123159932829786) (lf 15503515811) (lf 15503515811)) (node (lf 15235375299) (lf 1035944470044786772) (lf 15235375299) (lf 15235375299)) (lf 136904835916005) (lf 3359091))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 1035927981531652258) (lf 139652607492186) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 55531042086981) (lf 1144034160575987798) (lf 55531042086981) (lf 55531042086981)) (lf 16040878283)) (node (node (lf 81000834017453136398098442) (lf 864785690750451723) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 8486322023603420708908) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 7010429357724455305228) (lf 7449731147) (lf 7449731147)) (lf 8523817079)) (node (node (lf 7748434236364146507923) (lf 981901273039798283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 98963563397172) (lf 1499191) (lf 1499191)) (node (lf 16644833492) (lf 8560226083593100328986) (lf 16644833492) (lf 16644833492)) (lf 3178761)) (node (node (lf 14966841503) (lf 126455917625396) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211759) (lf 8486529196882861523002) (lf 35738356211759) (lf 35738356211759)) (lf 6913024035) (lf 3522871))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 15637717129) (lf 810742494416699420) (lf 15637717129) (lf 15637717129)) (node (lf 1687746) (lf 1117015860944175200) (lf 1687746) (lf 1687746)) (lf 69826572574823)) (node (node (lf 1187979) (lf 98961818288139) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 1035922479140896812) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 7453223273088327909388) (lf 62128917192777) (lf 62128917192777)) (lf 2039929)) (node (node (lf 10256777031044682629126) (lf 119854284357643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841239) (lf 8043618185729653817398) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 855785095410728998) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326223)) (node (node (lf 123158188531856) (lf 123157785346106) (lf 123158188531856) (lf 123158188531856)) (node (lf 105015911309471) (lf 9371954901322555981888) (lf 105015911309471) (lf 105015911309471)) (lf 13134550210374361710628) (lf 3178821))) (node (node (node (lf 13221568645) (lf 14630871130) (lf 13221568645) (lf 13221568645)) (node (lf 11611234467) (lf 1144014369366392860) (lf 11611234467) (lf 11611234467)) (node (lf 120410416455883) (lf 5460866824533992112136) (lf 120410416455883) (lf 120410416455883)) (lf 7584211049)) (node (node (lf 2214731785) (lf 864793387331960843) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 8486529189186280128556) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 828750302298767380) (lf 5704933443) (lf 5704933443)) (lf 2089087)) (node (node (lf 837756402512576650) (lf 12214255644) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953526453) (lf 954863184077553718) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 882809992917844030) (lf 69825364451359) (lf 69825364451359)) (lf 3490077)) (node (node (lf 55528894341157) (lf 14630469704) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047604256) (lf 126451354222664) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15638257891) (lf 3490133))) (node (node (node (lf 9731907717) (lf 102258473926667) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 1026940568519524380) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448781) (lf 8191210127429340741640) (lf 5436448781) (lf 5436448781)) (lf 2023669)) (node (node (lf 7674638256168252833928) (lf 1026926274868150283) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856932) (lf 837768494254080052) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916693) (lf 6272613645666841002010) (lf 14295916693) (lf 14295916693)) (lf 17249067257)) (node (node (lf 6375612447) (lf 11543314476) (lf 6375612447) (lf 6375612447)) (node (lf 102816351084699) (lf 7822284280641524072506) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457250336) (lf 8560226103384309628990) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244331)) (node (node (lf 125905692565637) (lf 126458065109076) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445602263833815416992) (lf 1117004865827897420) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 57731273498697) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 15637733541) (lf 136354475212896) (lf 15637733541) (lf 15637733541)) (node (lf 125907840311491) (lf 126451354222678) (lf 125907840311491) (lf 125907840311491)) (lf 15973761226)) (node (node (lf 918813498284261508) (lf 981879282806915083) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449600047) (lf 7084387488397454164012) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 8191020978444014092300) (lf 14966989007) (lf 14966989007)) (lf 8523800679)) (node (node (lf 46732801187861) (lf 1026937269984591883) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 9150566944242804670516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 909828290536620064) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293449)) (node (node (lf 35736342732817) (lf 102266795671606) (lf 35736342732817) (lf 35736342732817)) (node (lf 96114251527134608588390430) (lf 9372062984415078187066) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15369789603) (lf 3506491))) (node (node (node (lf 1409359877) (lf 11543863340) (lf 1409359877) (lf 1409359877)) (node (lf 15637880969) (lf 94565516541980) (lf 15637880969) (lf 15637880969)) (node (lf 15436726466) (lf 9371981942711529554020) (lf 15436726466) (lf 15436726466)) (lf 13503521126143398363182)) (node (node (lf 1302667) (lf 98963563118603) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 9150503889449974857772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298454544) (lf 7453250294686092181516) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 25233924200)) (node (node (lf 12215107735) (lf 123152819290123) (lf 12215107735) (lf 12215107735)) (node (lf 135801968320663) (lf 9150422830154240180278) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 999900283486847014) (lf 15101305045) (lf 15101305045)) (lf 3211543)) (node (node (lf 2886000675) (lf 139650460008506) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833775) (lf 9372062987713613070400) (lf 140200551833775) (lf 140200551833775)) (lf 1099005867797004484) (lf 3162443))) (node (node (node (lf 11074183301) (lf 15301959780) (lf 11074183301) (lf 11074183301)) (node (lf 12550758563) (lf 1026926274868150300) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 7453178234893030866952) (lf 14698520779) (lf 14698520779)) (lf 62129856913457)) (node (node (lf 5436088337) (lf 981886979388424203) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 1035922479812231212) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 828753600833699860) (lf 14698586323) (lf 14698586323)) (lf 1720444884563509310)) (node (node (lf 8043618172539877081226) (lf 14227767324) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1116998273120780468) (lf 100063075024950) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123710025195679) (lf 1044939579503476798) (lf 123710025195679) (lf 123710025195679)) (lf 3244321)) (node (node (lf 11611185315) (lf 917576) (lf 11611185315) (lf 11611185315)) (node (lf 106115691389105) (lf 8265096220299510841420) (lf 106115691389105) (lf 106115691389105)) (lf 15638257831) (lf 3359067))) (node (node (node (lf 221195) (lf 5771591691) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 125351842578460) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 7674755336560062316552) (lf 121510062301325) (lf 121510062301325)) (lf 2023651)) (node (node (lf 5570207763) (lf 126453166161992) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 864790092018352180) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295802005) (lf 7453223280784909303834) (lf 14295802005) (lf 14295802005)) (lf 17249018049)) (node (node (lf 4228112407) (lf 123156845821996) (lf 4228112407) (lf 4228112407)) (node (lf 846779546229620890) (lf 9150449853951027707962) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 17248821471) (lf 8191291225207982391364) (lf 17248821471) (lf 17248821471)) (lf 3244337)) (node (node (lf 56628540203047) (lf 14630469718) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (lf 66528037642341) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 136354743648356) (lf 12416508041) (lf 12416508041)) (node (lf 125907840311429) (lf 1008926170815397978) (lf 125907840311429) (lf 125907840311429)) (lf 130857051963562)) (node (node (lf 385041) (lf 94565516541963) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 9371783753541599313964) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 6272586616372495335436) (lf 16040714443) (lf 16040714443)) (lf 7986798647)) (node (node (lf 98966046916740) (lf 1144030862041055243) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107957927) (lf 1026919678603984948) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 828753601907441700) (lf 122610379350171) (lf 122610379350171)) (lf 3244301)) (node (node (lf 87046201075363972919820304) (lf 123157516910646) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691405471) (lf 9150503900445091135552) (lf 106115691405471) (lf 106115691405471)) (lf 1859779) (lf 3326271))) (node (node (node (lf 2483134469) (lf 12483387450) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279761125512) (lf 1026919677798285340) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 1144040757645934694) (lf 57729796874249) (lf 57729796874249)) (lf 17114718439)) (node (node (lf 1695903) (lf 864791188308672523) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 9150539918246993887276) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322190992) (lf 936849886958714892) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249018041)) (node (node (lf 50031738724379) (lf 125353654616164) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 8412580088802280210486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 828759099868315690) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 15235063971) (lf 123158187999296) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751548574) (lf 1117004865827602504) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1099005867796758692) (lf 3178833))) (node (node (node (lf 73735) (lf 1138800) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 112155286896668) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 7674566185375712411656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129454063665)) (node (node (lf 11879456909) (lf 1116994970222805003) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 9372062976718496792620) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 936849887495585812) (lf 14698569875) (lf 14698569875)) (lf 140204310388927)) (node (node (lf 18143888187405) (lf 15435874332) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 9150566945342316298294) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708908190) (lf 936859785516154954) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162407)) (node (node (lf 12148121765) (lf 119860458373196) (lf 12148121765) (lf 12148121765)) (node (lf 106115557105825) (lf 981896876469731404) (lf 106115557105825) (lf 106115557105825)) (lf 16577847527) (lf 3539291))) (node (node (node (lf 1269899) (lf 125351036682251) (lf 1269899) (lf 1269899)) (node (lf 846771849111306380) (lf 8043591158634331406380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769868) (lf 5534689831825006821388) (lf 990906280989769868) (lf 990906280989769868)) (lf 1859763)) (node (node (lf 10403094675) (lf 1008918473160097803) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 8265060178308352278580) (lf 103916265447573) (lf 103916265447573)) (node (lf 1540295950055694418) (lf 828755800259641370) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3260675)) (node (node (lf 10805829783) (lf 139649520484396) (lf 10805829783) (lf 10805829783)) (node (lf 12685107373) (lf 9150539925943575281722) (lf 12685107373) (lf 12685107373)) (lf 15101304993) (lf 3391797)) (node (node (lf 10847144912193109417990) (lf 917590) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1728707) (lf 9371954912317672259668) (lf 1728707) (lf 1728707)) (lf 13282196226605860044900) (lf 3309935)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 11879620745) (lf 139653412798566) (lf 11879620745) (lf 11879620745)) (node (lf 1026932878448541828) (lf 9150612001129799385178) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 827469)) (node (node (lf 647179) (lf 837768490630152203) (lf 647179) (lf 647179)) (node (lf 12819226791) (lf 864785693971841068) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 828750301761896460) (lf 1712209) (lf 1712209)) (lf 17114783975)) (node (node (lf 954862087049461892) (lf 139646433148939) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 9150620987438333214772) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867210) (lf 1044936279626416164) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211535)) (node (node (lf 105563922088080) (lf 136351656640566) (lf 105563922088080) (lf 105563922088080)) (node (lf 140200686117047) (lf 9371900858127027437632) (lf 140200686117047) (lf 140200686117047)) (lf 6778806309) (lf 3440961))) (node (node (node (lf 4630814725) (lf 14227767307) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 837769590141796380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 1103475377126588436) (lf 1663051) (lf 1663051)) (lf 17114718383)) (node (node (lf 1140957193) (lf 981884780365135883) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 8412697176895033917484) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159329734800) (lf 828744804740546580) (lf 123159329734800) (lf 123159329734800)) (lf 2105533)) (node (node (lf 85232590957989897410068490) (lf 136347495825419) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 8486421108292781178934) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701855) (lf 999900284157935664) (lf 69825498701855) (lf 69825498701855)) (lf 3326235)) (node (node (lf 8338730055520019054755) (lf 136352327729216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1581121) (lf 1117015860944044104) (lf 1581121) (lf 1581121)) (lf 13208400242012188368994) (lf 3342673))) (node (node (node (lf 1188959098322862084) (lf 17046790270) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288703013) (lf 1026937269984591900) (lf 3288703013) (lf 3288703013)) (node (lf 5167996997) (lf 936849886690279432) (lf 5167996997) (lf 5167996997)) (lf 811091)) (node (node (lf 14026940553) (lf 105558888153099) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 9371765743541136310324) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 6272586621870053474326) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1153061708850118846)) (node (node (lf 1302559) (lf 98967589650476) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 9371972910223507357750) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 7674728344649111994430) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 15369412773) (lf 136353133035596) (lf 15369412773) (lf 15369412773)) (node (lf 9445602264933595545776) (lf 1026932872743518284) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9076870068535266394278) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 136347495137291) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719399) (lf 6863008545114027376684) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 6124985642184786214924) (lf 5436465227) (lf 5436465227)) (lf 2007269)) (node (node (lf 12013723795) (lf 1117004865827602443) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 9150503893848021368884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1835220) (lf 1044936278955327514) (lf 1835220) (lf 1835220)) (lf 3449251)) (node (node (lf 12819095707) (lf 116560312827956) (lf 12819095707) (lf 12819095707)) (node (lf 864795044787683500) (lf 8412697184591615311930) (lf 864795044787683500) (lf 864795044787683500)) (lf 9445746397716005126304) (lf 3359031)) (node (node (lf 12282355879) (lf 125358956118106) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 1144030862041284692) (lf 1613893) (lf 1613893)) (lf 15638257893) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 11879637157) (lf 125359358771296) (lf 11879637157) (lf 11879637157)) (node (lf 97926090784102505085681668) (lf 123152819290198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040878251)) (node (node (lf 112711552868493) (lf 918828887084204043) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 819749697698054188) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 7231790286609372577804) (lf 7449862223) (lf 7449862223)) (lf 8121147495)) (node (node (lf 1220629) (lf 1008922871206674439) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 8412697181293080428596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 828753601639006240) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 8191210140627843104918) (lf 12080513076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956087) (lf 1026922977138868282) (lf 69823350956087) (lf 69823350956087)) (lf 15504023779) (lf 3359035))) (node (node (node (lf 873787397950750852) (lf 229387) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12416589961) (lf 864785690750451740) (lf 12416589961) (lf 12416589961)) (node (lf 15436726466) (lf 1144037459111051360) (lf 15436726466) (lf 15436726466)) (lf 69826572574799)) (node (node (lf 1302673) (lf 981883680853491723) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 94565516771372) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553310987325458780586000) (lf 8781388846397831544844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 206716307161192)) (node (node (lf 84023517546408279781031942) (lf 1117012562409111563) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 8264979114614571089974) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 882806693175001126) (lf 15101305051) (lf 15101305051)) (lf 3195157)) (node (node (lf 1335331) (lf 125356808634426) (lf 1335331) (lf 1335331)) (node (lf 140200551866551) (lf 1026926275673751616) (lf 140200551866551) (lf 140200551866551)) (lf 128108474425509) (lf 3195205))) (node (node (node (lf 10000375941) (lf 15033171979) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 864793387331960860) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 828743704423596040) (lf 13893214411) (lf 13893214411)) (lf 7584211025)) (node (node (lf 3288473609) (lf 918836583665713163) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 1026915280557473836) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 7010483405318030360596) (lf 6107619411) (lf 6107619411)) (lf 69826438225983)) (node (node (lf 981871590588432522) (lf 12482723868) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 136902151184565) (lf 9150539923744552026166) (lf 136902151184565) (lf 136902151184565)) (node (lf 105784551419033653416149022) (lf 909831590682116158) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522845)) (node (node (lf 55528894275589) (lf 15033172040) (lf 55528894275589) (lf 55528894275589)) (node (lf 175926222913568) (lf 1117019159478976584) (lf 175926222913568) (lf 175926222913568)) (lf 135805726957799) (lf 3539285))) (node (node (node (lf 9664798852) (lf 105557411463179) (lf 9664798852) (lf 9664798852)) (node (lf 103915460059277) (lf 119854284357660) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167947789) (lf 8560145008904202862600) (lf 5167947789) (lf 5167947789)) (lf 2007267)) (node (node (lf 1204243) (lf 105560632983563) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 9371783757939645825076) (lf 169328347856916) (lf 169328347856916)) (node (lf 117112149942421) (lf 828750302701420570) (lf 117112149942421) (lf 117112149942421)) (lf 17249067233)) (node (node (lf 2080595991) (lf 112161729380396) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221098) (lf 8265006138411358617658) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 193520556703776) (lf 8560289153779092930622) (lf 193520556703776) (lf 193520556703776)) (lf 3309867)) (node (node (lf 8412526040113556504708) (lf 14227996756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 8265123246295321624660) (lf 1597507) (lf 1597507)) (lf 66528037642343) (lf 3359079)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 12416589991) (lf 139653010145376) (lf 12416589991) (lf 12416589991)) (node (lf 125908377182403) (lf 1144040757645852758) (lf 125908377182403) (lf 125908377182403)) (lf 15973761194)) (node (node (lf 7527046280383705464964) (lf 981879286095626284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 8043618180232095678508) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 8559955859918876213260) (lf 16040730831) (lf 16040730831)) (lf 8523800663)) (node (node (lf 10182981046450943836164) (lf 116555749425159) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512780695877238806) (lf 8412724202890844700724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224209946) (lf 936849888300892192) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326217)) (node (node (lf 53330676293661) (lf 105565330604086) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251522628260181950494) (lf 918839882200711232) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1892579) (lf 3522875))) (node (node (node (lf 2483101701) (lf 12080734260) (lf 2483101701) (lf 2483101701)) (node (lf 828759099600830600) (lf 1144008871808172060) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874309) (lf 1117018059967430756) (lf 57729796874309) (lf 57729796874309)) (lf 13503584177088541343790)) (node (node (lf 1433739) (lf 1116991671687872523) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795126800) (lf 9371864818334892130348) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573325) (lf 8560054939110678544396) (lf 123709085573325) (lf 123709085573325)) (lf 16712130793)) (node (node (lf 100066162565266) (lf 1144037459110920203) (lf 100066162565266) (lf 100066162565266)) (node (lf 7010591510958326464662) (lf 7822284278442500816950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 1044936279760633894) (lf 15101305037) (lf 15101305037)) (lf 3227927)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833759) (lf 981896874993221704) (lf 140200551833759) (lf 140200551833759)) (lf 1099005867797004452) (lf 3195211))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 1035933474257109020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 7674539163777948139528) (lf 13893198019) (lf 13893198019)) (lf 62129856716849)) (node (node (lf 5436219409) (lf 1026922976333217803) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 9150620983040286703660) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 7453250299084138692628) (lf 14295916739) (lf 14295916739)) (lf 141304358953199)) (node (node (lf 18143888236565) (lf 14630469660) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 8265123229802647207990) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 909834889216999492) (lf 140202833862863) (lf 140202833862863)) (lf 3277089)) (node (node (lf 12148056227) (lf 16643981384) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389089) (lf 8486457149184428113996) (lf 106115691389089) (lf 106115691389089)) (lf 16040911075) (lf 3391835))) (node (node (node (lf 352267) (lf 119852807454731) (lf 352267) (lf 352267)) (node (lf 846773498580123812) (lf 1144039658134208540) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793800333) (lf 8560199052099731406856) (lf 121509793800333) (lf 121509793800333)) (lf 2023635)) (node (node (lf 1812127763) (lf 9329049672) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995749) (lf 9371810779537410097204) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510330671253) (lf 6272640667264605274138) (lf 121510330671253) (lf 121510330671253)) (lf 17248821441)) (node (node (lf 6375596055) (lf 125355869110316) (lf 6375596055) (lf 6375596055)) (node (lf 855786745484361882) (lf 8412634134196832010298) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321377) (lf 8560289157077627813956) (lf 15101321377) (lf 15101321377)) (lf 3260721)) (node (node (lf 10846928735012479320070) (lf 15033172054) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161584323) (lf 8486511196778003169364) (lf 14161584323) (lf 14161584323)) (lf 62129454227529) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 15637880999) (lf 139653278580836) (lf 15637880999) (lf 15637880999)) (node (lf 125908377182341) (lf 9150593986731289870426) (lf 125908377182341) (lf 125908377182341)) (lf 925797)) (node (node (lf 647185) (lf 1116987273641295883) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 7822284272944942678060) (lf 11745452199) (lf 11745452199)) (node (lf 1827023) (lf 828747003226963980) (lf 1827023) (lf 1827023)) (lf 17114800375)) (node (node (lf 116558232961156) (lf 125351037157387) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015777091751) (lf 9150611980239078457396) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 828755800930730020) (lf 122610245066955) (lf 122610245066955)) (lf 3260685)) (node (node (lf 10625756967207516225552) (lf 125356540198966) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117051) (lf 8265096213702441074752) (lf 140200686117051) (lf 140200686117051)) (lf 1859747) (lf 3350935))) (node (node (node (lf 4630618117) (lf 12885426187) (lf 4630618117) (lf 4630618117)) (node (lf 1044936280432230536) (lf 1035926877187244060) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1477237857751474244) (lf 9372063008604333998182) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 16040911055)) (node (node (lf 1695919) (lf 918834384642424843) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 981879282807259180) (lf 12953460911) (lf 12953460911)) (node (lf 114912791199888) (lf 1044936278015803404) (lf 114912791199888) (lf 114912791199888)) (lf 16712016057)) (node (node (lf 50031738740763) (lf 1117018059967332363) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 864791191529979958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 999900283755282474) (lf 53332690034775) (lf 53332690034775)) (lf 3162395)) (node (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (node (lf 9371810785588751483038) (lf 116555749425224) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1892455) (lf 3211601))) (node (node (node (lf 188423) (lf 16643981323) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1026932871938015260) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 828753600028393480) (lf 1679437) (lf 1679437)) (lf 974947)) (node (node (lf 14026940557) (lf 1144016568389681163) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 7084369478396991160372) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 1044936278552674324) (lf 1744981) (lf 1744981)) (lf 140204310257855)) (node (node (lf 1279039888305635348) (lf 917532) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814563866) (lf 9371927874227233570870) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1144037465621479582) (lf 999913478834339920) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3211559)) (node (node (lf 11611185285) (lf 123158993305676) (lf 11611185285) (lf 11611185285)) (node (lf 106115288670369) (lf 9150566957436944203852) (lf 106115288670369) (lf 106115288670369)) (lf 135805726941351) (lf 3318163))) (node (node (node (lf 1400971) (lf 125353654517788) (lf 1400971) (lf 1400971)) (node (lf 846773498580074636) (lf 8264952087519248678956) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 5682263784414951669772) (lf 990904631520952460) (lf 990904631520952460)) (lf 1728691)) (node (node (lf 12013707411) (lf 1026932871938015243) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 8412634130898297126964) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 7453250302382673575962) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293443)) (node (node (lf 12819112095) (lf 100067638165556) (lf 12819112095) (lf 12819112095)) (node (lf 12953559221) (lf 9371900854828492554298) (lf 12953559221) (lf 12953559221)) (lf 17248821457) (lf 3424565)) (node (node (lf 11745419427) (lf 16643981398) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 1026937270790029396) (lf 1859779) (lf 1859779)) (lf 13282160193960349040712) (lf 3342703)))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 15637815461) (lf 16643981424) (lf 15637815461) (lf 15637815461)) (node (lf 1026937276495052932) (lf 1035947768579670106) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 827437)) (node (node (lf 647199) (lf 864790088797028363) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 9150449846254446313516) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 7010483400919983849484) (lf 53331750395977) (lf 53331750395977)) (lf 17114783927)) (node (node (lf 116560313360516) (lf 1008926169741606923) (lf 116560313360516) (lf 116560313360516)) (node (lf 135802102669479) (lf 1116991671688364084) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253867162) (lf 8560145024297365651492) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244303)) (node (node (lf 123156108132496) (lf 139650191573046) (lf 123156108132496) (lf 123156108132496)) (node (lf 140200686117039) (lf 8412697187890150195264) (lf 140200686117039) (lf 140200686117039)) (lf 7047258149) (lf 3506497))) (node (node (node (lf 9463472261) (lf 14228217940) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 864791188308672540) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99739700883462732043010058) (lf 134702523645972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140203773452495)) (node (node (lf 2214731789) (lf 1026920777309929483) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 8486484153190006341676) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 828747003763834900) (lf 1728595) (lf 1728595)) (lf 2007229)) (node (node (lf 120407194820755) (lf 139646433361931) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526455) (lf 918834387058524214) (lf 12953526455) (lf 12953526455)) (node (lf 52232909938767) (lf 1044936280431722544) (lf 52232909938767) (lf 52232909938767)) (lf 3375389)) (node (node (lf 1351717) (lf 139650862661696) (lf 1351717) (lf 1351717)) (node (lf 35738356162593) (lf 1035953265466703944) (lf 35738356162593) (lf 35738356162593)) (lf 108203214782563847118798886) (lf 3375445))) (node (node (node (lf 9740205138888510980100) (lf 94560953008139) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 116555749425180) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1044936277747367944) (lf 42336231399437) (lf 42336231399437)) (lf 811059)) (node (node (lf 11879587985) (lf 981890277923356683) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 7084387492795500675124) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681532436) (lf 7453178242589612261398) (lf 186922681532436) (lf 186922681532436)) (lf 1153061708849987774)) (node (node (lf 2214846491) (lf 100067101294636) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 9371981917422762115126) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 8560172060188781084734) (lf 53332689952801) (lf 53332689952801)) (lf 3326247)) (node (node (lf 15369281669) (lf 139651667968076) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595545760) (lf 9150611993433217990732) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1908841) (lf 3490145))) (node (node (node (lf 80999653353768227677749252) (lf 810742494416699403) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 7084369473998944649260) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 6272559594774731063308) (lf 6376005711) (lf 6376005711)) (lf 2007253)) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 8265096207105371308084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16644833492) (lf 7674728324857902694426) (lf 16644833492) (lf 16644833492)) (lf 3514795)) (node (node (lf 14966579355) (lf 12080300084) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 9150566947541339553850) (lf 1564735) (lf 1564735)) (lf 1859683) (lf 3408183)) (node (node (lf 15503581351) (lf 126458467762266) (lf 15503581351) (lf 15503581351)) (node (lf 46734412161093) (lf 1026940568519524438) (lf 46734412161093) (lf 46734412161093)) (lf 16712016103) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p24771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f42d742ff8d020bfa180c6810601093e03b824e9b2701dc6c9408d80e60232045c0730115024603980908b6b19f42da45b18cfa16c22d9c67d0b6513c633f84f085fb1a0417e43038d020c0a17dc68105f51ae633d86b89b0701d46c1414780ea051a0a2c0750289052e03a814a9b531a046d44da587e6369275ec0451b393aee37386c28ec31d8411f4eb982ea04b275bc595004d3ad6079812a8e131c24401876d055a186c1584eb384fe032c1df82ac9d6300fc068806680bb015402e4e8582f215bc0cf4e1582f236ac2ac4793800a1d663eb879287c70a2402c81691d0a38543ac88030f210f6e1f186bd07b51ece3cb87b28e6f204c39b4eaf81d2048a3b4c1750171028e051864f0ed13ab612d80c11c2507c602c81f08e431c840514eab81c6122c05c4ea981c63a9e24680b8947b28f41c38a469d4b0adc05c4ea38c9e12a2750c5cd085538c671880a29d3f0a0c70a4e9d81c61c6a3d7c8150f5d1c6e03b828f0171018602a80a30e36204c3828061000e385a719c0a31c66049274dc32707753a6614880b89d2f10c42534e95860e003a749c02b01053a463da84a89d1f02d40538e868e4b1c94051438f8d8e0e3a746c0a30e36204c38280609d1739543dc4e898e36028a3b4c7690561385e70b81f08ffb205c3fe86629d0f15e425d4e7f80aa39fa742c35107153a0e72a876c9d030314031c05500c539fe017805c9cfb031413e800e9cf701547074e2180aa00c4219805e8ebb0efc15847338abe12b2007c055000a1f5c3ae81ef001e001c710400580aa1c3439980049c6338c40fa4e238146388c0cb47678fae1d9a73cc183025138fe71f80a28e3b1c740514e7780aa02f403f805f1ceb395438a4e73898e14dc286423d80de08f2738c383078139be40e8789902e1e22736c7bd0f2e1c62723c6850a721e12134c07301aa09a47234e6b90121e7237dc6fb0f791bfe37f87c49cd312f42b14e678d0a1aa2732c81d0f9f205c3e7480990162022391c72301451f2e3e587e110451f0640b87c09b6b0b1c17347618ec236d4156479987821e1e3cc87869cc7081c1984dfd9bfa0b92730c68f0a761b3272fc2c705c939760be83ba9ca70b2c1c483549033206c40c8e009c77034471d4e0d814e02b47064e29858e394a3b1c23f014638a43b14e5b90261d8272cc8030eb1395e3a68e5590061c22093c057014638cc0934e5385ca37841aa4e5190361e1a727c0b5077539366fe86a88ed71d8c3b582ae9c9701046ce4e49858e37fe6ff86a88e2720543894e119c220aba723c049011538e60378059035a38e411f87571c8b20543b14e319c621d62721c0591c7139060af81510146020471fc71b10261c4271ec0c104b60aba71dc073007e022a37dc0a30df61c9238fc71f014538e60d681f0834703842bc81a28ee303bc3b8400580ba00140914e3780fe0ab4389876b902a1daa71ac079091202e23b8c77101451cbe401872e9c671cbc718c8030e3d1dc6390873102451be637c87709c5f01cc706472b90261caa70ec057005e0314707c05d0146383c38247559c3a1d52716c167024538ae40987548e73205439c4e29902a1c72713c3d1076d38963a481929c47383c3a4414980ea0522710c12300ba387e3958e1d90261c1270dc74b0e4f20543934e198df21d7270bc75d01461be43914e15835a07ba709c2ad1c23028c3b4c7691c1f204c38d4e0d808e022a6e3c0a701520eea6c5cd890d4d053603a814c876b1a146c543b3876a02cc1d94785894a17cc6e347018e021e126f0cde10f0d382e25285609c131f1435586ff8dfe203a381c7031bcd381e3428e010e071c0c40c4e0586aa19842864e03826a055a700c6850d9937fe1738dfd900e1dd640b87749beb1a046fa46fd90121bf43ce83c08e071c0c40286aa9bf70a8c1e04df98982136a6fbc69309e937d616682fc9be7041c1734df18cc20b9a6f7c6850d5537b60da80269bd7063c2b147998e061e626f4c7df0dfe1e7c1e14de78d221b326f2c3c3061a1e643bec81b0ef91dde3bb83c30dfa1e726f1c8191bc3206c3b94ddf858a0b9a6eec52b0d851ffe3ff86629bb71d0c3e1c80b0f851f363e6881b0e7d376634b86dc9baf1f4c3f0878c8f7f1efc6eac81b0f99374e37e8781061937463a18dcf90161dda6e6c299049d372e298841108e13726295844d08e1371e3538dc58ac212f6404880b0fb912ce25980ab097916b633e85ac9b871b9435c4dc18d220e1c1854dbf898213626dec0150046106a6ddc1b303620db2131c1b104c6093a6dcc39706d1155e1f985569b6f0abc3aa8db590261da26d9c37506d936c624b81830aa936be3748dad86f21b0a6d5c0ab016a067a398c7f30e6117162e285cb0cf136a61b982cf05f5369e0588026836b06cc0da86789b4b12442124da38d6e14126d0c49b0171367e29784749b3b036403341a58a5e11e20d0c1a5014e06822b8c571091a12ea6cdc2950c85155e03c849108a9109e1f584268aa7155c05a85529b33122c25d4d978916109a6cac48b0849364e0db824e8fcb205c3f24d918cd2363e29786c29b1b17646bb4d8b8d521b2c6c4c8051b0f206c40c4d858d121aaa6c1c103028d360634586aa9aff133c26880269afb1aac6bdc65b05c935e6165838106a535de0db8297040935d629b84c70a152f6625084a517b1) (q (ReplayFast.packedGroup 6 0x19746638153193d33a66e9881e993332646744f798d023de27f1c4bb08e939d6015805f1cea1fd27f0c7e9103d3e5e1bc8f9699831b041f24c999982055464c465d829e054464246579c3e048a27ac6570cba13d27efc1b9037619e27eec06f04f61c8a7edc07109061eb27ecc28902e21c7a047c0d504c2023a7ebc17d06c605127eac68d0d953f4e06f817701713f4606f817901713f3e24c842a9f9b122c25b4fcb851e097c7e4c1b1049d2f162f885ed17892f062f385eb0bc62f0256ac61b15a9206640c88049f8f3edc05c807506d93f1622d8459190d3f0e7ac8d809ccb3994286431181c2034c64543098612196c1884fc18056116c0404fbf8a1210fa7dec5d904093eee37586c29f733a2c2544fb780ee0a6405c4fb581d203bc63b4fb382020532719c0571c653ec602880269f5f1b9c36d4fad8d4219e27d5c2bd06f2021c1394fa984f606ac129823e9f4f05ec07d812e9f4b125c2154421892210827d1c17d06c60a641d84fa19b9e1e72381c3890e053e7e7308f9d8ac63e6e3ef88229f331f0c40f4f9785720f927cac1d505f53e4e29686c2823f03d40a24119823e005408c4ddb8982056c6ed84da9f230a641dc442187e610b220cc419003210827c7c04b08d60fb420d4f8d8cea16ca7c5c2cf06d93e262a085129f0f13342784f8587060d5a7c1c1e306013df629586850b12113428e8f7d0c193e0620884f09eff14ec2b14f7d8c4614d43644f7b858a0e1c1864f7986ee1b0a7bbc2cd05fd3dd620885b29ee71e2c6e78db49ee3091c6d94f6f8b1218327b6c52b089a14727b5c7c10a761f6c2b04f698b1a009a7b3c5390a1d3d9633083589ec70a641db4f618b1a162c0134f5f899a14727aec67d0d853d6e1ba86c29eb339ac1e14f57901236027aac10d02b53d4e0ee82fa9ea3394439f4f4f848e183a7a6c5890b5d3d2e12383669e930b1c1ac4f4785720f727a2c06d00d63d0e0c781589e830b2c1c4835a9e7f130c2884e5d85320d8c72e4f3d80e6034c05c4f3b8a56148a79cc3eb08493cde025808c9e6b05cc7954ea782f2038475347f98066015c05f8f350ff21cac3884f3582aa01fa1c5c27f077e0e2a799c031018e10cc02f4f318b1e183201fc03f01193cbe03a854f01713cb60bd80fb02893cae28c8d828e9701fc3a581929e5305b418381229e4f030c01b846301053c960a2814902061472791c25303561daa790c18102513ade2cb8eb6891b12342ac45cf8b9e175433c4f1f8b6e10aa78ec3f707ea19e278dc04100cd3c6629784708eab1d540f843d987b20f543614f178cda1ae278ac2cd05f53c4e23f87ac9e230fac6ca4f0f81aa38ba786c02b0862118c02f8e7501013c2e14a82c09e1318ec36d4f078b1216b2763c283035a01bc02c871f0e4639643b38ec69dbb02f476e4f05850e1c7a781c5310d853c061dc82d506d93bfe1ca80b89b4306146d04efd81b6019a77dc117023e03dc17d4ef98c863bde2c786129deb1e5c3af4ef382523bc601184249ddf064c040874b8e261d2a76fc49b1dbd0cae19583250cf13bb613e85b90c9a18b26d0c2a11b413bae2c486129dd31ca438a4ee79d16129a772c0f302513b8e1f58ee1892e109276fc6d91da13b76015805c9db7118c040473185ca1dd43cd83c08deb049439886f49db31e343e9850a9daf09b43614ed5804a1072769c67b0d8536de13e85b90c9a36dc0f84e258f5a3892748c7ad1d213b4615086429d9f00840f34ecd8ad612ea765c2cf05ba045275fcebf07613b2630985890b2e079a763c1ef04820c141a783b082730d3c09c4ec5836a079a761ce5500bd3b0624c84268087010c0334ebf85421b6a4b7c61712dd3abe1508ead893202e23b5c27b0ed608fa74bc6d905420ee2749c02101fa0bf40f34e89869e0ef41d84e7d8e2a39de72a805c902f16ac1f5841e8ec3095413d806f102e001c3b04e4180de094c0d587609c731e841e143f187e20fbc33c4e3782d61eb2718c05d1c3e38b270ec2a10da20ee270bc77d0ee5206e3ef8560866f035c045432f865e19c419b476184f61d8240bc06b1c6d20560358eac9027016470b480b80b238c2401c0bf1c8120060b08e1c8fff032474b473388fe1cca3aec27f0eb91fee0358e768ff3058475747f782c239f23fac06b1d251fce1418e3880bf015402f413980da04e20f7c05903dd020e0358082847f01bc11f413b80da04ea09ec06d027901fe035807e888301c422041f380b207ca0fac05903e9049602b81248247015c091443f80e210fa221c071088502060358080810b01ac042424180de09023f4c80b0ffd1f8640587e88f93202c3e447a990161ea23c0c80b0f011d0640b87408de7200c379475190061d42394c8030e511eb64098e888f47204c3d647a18f461e823c7c7a30f1d1dee3d1877a8e8f1e8c3a347df8fc21f7a3e9c7e10fa51f163f087c48e8b1f843a247eb8ff21faa3d5c7f90f551bde40d86f68fcf206c3f347978f2e1fda3f8c7970fe11f663cb87d88f7b1e5c3de47d78fae1fd23f7c7d70fdd1d4e3eb87528e9f1fcc3a747a7902a1e9a331c8010cc51bde3fd866280231bdc00846f58dea0042379c6f300213a7e02c8e9e9c5b03bc02b8e2c9d43122c7504dcd80ee37326e1c67b1b85098e03b82628ae303842b8445580f21152049c0730125023e039808e8b5f) (ReplayFast.packedGroup 6 0x38e671c8824a20707641374f01828e3c02851d0a30dbd440616a83a506cd43fe6d9836702fa051a6fec2c51bf93d467aa8f512151376e0868ddaa1fb063c50347bf8f7e1aaa87dc649078143e605a83b8a1ef0cfc19750f586f23b4a879c0f5022943c60c784a50acd3f0e1c08fc2a1731b9485c50ef870e3f0a876c17d076d43ae0118019023543a6010814ca1cf19842884fbb8cf63eea872c691070e1b2a870c3a721c1438e37486daa1c31a7c37150c18bce432c860881ea027179c80950df8c4a179c1da50dd8666436e0bd80fb028d436635590d7900e1dd43e090b4a1ab198426d4fe79fce136a869cdfd0d5943463bb8ddea19f17f42d650cd87fa137239ac5fb0e69432e34686250d9143261138276a0ff04344ad47bfa09a201a26cc4c309b23cfa285c50b09b31efc26c4949821a2522748c0cf1d2112f62b384bd0d5937867a48de11cbd3e7e29d8383031e3e7a27bc10d031e41fc6fc4121824213da863c5fd0b5d431620a90c383ca16ca860c8091ccd3f563128fd4a17f373c6ef50bd870638a285dc1d90b5d1f1e08687c709bd42e634b86dea16f185c4fa4e6f9cde1b2a85acdf109b52b76342868b15b940be064902e8e071a44381474b817e1d2a749c0f31d253bbe05f8eee8b7b1a342de4fd980b23f62797c17f1e5d1d8606087609fdf05cc7f747d9806a1f62811c16b2045403e295900e978b178c5e24edb81863b6a7e9c2931fa53e262638f889e1b030c7864733819a1cca3aec0cb0eb91fee01587faa12711f484950b382fe41e2844c0d52111419e0199066993f14bc64f50b182ea04a274dc1811d3540ce07d90329f7b0a7c7de50af870e379a74bc1851d2d1fd605e87f49b730dc46dc509d8dd2427228cc17f0a31400e1bd90029e5705fc7954dd98dca37626c9c2971b2542b602481e6a157233c854c06d00de3d22853c49b214b0a6c05c50a38ce20d9a850c5ff1b85427e1cb86dca13b0e74812509b8cee0cd284cce1f00bd3ace167837306d1024606b8090986f094c7594c2b8dce1b7a349c6930d121a3c61b4bc78d4210a25e1c5ef0bd217cc61549cb939e179c4e54bc18bc217bc2f68bc6977f2f0c5e08bbe8a33040c28c403f81a200fa84bc4cd0a3d42560bf811e9b171a146c586c8a1270fa422c843e88131724815403d807a10bc2d08408a06b0dec81a50918b2a112c3064fef9fde051a847c1af04094236123826ea1171894365881f0f021f84185865f0b7d422613090878096022a842c04500cd420e29884f0a103130c26c507f8f821f6c2b3507d8ea6203a777c0331ddd41ee2838554a0d708a483550798a36051a83bc161019638ca83ad063097541ce1828fa2a0e319f46d647538fbe159a1e3c3c70ace1f7c3cf41cb8ea6072a837c16f024541b615583c6a0d7086c2d750698dca1b0a831c57320c539de73b874ca0cf055405f80808e531ca439d4eef82aa3bba774c033017e3ba2832c67309e1418e2bb86c2a0c30c1c3fb47d984b6020a39ac5870b59151e2a387d90e691bee37d84aa8b7b18942de505f8c4a0e1c7ea47c78f8e1dec175505d835a204a721c2831c85206640c8e66a0b739640f850598d16415e7268ddea0ab16242d95053900e1f0426f50518bfa107a827c5870b5d200e03688029d2b0a2474a504d8eea0baa774c1551dd11bfe37f8dbe9f0314c47c0504b8d0a1b22824c44d0c1937960d48de49cd339a435650478eea0b92774c0811dd2043a6e1c6971b854116018805f08121e9c38350438d360d0480250419cfe1c140f687ac8e630b14398503f89d61b0a81ec6cd1037206c411503b870e379c81cc3c1206f1e84412503583c63e3417d438b82c60e2a6f2c27d102505a60b381691bc940ce0bd8128a06306a414581f0a05f129c761cec30f7140b66d3842ca05712642164e9b853a3a6a814c46b204f0fb422a50258d3e1b7228cc5190299408e284813c871f05c4146838ea043015c0b78722a03f034c04543fb87f619e22abc51b0aad407620b804d0b65406e7ac86ac97c72f8c3108acc9db3066c258857c96f71b9c34386890d0630345bd8c030a9640725bdc6870d1230343458b4d20360dfc1d38b7b203e14d436c858f0cb6196476c501f8dce1a0c80ec6350db53b66798860f087a08ec76c8352a0371a243418687181a1b9c80cc6350db91f364c18953021a278a0acc7cd02b1405e1b886c2a02b1a7436d50138d0e1a9a6d6c6ef1b593fae32c865b1fd5331e34f839d198d40461a59004a01f113423b500d8aee0692805c2d302220c02285c5390a1540261c383c29def01e403b8ef6a00f1a64802c6ed0d7109c6138882ca00701cc03b81e304e909c6039807705720754138500183aa0c0a3aac75500bd3ffe29a85649ffb34e465b82551a7d3fee1bb82fa9ff3096c6554ed38dda3b4a7f1c0b1014a01e40398fe29feb325c12b8cea993f01e403b8eeb00e6007c0098ff48cc7198c3e284d8905b327c4164ff780f201dc7754cbf998a32fc0a88c829feb107c23b4ff386f23f927f8c38907693fbe293819e9ba7201c3ba8e5e907f01e403a85291ba520be414882f021a20fa7f6c7790f8a37e27f5c4db1fd30b9c7f3c77b0f8d3f96039807704e5374e2668522998f1ba436f45c38b8619e264cc37b1931327e03c80770c363bac30f89349933075413a465d9932))) (q (ReplayFast.packedGroup 6 0x3f867f086cca483124c22a523f8c4a179c7f8523d8976111c23b523b87360f6a410c7eb104148c61bb9230a4730ae43ec50c78b12431a91bc4530a3948d68c3834b0c02410c6bb8230a4670cec6fa523186763c52917c05123a145ce29a917307851bfe37f8dee9c2f1a4470b4ce98d2233a46f34ea3819e3a8a713c1771c4d3a3602a8e8c981f00b4075814f018a04ec607805ea45b116401e522b81d6057c09d41bb849e06ec306522981f642ca913c5890c1d4886910879aa12f14a484b4fed9fda36d28b6c37f22d948962c78f4ea4471a9428152218f12485a90fc6a509fd48762268f3aa43704d47395219821a377a90bc2c706a9395e06281911cae017a90ac6750cda0cd2909c2c70ded484629486c2a41f0b2c1c0830aa41b19fc33c84e506013d2e1ba8f4aa2a33d3c1239132a11b1ba48a847d986ea4232060c0c10fb1474e1b991d2a0830164820416982be05a2905c16123994826218803100bd1d6e3ad870b00ba001c0f842b5857a0ad405c4dbd809e36f408b45918b221092903c1d504ed3e561bd8f948c831a7432086dca40b04346da520386f61b0a900c04f0835380e7018dd19ba236d28ffc6dd0536453c1b58101028d3d667ac86a89f271b9c7c951fd852a3f428fdc3a1073e02e28a8c37122a13e867d091caa3f314e46f351f780e601e423b51f580ea01e429151f38842365c23851f18666082419c51ef8cde19c408251ed882216b28f5c58723d31a841009144a3cf162c20785aca3cb19d43368332a3c707e40de4c0f8e721c1a2ebc5d70cf126361c1898c975b06141db411b809e046a5b1cb6317591a4e3498c0e86430c8433c51e19a3a32dc12b8d38a3bf104423c51dd84a60f028edc40f1ff3133c2784d3580ea01dc1b64d179a6a3fe468b50e9a1d2093a8e8c07923a129f61c3838314f947663379144a3af0a3c14a860ea3ab0a3c12744b9814e12e276dc0510b5900de01b8edaa3a70b3c17e51d187da009a8e7c0b7049d1e5631787970f294736074812487f30fe422a519789e219bc33b84d11afe06bc790c3351e420cc23bbc77705c9458e05391969ef7458c2914b8d8d223dea5b1cb8d07022d8a8e5c3830785385e8888e171ef52ce63508b6d0cf12cb65968b38a39300b402f51c7866a471607f8678a38702a405383b6a3830b44169802696db0b5c16c802696732db41c48b38a37f127c2b351bda0160c041688026a377131c2a08df6a37314d46c54e6f8cee0cc25c0c3831cde0d5a5abcb571af22e028dbc9810a8225fa4d6c381135946068c089fb0a8227ba8daca0513f314dc4fc4b658d4619e2597cb6507122cba596c38707062cb28d9cb4916ee35e45ce51b18d3646b28d7c0f701f219e28d6c2d9066146ae16382c5164d3bfe1c18fd4981f1a1c60746d58daa19e21c9c3931dfd46a62f683870769469e342868b16c1178e2f185ed1635469605480a70771468e033822ea3430fac214519f846e010c1184c338bca30ca8cec6ef1ef1466e8c782faa3330e1c1e044ab9cda12aa732c34707bd1b263478541098e399436451978156156a8a7c3a9229e0d9a8cac4b1095e02e28c9c4cf2289464620584f0a31f073c0ed8026a31b39b4253518b8f461c42286c50d0ee5462634784c70a8239943664f9d9f3a1b328c3c34b200d461629c853b1805460e8578de32221460629c853b13d945fe20190809f433e84173517d892615528bdcf1d085945e6023811aa2ef02ac2ac50cd89860c042d98107219945d634e86dc897302d425c450d9baa14327b5cf6b1b7d45ce1bf90b89f230db47c88368a2e31804808516f893a14d42b0516d8a6a1b7a8b5c535209538261ff8e0921013eb633e85871f5945a620685b2a0a72d7c82986a6a2cf1a44365508b8d22422a8b2c2c50d160c2a8b1c4930ab145868a9836696bf1a14345868716bd457e094832ea2bb16340e885b2a2b70f7c10d83e095e317cc578515986d20dac03b9152a2af01d403b836aa2ab02ac2aa515385b60b740135105a20a45328a8c39707bd453e14d86dc8c0f0d9c30386789c37043c70d8192a29b1ba41cb86de8ee3015c3b8514b8a76206c82551498d4208042c385fd0bb937ce25f86611be5451e16182e4a07340e436550cf8b0e433a8a2c5dd2287126421251418a76362a6f9cdf309e144fe2ff86b8a00f17fc803513d85aa0e9c1b4513b85aa0e9c1b3450b8986142a89cc25d2221444e3729112a26f0e1c730512585aa449407a836ca26b104c23c51338cea0d9a898c58d03a216ba6f2c0cb1bc944be29484cd00a20134278512d8cf60b5434d86788dfb1bf4354512b87720d9a6e2cdc51ccd44a616a836e8e630e1c39844d9880a1362893c18f21a1449616a836d2202051a780c1471e020daa7f4cfe909bd448e29d86c8a2431a6c1a083308fcf1f9c402511f858a1a5437b4f698b6a16bc20a8f689bf70dfc6fd511da22209741e0511b83fa0cba88cc2d5222f1a8419a4fe789823f9c6ef4dfd9bfa360288ac3430d71444e34b86da812701240495111858a0b921fdc3f907f5443e1b88ed2a21b0dc416a839106d1442e08690d8a2130a8c13750d99fd64362868c38721a10f163a387a1031e0dd46d9836702620dfc7a183c500f60a8c13947bf821a3fac3df510789aa050c28f51058ce236e26f8c3a70d3e1b7a26ecdf109b9) (q (ReplayFast.packedGroup 6 0x321c2d885a10866272298fc06d263b39ec018931b9e72321a757c8eb01723edc13c829d052631fc63e8c81035a3abc0f8875f0f2e3bb229ec28b08f6125c24584910c6232346458c89086a0324847853d09594c660648e8ca62f1764012902aa62b06040975313805e4c0a988c27f051a320464880e3091e3a62987c0df0ed14c1e23e83e9088140c6647821319011fc62fa85f7842a320a2fad3071d7a32449878c8716ce323c63e85b9257231ec2d085f7206210bc3af8c8b0fe215e491185f4a61f2d9c647864d25e917de63d85a10bed4c361148c82a61710cc984c42d07d6321a983cd9d0032450a757c8eb0b723abc6484e918c9e3a42982c16102c60c9e63a83271909471607e91c49e8f3b7c6484e89879a3a5a11ec27b04a63a0c744823c931f061436c86091e8e156a28cc3630a32061414c8c391b264c141dd83b1131e36ba982c49718720c8c19486790ba645ea981cc83041231ea980c0db01714bfe0b1827f0f594bf604b809f08fa11fc2408c89191a324403c842123fa3a9c6404e9d84fa0a0c6408e9d18fd3ec61f88fb0a5f730e473f805d18f600a40d78031004e0fc464352f9825e31d297bc0c900bd4bd6640822719054bce067865509594bc63048c90855f094c15752ef82e631e2976c31719054bae055829904be0b0282ec06f20b94ba663f92e79f4631da7b9c64d0b7209f4972800d1ee54b9613e80590e461f5c31652e38442320a3aac003001a1d52753c5b702f2125c2ec85c918fa323c13e88eb0c723a9c05c8c8b01b2311421a92e1a11e4b7e6d28c88a11f01c423e80609ee718b477acef503e1339e1048c82997f085c6414b67845a320a5b1c8eb0c9619346458c8105263aaa2e3cf73242d170e2e385c29653339c65f4a8d94fe2a3430f8a9596ba2ea41c08b88951b187c545ca8b166a0e245b44a8b870e0e0c5944a7f94fa29fc5468389154129f653e8a8b07022a524d6c98d135a26fa4cfd08f047126364c6899e965b2cb45b14b3396660e245b34db386ea36ca96ec61d155941fe83f89eaa5b725a44a0810d12b9336e96d8cdb08be322a96dc46308b23222923c0c91d86491a73ac0bd1ce9491e22c9246a5b30a2c03052d782823aca6d9cdb302fa0d9a4c7c17f0a2a05224c6c98d131d41fe83f898a964f0e0c1c38b26a5ab04040a24b9d81ba3c6a5bbcb4916ee0e045ce4f999f324202969c201046d4b460ee90c686d701e403b807506d60dbc36086770a453266039807719314b3e298841123ed49b693690aea59b20fc00d8013022d332612b8255199134d61b88d349baf375c28852cb86f220b27d0c2c71f414b2603b807505aa36ca475cff711d53e2e052801300cd168663d85a1190d3d1e2ac85270a4524ee276841e926301dc03a8930926b0de47a3493186e20daa477c07700ea0dcc7c548eb9dee23aa476c58f0cf123ae476893111d6178447749318bca17a449a48ed926223b42f7893aa58f009401182dea0cb14c420890651ee9496601184d31e76496428e4a4f94a2294c7ea8a4ea58b0dd4130829306da05f405c5159804e050c8ac4445888a152428e52c38b12008c12382dd1e9e3bac6d9849502861152861c41721854b0612383750fb209d495fc0d501194af62c681d31ee90b261bd81d504dd0426164810905cd4aee24a8ed0a573036402149778a6a3db24a2c977132204344a252b78cf619fc28045e38bc62c4c2f38b14a08f1f94823865f0b4907ce0d481f2a56b126c3064e4d8d16393488852b3942e4ac630b8a20a55f185c50f52ad8c2e2fc2955c6170f994aa630b8986a54f185c4f352a58c2e2ff2515ca2d0c2e28aa951c581223d4a86102822ea53f2fc430b8beca53b032490451b58d163d628c0d181236a283a051c0cf01454a6e2c7860ea53314c4769529786963d1a94ac58f0c6a183a884c3811af20f0411d9108a52746bc013529186620cd40c091c702514a3e3748379073a3d1a946c39707b9425679d90950a393b5600b8ed4a517031c73f5289940e185c50552878c6a4272942c0d9033d47f624d91fca50718d488951158d364452940c34d046149fe24d84931e6149f634e86350bb931560638c54a4f72a8454d8fd51539315606580cf18a906562af81948e430154063827b0e413a0e7418e7ea42319fc908504b8a72412a70dc0e902c2386a93cc527028d49d61c482cb06a549ae123836b06ce19d408090b30c25339e93a8ce724d549de19e8f14a4eb05549354e6f8cde39ba939c0bd00bd49c6245842a8f3335e41c08798a4df1ba48fd86dea4db40dc804526b993a053c64b4ce782a6339a3b7c74f0edd49a60108114a4cf46bc08a526581de04ea931c6390492183a930cfdf049d497e0be83631e4906267888188a4bb141c0a3525b9fbe3732741ce830559388e13f8e229cef39dc0cb5255814e02d425b418983121bbc296925486ab0b2c1aa525982fe0512922c051004e103c922525780de01b464a52559dc615f2051c2810145494e6408c7b1c8231fa0ddc1bb0c2149462c385fb0b5d493e00a80668bef16e4818875f0fe217da926c9bf141e063c4ad4633890e18ca187c05700b20c3a379ceb1045d132639786f309924732925c5270a96147a924c1bf1bf9491e23e84a8a48b01440f34f178692077492282fb0d7a3c5c2d752458cea16ba921c3730601) (ReplayFast.packedGroup 6 0x18b23d2c75f056231f40ff801b00c21e92081c1010206174a158c5f518ea008c158816f1dc23232158c023003617d463a8127060e32142eb875f0b6e3a74773830500c2320c1588c81079a3aac645812520ba31fc7d18c7700da204c0d48c7b25d61092158c2b109323bc2158c5d702f23a743af85b720ba31fc2fa8c75024e0c1c6428305192230dc97282b100da0ef49734c379922008c3278c36856305e497282b1001a416c3b64ee785260a646408c7f02f241722fbc5f718f93a7623d8ef09d1f32147db8c7e9c33193c7a341f58062049492384a91912115c2ab4127804610a47788497191a17d463a847b02de122c645812501ce175c2488c8900e2049c02b87250f7a1c8c3eb8e190932324405580150b6e019c6228e8f191e17340fa8c7c9d1f10d432584ad0a7618c23aac75510153a1e9908c7c9c630c1c0f74cdb80624c2261bcd951915263e1a7902291db1b4c33c47a58176049405c848b191517d62fa875f804610a22fac0610bea1a8409645f581fe03f461c88ec8ba7174c2ed86788baf17d43af85d719211d7e011875e8baf175c2fa475f8bb240aa2ebc281263d17462e885d68beb31f41418c7f051232143af83630bea0a2c64880610f4a323436c898f09aa156a3d2cc7d050631fc1458c910c1232241448c850ebe0d8c63b834f0bea14f464580a101ce1424811873d0f66110c79c8fc48ebf31f413e8c8100c2006c13c85f50512321405c828318fe0a2c64880230042373415e8f630c6a40aa2facc7d05161264648453d85163244030848f1d390e362dc828b03e21d7c3de87970a790e16010806125f216dc1c281fb18f90e161c28125034e0074030828b071a01bc0388c7f19120a3c0d8849118f64c0462281f11c561c1473f438d8516120409281a710250e1600e816f02c205b46468c79190a125c7e94321890212146458c8900f23aaa116c6c518f2058418280bb014a3204030805b01ca320c18b8c8526220efc1c687911caa082499141ed81ce05147da418189020a3438f409585b203fc190403d84fa1fc463c80cb0932058402c80950b6e10b42108fa507ce0fac6448c8d190e3f6c7e2822d0f4a00f4647409584fa032c0b081a903e21d5c70c87a7012a323423f902120ba0e1204ac4991f4a369477184250b92322464383e7245a323a030c09500c2060464580b508624c6a030c181191601840c2c47d25bd01860308095988a018e05a80a71c6101860c08c8b024a025463e806100da000c0058c7702f605f463a8c8521323ca2030c5f518f20604645812500c2323c61b8c8d00c61c3c3de815d8ca21cca030c5f518f206046458125012a31f405a8e87192217242138c8700c20a241418c8518fe06143048c8d2412336c2af8ee680c30604645812503da025463e815d00c13a1e0c08c8b024a07b404a8c7d02ba4b622fac181191604940f6809518fa05742fa817302ee311463b8c8500da0a2403041258192033409241ed8b6e07b462280b5014e10b429fc01900cd07b62db815d016a07b4216842107d6322464380711d0d07b604a8c7d051207b4642853f26550e16038838518fd3a1e0188e8c830302d40538181188a38c60338019084938b61f984088303060464780b519061adc9944e219d0e31e20c0c181018a3a3c63c453f9c3e018a0c0cda5191230dc646853f016a0604710931a830301c404a8c7d00b2057405a80a70e0a1c2c72a872b0e6e3f6c3a78fd9050609f46428177030205f49958c7918ea31dc25d8fb50a12157409e8799032d14fe04b8c370a7e323261bc09518fa05740c1818518ea1e4e74a8c848a7f120c96f43858c12322204ad31f012a05e606580c7024b31e43f88c44812b4bbc0ae8c83042a085c1048c45191e31ec02a8f3302f21c3464686f9070a321413f8fdb1912025463a817518f20efc61b928b25e231fa04acc83042a0e14642827f188a3ccc38686f9042e323c0bc8c8d1caa0154718820918f64bbc39b872b012a1e4c6488c79024a4c9c15643859c62060463a809519224c5c7de412582ba05d40b981771c5a31d463b8fb5190a0e141c0812500da04f429f871ea5df1c147999030a5170a049894f339e66323c109820d19024a2c63d4f33a63e02d4799931a9c63339c63d8e31263d38b60ba81731c5938c62fb8c45005e0c14063805d0e0a1cac9958c83042e0c746478c751c621e4c9778c76a65706040be8e2d9c5a31d20bcc183030a05e463a879318f14ca679c84250a0614041fa93258a5a13c22d8c48525bd02562d88177012a31e2818c5f7188916c62fb85b100da31dc0b9903118f116c66228c85051a40c463c817302f231dc6468487264a00bc63d82070b62031c640532582f23234243828d00ae057470780c7263f4c8464050318f2632fc64740958bee0614646848702fa31dc0ae80b5188a031498f8281012a40c23c9d3210f2538b67168c768f274c946488c45190a057405a80b3190209fc74183050f261b142ec86429d07311464283bf04fe03146738c7b1d064c9e1298d8d18fd4c9662280c5190a4c84640864d0eba1db46738e55264739fc63d5321841e320a3c9c0c5077e1e4c1c653138c9a0ac22d8c06d02ba16869898e7a812b02d405985df188a0254143828d050231fc6428c81036e06040be8c7518ee081c63d802f1c620c1410285d31e72)))) (q (q (ReplayFast.packedGroup 6 0x28405d80a90052001c3828e2b03de0c1472d8123190208f463f81f1034631d40928fa32082059c63b414d814202ec0918c81029a0ef43848007814202ec01e8c4500ba05b40018006829b048c6408029024a001c0b687050e1e38ac3de80a1034631d40b08c79062205bc646816718ee00a405580a5007a3114081814d02f2321c0fa86550c9e1b6470c417980a20fac01381a703e216dc213414d8142068c63a816118f20c440b78c8d007a3114218814c82db02840d18c7502c231e4188816f191a02ec01e8c45241205367718c86800f028405d80ab007a311402a871f1c1e39640038f1f03e104960d18c75014202ec01e8c4500de01b404c8c7f18ee41cc00741238052068c63a80a1017600f462280df18f205840078c83060a0f3404b806f00da4ba204bc1a318ea028406f8c7902c202ec055803d263a3112014c0a1017600f462281a318ea32140b68097034631d4642816d007a311402a80a10176048c3d68705024a321c0a68029005e31ec0d780a1014a040c1f58026829b068c63a8c8502da00f46228055014202ec0918e0e824b00f46228031014202ec01e805d1889048e03892de8147048c70f8e7e8143028c0508497063e3232050c125029a31f405181a318ea05b4642822d00c2059c63b807502de32346d08c911d5e323c0508c8b0c9e3edc63f827d02f2061438686f9055e320c1118c7a830b0284645803d188a4a7498d40a38142322c1168125029a31f413e803d188a05e40818061014631fc1208c87006210c494e8e8d0e0a01c40068e2b191207bc24883051f6e0614642424187d610940508c8b045a04940a68c7d02f212642488c911912193c03884290b6e4b92051c0a1191608b4092814d18fa09f401e8c4502f20154030806f035a41747ee871f0b6e1d9c3eb8e55253a321c1f5902b085a324405b864f0146090431783bd07063b1c64240a1860e028209bc16118f102866d28c890916018414c82971f6e31fc0a68c7d035a08b4092827d0206390c3ab8e450f5e09041a784b708ae110c283813701410a666d28c8900e2122c1168125029a31f413e817900c20c1c82e82991d1d0c1e2db9270853308b4092814d18fa09f40bc810300c20c9c4054297990a05c40b18c8d0ae231e2116c1a318ea11ec092803d188a01842d88c91045a323423f84831916322471a85d71c4108b62d88c91034631d404f812502f200f47718c87045a322c00e8ea71f9d08b601e8c45013e04940a68c7d08fa10c46448723084105360a6829718fe0a7c648812502f232fc647864d19ce3c8c63d414d829a322c030848b0172007c4758c8f0b9a365a0a6c1250546018465f8c8f11d602e418e803d188a323c0928179020601842ec8497092232446468c89040207ec097831502de31d2092cc81045a3a1c09288eb00c216e41298c90824b0a6464888eb007a3114030812518fa0a2c196871b017231fc0a6829300de390c6428e5906a2068c63a816d060e16c43aa4351807a31142198c871dc616c47ec8c8c824b0d4414c8c9111d6018474c847b052223ac08180611d56108c64581250052369c1018384824b00f4622829111d601847558c8b086a192c09292f70e1a1c3c3f787bd0bf212b4352855d0a050d467438299192200f4030832d0e3631fc0a68e431c561c1401e8c45261600f46228cdb00bd0cb614588eb007a311403080b7065a3aac24b849119163234644864b086a423c1c6816b02e206b463b8c8518fe0d8c7e581a918f50cb601e814c853323ac0308253852a3ab201ed2f525c62d9c647832d192223ac01e8c8b01ba018424580b918f617dc5b38c8f0c9a09e40bc87f118f216e40d481f11b6e3964129876d18fe1d7414c8c84865b2d9c64788eb007a322c06e8061091602e40bc82a30fe231e414d82a1190a0efc9719252864f0c140c2c30725f100f62fb810300c200f40948c74807b1fc463c816116ce323c0bc818519063dcc1108c91007a31ea18fc16f034631d218ecc810caa05e418e81af036e31ec7918c7e863b12446448497191a126464881790206081418e9031062b10d418a431d82de05c4193431580aa01c4140847b1d223a347e2802907d6369a0f6d305060a32040bc810300c24bb46428351065a320c18e831f062a31d497d81ed0cad0d466428c7f00ea31dc894835110690cb6982830502f2040c1a782d507161e443ac8e55000a4bec1968c748e4709f40bc85b725c11b6664785c9192118c6210860c8beb01bc0368c7f08133f5c63b43d787d61022116d30d191d05360a68c448347040c0308128829b031463c817919020494645806119060f5c0d140a1829a31da04bce9518f9007600e8061012e0a54754401d82060074009801f11d6323c2e4902c812f31e46228c810bae11ec03080b9012e31f40508e83045a15ac23d80610ab102862b580610be9025e04b809f014201843fb9061060a321474b83bd0bea15740cb8edf0e9e16dc3ad45f58db211ec2ac45d7853e0a8463e906119090ac67d18e5d0dd24052093c6d922c5040e2fa8c7500ae175c61c81270ebe16dc74e82b118fa17642e68c91191e040c63b806d02ce1e9439186f90fae204c64293211902193494583870c61204e2fa8c7500ae3a7461c875f056231f40818c7702ce175c03687a50e461f5c2e68c8f0bb232442db806116c6) (q (ReplayFast.packedGroup 6 0x2caa5c5c6171715389e1e18e6b1ccd33ce30c861717c12dbe30b861916dd055e09a810d02ad337631c8f308a1b04d42868db4902f014440b4a3d947e28f23b7c1cd03ae009a156c0cb055a1dbc0cb4a3f99ba294c1c48a3e99df27a44ac810d13112b5e56f8e5315ad0636243828102ca06347084ce587020d5266ec38307022912624c61715f51fde6798ce519de33743fb8c489ba3185c50a41579ba2055a710c5890c0242ea70fcb73149204345724e19a17e1d0a707c9d91b43185c4ed428985120a14690476d84fa06a43b68da09c0b282c4dd818f12ad37b66bb8205053e489a6f1c14f23952a565fc910b14dd2a2e5458a949ba70e0c90b4dc581fa4c526dbc5b10a4520062f08800981f057c6074da1851238c26cbc68f22451126224925899cf0dd49354cdb86f24a5a390c06f0e4132fe2408ea298eb19cc63a4c9188b24c1a5e2c667178905361bd814c991f14c48c844458a4e1112646c33f251d322e2c7927c9913164c9314c87805649ca642c2931c4d320e0a7922a8d271a943494c398a5e30e22fac6e70be932062948f5e98ff01ac92b4c7d8c023c5a63dc52d232d31e61d491fe98ef0b648e34c7589a64762622c0151d251a4e342869298731bbc76c4c3787d63fe22a3c547239930ce6d28f1108e9308e3068613093242924cfc99f046d07d628d81f4980b01346f64c0180960fb4235841c87a70f241e986c297ff19bc84d4bc58cda19d41c243c7831e0f1a5e1c53b20792f063c0830a977f14ec89b8f9b1bd52d9e3238dc48bb31ba42ec4121897e04840f94203840606f25b1c68f070639c481b86cc969714bc75d4a518d3e44f416a83a721b929366d28470935b080487b49a18cfa363a4c6c52f1eb524ee1bc82b92205055e08681569043106420f804b1b3d1db63ab8e590e261db406086191c79204e526861714a1202e31a8f309003160486588210b791fc6309860d0536190a3b1c06f0ec51fbe027893a8f4b4b1c78e4793849a06f2174c2c705d11e4630090428ecf08bc14ec29d04091d763008f4c8eb70e7418845d98bb21b7a3acc3970bb245323aac6e906e24a32391c2cb0ff91c6e0ae870d8ce64872384cdd31bdd1be641286cc8db3040c2ee4657857e0f92317c161032517e6266844d212a13c209bc58902ba4154807804904ca04da2fbc6ed06ee39922fac69d0a9e18fc36d45d98dd20f7c1ee91fd0db9175e40e87890f9e38122d8c145029605fc28e45a19e3a10922b8c0170042045a29ec5ff222914664aa89e5021a2612277c6ef202d12de75f86de8813120c7df43cf86ea091c96190fe879b3d840f185b2871b0dec0f191bc871703d40b98146811b011c04643859e3a10a20d5c1e30d8206ac7c6830086a31a048e08678865b184c13a84952051007600e8bc3065a17c42f58c28865b2f0c6178599178630ca193c025049e0a6c8484323848e0dd413a4321a4f23aea18fd1111bc6439218ec37b23820c0218dc41321050c1e30b8c12855f1a2c344831b060e2d2c3438c0122922ffc30b82ae860f0c1c18dc6850d12301218ac37b1f050c4e1bd81d524ed0c461bb82cd24620cec73183dc860f1a24343863518010abe5bd8c148533008c00c8114852f2f5430e8c1a851714dc6084241982a4614611423d86e20f7a116ca1f0c32277210dc6c107bd07d60bf917c83e719bc33b833283e30f74377850283df0dc40a241ed8dda410c890821307b90786141905c8357103c20b84ef2379069e34092028347032c7084185848e184a0bcd00f081605b60138597049a05762268612829b07840898300826f022c06b8dc8824b05cc874809f23a5040e33a866d066103960ec90c6814311fc0b887ac813f03d40a34097931a26b41c38389134101860668f12807b0ddc919401d977e2f145e08bc8801f190c24a8612800f111c7984005800a31f49908006800b320c0028289190a0a2c64880a10a7a322c13e8c81007a31140078c790176007463d8e7f0e1e1ef41148c8f086a0184744815d19190186002803d188a028405d801d18f639fc3828e2b051232140558c39060a0c6c18981f30b6e45ea00ec00504fa086c640400f8142037c003cc81000a09fc642827b18fe0a04648827d18fa4bb46c640058142001c00292fd06210016003803d000a028407292df034631d401e848509060072002c005000e027c0d18c75014202ec054803d188a018407183211916324423f8097191a31f46418e890f250016003809f034631d405080bb007a31141828005001e31f2002c305013e068c63a80a1017600f46228ce718f6025c645831101c631e4051800503da3ed437c8ea1191e040c64881238bb23f3a081c0a1012e322c0718c81062231e432684870eba323428c8c84812f11fc2408c8d192217647d2401d992200746464029859e490a003c1a318ea049409b81250052001c63e80970646068c63a816f191a059c63b8c391f4a3cd42e94097814204940b687051cb6068c63a816718ee00a40038c7d0246025c64080bb015200f4622810300c23f5c63f9303035608f2092c029000e31f409180a1017600f42d08c448247040c2fa40078052068c63a80a1017602a401e8c45020601840a68c7b0352001c3828e5b1c5607bc1828c830246320411e8c7f024a0f3c63c880100da1022092c03d188a01840a68c7b0352) (ReplayFast.packedGroup 6 0x42ee310897096f72dec8d34c2b947e30aa784c67f0a5a13ba303c17f0c0d2a9e2c391ec93e7103c168912093971a1436546ff9e6604fc79d45a98a4e069a1f7c0a903fe467a14ac67d0b52465a07fc6ff0d3e0a5433e88eb0bbe16247848f4d1e0e42ec89881bf03ba0fbc16c867901fe47c41d389f313950fbe2c4867d07dd272e55386a50d56201c3ba8e5f135217cc4e54c358d4a14025fdc1031ff12ece05582c093e71a2434389f29637489c775863b08a92bce8d7811695e308e418b8232954f2a9c2f38af0954f2bcc2f58b1a8dff2a9c2f985e70dfe0a542ef8bb3052a2f8e2ef8f069767104420791eb0c322ec2553c2950bbe162485d8f070dfe10445f185eb154e18845d94be3852a177c2c490bb11d63c1c37f91e7226246f42088be2979713448e24afb8c422bea37fc6ff154b472c14a85df0b1242ec2f985e70c362a925dbc61b12e91bfe8e586ff17f617ac5db46ff986a17ac5e582950bbe3c1c1fe86ff177530d68e582950bbe3c1c1fe8c350dfe30328e5c2950bbe471e7838fb1a1c63ce21f7d1c5245e3ec41f782d51ee547160ef81d1004d46fe1cc832e8b1b162c2c69120a37b161c20b8b38a33b063c8df519789c619e28c8c40d0b593da62da840d1ed10ebe34f83af0aa21b7a8bed1751d5145de29386c2a29313342948db701ea148a19ad149066945d60539176a2df19fc2668678a2a301042784b398cfe35fc59c43ad875a02e28a5c3a3074a02e28a4c2cd063204a407982fca243044c890513787d6450a899c55902fe148a2c8c5dd092e164214ac2950be2416a894c0f50295448e663849b21392b3630f8acc852b0a5450951218222009a36cc19b067e0afc1ed423d872208f214ac5f320b50a4e3508293052a1b6288ac58f16714416352801c814309fc05051038a6211c2328c6510c8a452a565c61b15953b661fe8ed8a1ff322c6c992949f870dd48a846578336195a6f3c1bf2471068e14081a28baf0e248fc8539026a175a2cdc4c30b350d561c48d871ca2379c29a83550262425a381c52d1b5907861c482cb0d0a36246c08fc3100e2014408870302ca1e243be87a1090e49d41858e710196078287bc52f034d43a631b86390171438e31b84911e610c866d28f3082b3056428841258642049286ec247078942fe31a909a820b041418d8026a14f0acc852c2bb0171426e848842486a319dc33a8c8f06360d4284cc69d0c6a1b8a0cec0ab016a06726aacee70db9353e6aa8cb19a9e116c22c8cb09a9f353c2318cb29aab32d46aa845f1aa1425641691fa846308d477e8230a11f08d411880451df9420696385a09fa719dc2d04f2b8c362592759d081129515c62b88300824b0e5c1a281250eaa423496b82bf033d3a9615f8ea48c0f3cac0a382dd0c0d0c86092854b064104961cb8eb31fa60b3c1a28755211a3e5415b8124a10304344bc4405880a2702839ceb71e9d418630b8bba9e4b3c94290471b99ca35e4098823b0e3518162a5852b089a18147b6852102ba19bc92f8c2aa0bb08ec307505b9392410630b89cc8e47130c35388070f82166e391859b21011d6e34f875a9e1308046454d6fa48218321fcc66f07f2124c7844d6b8b1e18d430a4d019ade35ac2848d00a03b091c89981849b93105c80e84f082f305e4209900e904320846e44edf9dbe0d8c90e4edf889a0574308858f1dbd40f67b686730a5611340ae925f0a413ebe7999237004d1816293854b0ce619b428e86051f5d05b620e921d028605b281bc1dd1e9940c631a92249f5f152c7d750298a56405a190d14d0cca0dc4882814302820c82811c635202937a66f485668147031c051500186c605227fcd1c502513f760f182769fb714bc8ce4fd98dde14b47bc4f938cfe3e4a7e9c2cf1d7d3e1e2948f869f7f03bc7df4fc58ada1b0a7dfc5070275337e038806d19bd3ef633b84f09f6f0e048ee8d789f6b1b9c8ba4fa38cee0bf27c6d0490ce63db27c1c4cd1b052f7633c836524c11d661b8839722ae1d62563cac70c422f7227ac7c909e93dce3068613053649827b1cda51edd06be2c681af0b5d3c6622d87f4807f3c6401f4f5fa09e107a1ddc3b121c60eea64dc06b00e2326a3b8c06d0ee1124e28b849307f13d1e05688ef076d39b623e845b094e39b40414f299afe13c25b5c38916d5155679485549e6b19e4799c4d509a6009a794c55b0dce1b7278fc4810c9e12b278bc58919ba1fc2789c60122293c0e2378f36892b061424a8f4e84e70dd412382729de30dec8004ee780ee429a71bc06d1c6d28fe0be836125a928f651e8a3f14953b666e4916f1ed93b1e33f8f029d7f0e5c1b883669b1336046c490e495a301049494ac99592185c5684ebb92ae04344c34cc999920012757c06f04f61c7a756c247244d38e671c8fd49d5719c433a85dc9d5311d484384709d4f3a9c5ef862115913a9e30f92dc9d470ff474a4ea1837e397a74ec2450b2e478a74cc24503793a5e2268f309d2b076482a4e938c023a4630b89e29d1f185c4c14e8995d228c409a8ade9d0f05fc0a44e319c62254a741c61716d52dbe5b78b869cff1b7c3ef8deb8a6a37aa735c61715b5399621e823b1dd5398e30b89ba9cbb185c5cd4e458706389a721c61714e138f6532861714cd38d691083c29c63185c4ab44bd894a17cc25e423f850606b411f4e2b8c2e))) (q (q (ReplayFast.packedGroup 6 0x48c340875b059e19e40a085cd014e45d481a85291f5d050601185951afe3fec294845302823ebc95a85589ff7008c81a80b3212a140c34c86af133d1d6e0ee875b1ff530be011852908a636da3adcc2f0eb544360bc89c6a12b02cc05382c0a06b051c7c84ffb991e271a7d1c61712a5352e6a584fc9ef70b049504e4f9b2608ba6a5c12305f60c0c6d482d1224230bc1d980970aa633768c08d4a98df10ac8e7900483ff43a42ff81ff1d550a2e301828b046130be22991488caf195c30d896e8caf195c4b84bbd8cea2d948e04491892218525b2c44b0c252b262ca8614958f3dec28f41258b1e33740924aab97ca18746174aa988e6271e4e3861b0c32185c55449c7958e187430f8aaa92db2b2430d861f185d1d9e127800e8eb7195c4af894112c225b44b585d712e9195e30d861f14251736021806700820c0a251c44b1dd50fbe7f18eb686ef08e42e6822e868f142463743458b12308a198c42120563dba194d0270fe10c462108470853b4ae4915428b852208e2138cbc9176a128c5de4123868a048a0f8c9cd1382128c4e3412386220ddc0918657057e036414583470a0504967e4861282473e8c84a812324623fec11c82350cee0b4415b83310409048e3b38fa306220ddc34081db039e049411b8271053a00f41668123022201e475b919b0cf20ca40f8429d846e40d44cf829d0dde393a091c2370246007c2144123807a044475b81230c1909c67d18125046e425418883ef04e2466c198cda50b1e1a042e985db02460b3c9308614824b369415b8207039e076c7d190950ece0c441bb8681066209c48cd875f0b2a1d6c80291d5059e04945b2475b8b2a1a04798861324120b3c8ea4331807a1d6c198811121fa3f2c91750fda21a0e44819832ea12b07548ec47679f460c441bb86810dda1d9c3614fd9a30e468224fc49f141612844eb4fa39f460c447ec85029f470c441bb8fa31d0a0c0a802cda524713e8e1889187043e0d1c768c4f91d1b36ac215476786ee1d9c8024e4f833e0f6a3b3c67109d60bf23afd1c12309127e24f84a513b515c67d184f0877714c423b431186ee1a041a2831107763fec18186710cea010457943bb862208948ff431187760d141bb8ed1062248c42b890fd04721d9c82a86028bef106420f83ed2122008c2ca8613053617da188ced1039e0eec1a283770d021404376831124860f74357920308520b3c78e45f7849e045c8e943bb868a0ddc15f82b9056e1d7c918857121fa3fec6d490550ce219d48ea8ed1040a08d430184fd077617dc0074cb5a6323a3405e8cb48777393c84a863b0742153c1dd4ed1a30e14023afc501230e076c1bb8345043e401433882fd0ebe045a727d1d51c9e3b4430747678dda461c3b3444fa0aa474477541ffa1d207fc798844f0171490e3769043230e40d291ccfcf0c2948269048fce801f003c307523781561fc2919c29b049d48be9168d9b001e16546d3522d8c1e184403c8eb6868f0ddc1a386ed07c948ae7258302a443013c5795209a286175478e42579a2a32a412b8d20a40745a4727842aa3ff14041a28377200a13f4338828b00860bea8fec0230032045a8fdcefb06050cd62e585a0833f02a4059819e86630ddc16686a106620e6c16686a1066946462e58f1d1b4e168281ac237053a0f72769c0c5032d1d9e3b383dc9aa708248a24c5ba06a354c21a842f18b5354e62f84311aa5195e021806702260c0a145c6ef0cad090614582409d0b13ac76945f78dda0d1c1bb85f721720f7406f8e84a30b448417e51699f4a3f3c8894c278bd22842603c49f17c909066038c270a820902145d18505160902727c0b71c9d1fbe02787ef0046045a188d0430d360b3491886ed068e0ddc188839b041a0cd281acd5918ba10cc6a8438d871a40d287ed1fb0605400e34c8349227d1f9e3f386a89bc7374c6f18db4964b397c592459b8f82166a1e6d06508224af40f28f2883c7078c18083cd0cea45a21e6c1e320060c0418e867521890c561c08ce5029e46d20d5c1ab2006078c1e6831523b6105c8e04f1f881e47024a4c949135d3aee75d89e685230a441024ab99572186c60646f384de09dc6bb86f28b1b3dd4967858d20c90f361bd900b079a16cc33a814c871b103c20b84ed0719254e4a990fd136d0eae33b83aa85270a4414940cf819e3c7a0cac0cd032930ae3388c2aa00305f4800501d86ea40723adc6e90eb51126295844899b71bb466d43af8dce0eba2c5c58b2321326e0368c9a9b8b0c946e24c8f899e323a264c0f109910cb6196860e83db0d040f6516180e64b1263cc0b318f10e36801838c8bf314ac2fc515981964bfa030c16500c105e641f817886d70dac8ac419582ca06520d5d00303550f3680183cca2af455c8b04aa78bfa2a9a895c375225547ee0278efa9fa719bc7e951f183fe0acc117512b9b6644aa8eec67705da4772615c6771856492a200c40308022742273ceb104ed0fc633c83f109ce48028f5c67709a2133c8c782fe9e8f46542be40af815e3d1a8f1c67723bb323c1d54fc7a242463c18143ab85a2448418d91c087530eac1d48fc6a3370d141bb867709a2133c8cd51d9857208e28e5c2cb06b146f65a2910b148538760be8e1c8a470ecc0d08186828305042914e899d122b5a2b8c2d10ae1465e1628fe9821a3fa2615c54b1855) (ReplayFast.packedGroup 6 0x20443d0804f059e0dcc3118f6f23a203d41b4837f21f5139e02782cf06e63fdc2738505876a0dfc1b480f5004e103c8fe44e78c4a186c54d4467812e0fbe1e082ab12e90ee61c1838716550d9e5658c30862314d43118f8c86032b1430d8c2885ef0b3c09181d5048e1f64159912a83ef1e4c12681f703910a3e30f861715a507261b383b903530d9c0be836c812301141a483ef003a180c09182e1051e0244758822704420854014844f23420ecc5468d1f19b232e46a08d331abe00ec12d81a903921d4438a8467018102461f7828f20b6024432b81d506f60c0433a829f88423b043064091851e01141a483ef003a180c091809103aa0dec0148301076619d404b82f70842122c3f8409189ce0fbc14f831101220cdc257801908590c464e3852f0621139e14783ef09ce07541bd830104ee19d415985d30c61139e938842115510bde6338d5f08623592147c3ef051e01042468066851f0fbc14782f59aee0bb65e29004851f011417b834907de180c14f8233051e01cc787804704c20acc95f800f0a5e16542cb91210fde47ca147c04506920fbc30182f704660bd41768123051e09d412286810a02402c08986a310910a3e147848d815610aa147c4211e160b0405b828f159210b2227c37b04ed105e0ea896c87df0a7c20b83ef0a5a3ec427884cf21c6109220bc04505da0fbc2c7868109ca36942e7860c880b172419043ef808a0d2428042f98c2e2d820a0c14112b10a7e02283490a0507ee640918083b7270c20289c8839f3c6c14840af882e3c7a022c045015e0dec1b98559004a076a092cfbd05fd01169688125008a1a442804125815e0dcc1bd81cf1b4a04920e7c0af039e3bdc8f583730b1e0dec34082ff0ce236947b941cf815e1b041bd82f105f2048c34083730226073c64481fb053e0ecc1f7844f09190a7e09184ed053d123676a8d44889f02bc1b9837b0a450fbe05782f902261a041b9837b05e2073c0fd8c8902461b041fe89c7053f113c1f7822e839f163c77b8d7f039e183c6c9824f23aa02a48d141cf8ba2170c1184045815e01140e7837b06e60a7c0ed4475891a45f214fc1cf06e60dec2c78da509cd076e2ac859518dd011614f82ff05a219d405786c103b63f8c1bd837302461d6c0228475106a1d9c30791d71c9d11d605781db0d823f8c14f82ff23c61af48018504808b38ec022806511dd0a7e27e896f015e076c091837306f6163408981110d823f8c1d98eb7053e2a344f98e3b173a019c23a9175089a33724f9c22f09da475c22743ef9c762e7423c429f9aee1b041f7922d053e003a4b7c0af0d7a400c28148ef8d8248f423c444f9e1e0b04071847883b702bc1bd81db11de0bfc16982d10cea19c433b80af06e60dec34089c71e9a17f482a8ded089e1d9c02291d7045d23be05782f10d0223bc7a685fd0b12415435183f091df02bc1bd89c690bb18844b941b7816e02ac00782c1036e08ba424cf1d1b4e45ea422cf330a3d20d62ed8f0b1ef60a7c11748318c2e285a414ca1f0ebf186c4b946918dd6400a32ec0b721f118560ee9054864f16541938b648bef2e0c5d2838116b1176e05480ab0c85175634886cb1782207a2b8cb2d20a615c22e9c4990c8517366798c308b971a048bb457196ee2cbc1c1838716450a4611c82910469148e0918a8c89cf184c919860c84e32f64138444f8a4641521c6c83f185e3f1a0f0c96112e225d44b1895f247e07821a8c96f12e10bf626f8ab4853b2aac0a5c6190c2e2f7a0a0ca0d031e26f2057c14b0b9a01940a091fb03aa052c2e68065028247ec0ee81cf01ba3ac405789c70bee06920a0c14b0b9a048c75880a702820b3c6d491d31f223e540ee8111221a051a0a0c14b0b9a3ac406d92070296173405780dd1d62029414e835105f60bf40e781dd028244821a8c14b0b9a19c40528065238202bc296838d06a2476c4e3438d82961734054867701ba3ac4340867124c2029403291c105a60b44057829d05e6113c0a0c0a7015613b44e3852d089240340a0414b8296474c057838d09f21bac80191fd0851108e7ca89c6871b1404057852d0d023f140a591d3022223bc6d481cf22420b3c7ca81230d020fcc78e8c810d46176c81a85cb212a08da0a5c14b030f007c05884248297052c0c38ef103aa3bec00c80af0a021bac801842886ef383c30c861d14250a2e2978fba830f1a0405781870dd6363c0c381db98fa271a0c3c5010297076c77881131f2a0b4405781d50a5a13e41c6828b029615ec0d3414b83aa47c47788eb51f2a0b4489082d30cee14b409183b30d0230bc0a586c30ada061c1bb842321490c0e4f98f5283b702bc296868109ce0c0c17e8571039e076c33b86710cea0b4c291d1d11ee5139e27681130222139c0ee8f610b65139e08884e7231e0bcc0e780af09f2139408986811d6e19e4351867907e617542e991910c2a3f2c11b44e785f6044c3ad89c68283156c2be40af824606840a088ef015e139c96688311092217441a88290bae2112273c07300ea025c32e882883ff02dc5d9414189fa05047ca82d3059e19dc1688ef102261d7c617814b03aa048c27581a70de21acc09585530462148c0ff84e7047107fe16882b3057607fc1024141828213f23adc2cf23820c9c5de4559885a40ac21080b7037505066a581cf03b61d7c2ca80231afe)) (q (ReplayFast.packedGroup 6 0x276a014c045015e0d2480186990d7a1b9401482cd0402445c6fa80f31e41053637386352536408c7da8243045102be0a681ab029a287c0578dd08357077420b40afa18e011602283130355011602280af00521b940d5837b1d8e43dc27e41ab815e31f432b4125a32a367a057c14d143e3744057804503aa06f2057c14d015e07744b640af815e05344b640af837a011602282cf03560a746d44045835602bc0228313138e06ac0578045062606da08bc1f903fa1d9a089c6730b2a107427841118c26183431e8fc8815f044405782c9022202bc09282f10d02044c299906909fd044e08882cd024a0bcc16980af022e011c089844f05760acc178827523fa19c409186e7096e02d42164113824a02bc8fe8112824b02bc0888125059330ac27e412583563bc408882d10ce20fc44e3861516360fb477540af82220b4c168867703560b241c68529107e0dec17782f1024a02bc4e342c982221a0416486e505f60bc481f42fb83560b2463e8ef1138d0b2608882d1029a0b2442c845d09cd0b260a6811105a219c40d58ef107e23a9c2338b1a8223044416491fd03563e54089c49f138d04461648113022206ac7ca868105f61a5c2728679105a3ada17dc14d03563e5475381ab1f2a053463e81e2859306ac17f829d83ba108a0d5c2c903aa06ac1a4814d1e9a0a72164c349029a3a9c0d59036845315441d841ab829a0bec1bd82291fca0b2412281ab08ba0d2414e45058cda1b3c30644e7829a0a720d5c349029a06ac14e44b78762355425b41ab85f60d240d5850088bb117430a449fa4021852233c40f0c290fc61278dcd016602dc31e85550dc5078e0f189728757183c308859508a90c0e0a4817d02fe1b7a17dc349029a20a217bc9ab070226720f1c6210c362f920a6c68108ce0c4c0ea837b005232640f18635029a0bec1818b4b21220eac90f41e388ce0dec0ea814d05f60b4433a86711de20c0c1898c990d020bdc0f1829100822b445de8efb0896102c13083ba85ef119c1bd81d5029a0c4c379414d8d02119c189802906f60c0c5a586a509fe119c189802906f60c0c64c81d5201647740a68eb707e2083c74c82f687e3119c1818313193247740a6802903aa0b2412282f786f63b1c80591dd1d6e009c17b920c867b4b04023832283c71a940f1860286531a94301430386ee078e2338313193200a41bd81d50d0218547a685890606078c2c6840d082a47047ca82291fba11bc235833d15e50c0e233861506f6075419483f1009e326418191fa87e3119c0ea8f4d0c2a326411482c9048a117219ecf6f0d9e3d72194c32908cd07c624f81f0865306ac61a41bd8b1a14020dbc681059a077419e8f770c2a16241f8869f009e3fdc0918dbd037a103c89083290156019c0db44678cae07741f7858d186911766de840f22410fbe1f7861921750fbe4ed861b12cd09263698d6e837b3ddc08881131d6e49dc36082cd1b52048c2668c2f224207e40de824907de457c19781831e5a425a1f7d0ed175a147a048c83f01210ee624d87f0866f0cdc23843738c2e2b3218ec31d0c2e187c549431d9522186c5c342fd8c6a0c8217bc6cf212107de2fb8b271665078622e8eee81233adc8b74029808a0d240f08a1f03c22884091809125a22d7c0ee8f4d0bbe1aa4403878903c200a44dd83b9076a188c913823b135235e44cd41e1808a0d240f08a23024601141a4802903c20244968861503ba3d3411481f709da06ac3af41f787fa26f459685890d021d7c1bd8fdd1f1e3dbc31185db1e6e078c08392210d061b2c40e88250f121f043d084df16ea44245a341e183c207dc091809125a22d7c0ee8f4d0bbe1aa440887a10052185417b84ed0356119a17bc1e103ee048c022809125a22d7c0ee8f4d0bbe1aa440887a1100e1f043c4802904523fdc2c4861505ee0dec7ee82c91f1e012c11d8f6f0fe246cc2ed80b509363cdc7818f25081a47048668b5685ef0fbc30d8a7c83c307dc09180450692024496881dd1e9a00a4114861505ee13b40d581e085ef0bdc2c4831d03c20dec17e8fdc863b3fdc20a840d063a078630d81e085ef2d7c7a685df0d5220443d083fd020e15c487d83b483ef048c4df8123008a024496881dd1e9a00a430a822903ee2d7c7a685df0d5220146c3837303560bda1b9cb5f1e9a177c35488051b0e0dcc1bd82f686e7162417b8fdd03c60bf67c792371e6d07de0918045069202449688b5f03ba3d342ef86a9100a361c01481f70c290bde30d8a7f24f507de7a685df09da041c1fe85711faa26e2014c04506920bdc50f82f71442048c02280910c2a07741b98589059e07dc1a492d10052013c16783731e9a177c7fb85050052013c2c486810c463dbc8e886a3235d0bde048861503ba00a409183730b120b3c0fb82f71e9a177c96880450692139c56a861b024601141a4809125a2185417b81dd00520dcc2c482cf03ee3d342ef84e70a46041c1fe8acf1512417c40e87c10c322ab42c682fc8a47048c022834901224b4430a81dd1e9a177c17b802906e6162416781f709ce186c54f44e7809e3fdc5af86a910221e8427385230ab2009c206861b0c322aba2acc2cf06e603d41b4837f07dd148e30d8aa089cf2d7c35488051b0e013c16783731fee139c29183b50c3643941bf83690c3203d4540840d004d148e5af84e70d52) (ReplayFast.packedGroup 6 0x1aa440887a1100a361c1bd861704a22bb445688ab031742bc8cc90e5031a40220b4ca31147628e48cc90e520be0aac3118a37244a2892099c1790f2609440b481ad0d160b1482c86a9100e201440887891b0e1df43d082f902660c545c5868b061e46648729009215e3704065827d090e062c30b88d11c2104ce34586a9100e20143be90591c9a07040e38e830266185c5d541338f1242a4162868b07121fbc93a8e5322ca0c342bf823f02661ff4264876485f305e434586a910221e84402877d1b0e201c3c48e4d04a228f48b282f907860f0406583731af21fcc7918fd51c850dce5258a4910ca165217cc68b0d5220146c38a53148e147c52741ad82d206b41b98e2b05f21d6c73343738c2e290a0d6c1790c2e2cda0b4c79304a205e43518add0d52201c40288110f12361c3be87a11cd610741b9844f1af233941c0920f059605a41e183c100b206b414180cb0ec6175c09a86171615175e51d8a390c4e4392227c61715c90dce226871b15ca2b9c8d48373089d10765778adf15ae10743f781310e19166e517885f145a165682f86f28a3f163c3f7449586461c0c04491528623439418890ae883b3a2457741c9848e07220bcc179071b17c48204179805205e43c9838d0cfe1a8c2988daf25610e363c9841d06f21254374833d0c2e0e3434591bc871b185c75d838c892b147c0bc84951bce39322acc52f193e36b4335866704dd147e0bc861717fa469c538810d07191256522842d169110763c98379092a1ba420e833d872e0cf220ec4950dd210741bc86a30c2e2c0c56d8b1115ca1a2c3548807101e1f042cd87df1616377458286691db236fa24ac17907c11076351852f193e36b4335866704de1a8c0bc83e10c0a185c5818adb16f62b943918b0a87c3185c59043938dde0dc429786c30cca19ac1cb8db91d7e453c8a686dd02fe3cbc304919503360494238908907c10dee30b861f14f50dce3118f3086ab188c912431d889a061480e86730ab109be1238f4b092a3eac1c9417980520b4c0bc88351cce20146c388070f12185c3c98379063a39340df82b90fb209bc11d927513510c7651c8b0b1622175c82591f90a3e2b92169c617133505e63518e67100a361c40387890d0a11340bc831d099a320490e853502621b346c5837f0c463f0c308823b0c2e0b4c4d4431d82f20c74351844d1cce201c3e087750c2e0d5433981850fde2b9470f837a86ab399c4028d87100e1e24342921d1eda04c429a8e530d9a362c1bf86231f862924572910b16e50c7630b8a4315b610b45a241798d4605e42c787f1099a10720bcc6a30a56399c4028d870d0a1b1417886730afe16542cb921d1eda14d4366837f083a2124733880506aa14ac40387750b32187c30b8373063a29ec88f837102860dac0bc804b1be5212673388051b0e187c54390cb150910764248e67100e1dd430f8617083a29ea424c61f0c2e2a1a41ac6170d461e4c2978dad0cce1bbc1bc8d910fe2148c7ed8e67100e1f0434285990572046475d8c3f1882088c3ec905b071a2c2c8bf8b028fe341247b6862323711fbe73388070f123fc493a862320b91e4e30b86828c73091c912863903911dc616782471ee211546d98023028d17660268ecf02290b6e16d85d88eb7201c40887750f121e846f1475185aa1c0a1d6c6e7075e1a7c11486db204a153c1d647039e9637ec3ec44dd821a0bac2d184dc829b40c40a646ff8a6a0dfc84c459f8efe1dd42cf91108de7393416291a9171a46641c390af1b82189c0b78de523691b8e30d8a748d4718746d04641853e0dda27fc4ff0c8110064ec89e307fe27220edc40103b518f631e909c8d230cfc10089ad235a39e2341c61f12e1190658a861915ed18ee3e686318c2e3aea30ac067210a01047c345f79602377c5a145d98b2e1e4a2c9c4cd185d0d167fb83448b1b00542c642038b26080a2e9c59516c9041664781048ba300a494044c980ae13222e1c0291d89163605686fe8ae3139c7d745599dbe40f20b3c1670ee1155605b8f168a931a3c5e1454781aa458219ec24719ce428a121c24725820bcc19e801500323e1c22a867504863dc222ac185092a1152291c67f0e05147e1bf86231f8513fe30e8c4887f74b1c1fd44e780ea01e429044e5853a3b9a25bc0c31cd911462a484511901127e0fc8792891f131c9094369a1b60da20bac175065d119e377852d22c615f2101c2d7040511768d68e79065d060e0c1909688470e7434f85d8837b108c0de444f95ce2b8c82f8ade882f105c57d8a7a885b04347f590d70d4d108e30d86191501107655992191459105e30c861b14e50e366ff9057058e2caa1bdcddf05ce43545a243499fbe496c8ea83da865b0e5c1b886e90b12423483583e086271134824852b030a1fc424d80b51e490bfe1ba824706590bee226904902ba09140138f331e763db408088ec855b09fc1df82ac853f41542c490c7053d09de360827685e74b04025832285df00a417742f1889a41243f885db091e3aa2177c6a506990b4e7a4835905962b6a168c6ef22ed0b362ef8f4c859305bc2a342bb8c6a489a159cff704510a76053915484eb10848158610848736cc0a342298c7a18ec05c41dd8dd20e7c32041d58c32185c5c841bd950e188459f41b797e218645e641ab8a5a476a057c9710c32259a022c6210c36))))) (q (q (q (ReplayFast.packedGroup 6 0xa7a0e0c00f0f221404100800f02be06ac2144183801e080419f815f0a5a41c40f1415f8f22140a033c66f0751019635d8cc0801f003c34f839d198e448c348842a801f0cfc0e0839b02be08040f7800f057e08ac0338015003204a490a91e8801f07bc0e0833f02be1a8411f839103061bbc1188f971b9a08041cd800f07ca1b040fc911717fe14040ba806501ba119c6178b6c83f31bbc19f83e50d823ac47cb86a1047e08041de8305206604a47728b29002a019c0f380dd0afa458c2838a2b04ae345c7fa8cc91d3e1d5c39c8c83193a1d8468541ef867e057c0c186ef04623e5c0e0839b07321a8411f83911b9a003c0f782bf092107be19f86ef1f2e1a8411f820107ca08bc0df81e7215a005402681ef165225644a3895b0e12250a0afc1c107220e6c0c186ef001e0cfc18282311f2e057c75881f9057e0874115801d00ce344465b8017002a01046e6812919ae47843fc8ce283f307e419f8603091a467a0afc1f907220e6c19f830504223a94301801d08f634bc11a8c5f1a2201647e580c51a7201bc74f82831cb21c7c0b0815f19c640cc67e42118c0608da0fcc33f0dde3e5c1c883bd1d36364c0fc8eb104220864105801d196e344469c81f31a7e338c68e827b00ae058440a41f987220cfc3778f971b263a6c0fc855d04720ef41098207003a344462f8ce31a3a031401781611ced08e6301801d047242b47fe8350846307041e581830dde15d40f6d2b70d8507060c186ef067e003c280852d038207b435082010d2226b48d6857d0252495405a82d7084907b619f83db0dde0f7c11e8501126a1b64301801d1a2207cc0f68043042239bc11841ed867e353415b83bd060a07b419782351a5e40cc1318cfd07c634e20f9c47b085507b66c98d39050a01bc62f82071a3a00bc06281631cf5070600785010cfe060c36c833f033215bc2bc81ed03821a841008bfb135907b672580671d7a00540f941c183060664377833f126a003c0e08ea507aa180c00e847b1a9a356c0b882ed1e1207b2176c32f046a311409441ed98be35646c982071a7234740378285005e4c648d08c5a8383060c377833f126a1b6400783bd07ba0dc4301801d1a9a34fc8cf82391ab6356462f827f018e364c024817108fe015469c8ffd00de384a0c1c00f0a0502ce07f83b4801f1a9419f800f03821bb4187400f8166003a0bac067210a4542059c33f230e1bb40598e8d1f2d02ce0f6833f0d3608fc8c38dcd05d9003e0f6833f19b6461c34d867b0306127c2bf8175020602cc1a4800e830707f48c3833f2086084c1ed8dab0c86385410681ed19b6364c27e83bd0306183c8f287690176460469e8d371c82346a38dc5fb0d711c365b391408e0714ac87a46f38cfa162486282fa83e742c40f993248d473e94210842907ea1472341c7cb219519a63758f1286e7045477280210cd1078e3778f1306e6078a277c67d09dd0dce208915d1e120dcc2c490550ece19a40ef80b31dca31ea0e0c96d0382271a334c117237e1d9a333c52b089a36da024c049203d19962fe91c68c7b162482446278a7618162b08f9b219517c661389c88baf1a6c2fd8735209e161c33d820118ee0fac8e24593899a14a42c4916f0b2637245b6455ba5b6186c75d4547881a10545b6442386f2108a28fd23d096512be3118e9682eb05d42bf44918b1e43a424880b8889f0a6461b430f9f2e15d487a41c18d3608fc82191870cf60dcc0e086ef0a5e113c36141c18cf61bbc29786c3230e0dcc0f6851f0d820a3c34d823f09f200a419384af0382156c2a38c39002a02e40f3830e8b370a64214459598ee009a0f6c2d507220dc40f642d78532323a0c1c1830b2a0cba0e6c2d7039916568f281168aff46c48af44678336119a187c067061d12be0558447095e3aa22a3c1290ab630e42a380b8889f0dc415b83c90426040c3b341c1889e07022a3c3992235147e3398117093f1a6c33d83a98ce619dc9484183a066060c1d4444f8ad63db2222c69b0cf617fc29e86bb0402163c2ee92910cee126479c802909fa47a414c84f0883b2c7c2f08b1c87c30b547a543b98a7620021d7cda5186611da1d4c52906f5086e35d821a84e309c46128c0717910e3616a83a71e9507360e68e9c866f14c419b83ba86f71334563418d9eda11340c64373873a448c1d786d90c7a02e2191c201222d0c3e0fe822e85f3111c8a542d385aa127a118d08f046a08c40209324851f066491d427d8a5e47d422280b8847f008416b81f91e4108a60f381b11d9107062268820831b0ee4306418ba122183c1268026826700a4099417986ea091c0d686390ba6062a099c38d0c2e1a8c099817925520b4c72681bf02d21a0a0bcc61705a61a2c35488070f120634954905902f226ec18a89a8831b4aa4169868b02f21aa430f8e4d100e07043c4868b0b32185c4098a491af20e048da86fd01961daa0c5c2dd0edd05a61ba82470646022404385d300e6454c8ab81a9075208a42238610826705e4351813305a605a40c58e4d037e06b4147418b82f204cc16981690d1605e435488050efa0b14187861f10221e846c386a31c9a06fc0d6818d0c2e2a7444a818a835b0dd412387d90646174c039808922a6455c32e8546831b187c34586a910221e84402877d1b0e166c51341698d161aa440887a1100a361c0b483e10d16) (q (ReplayFast.packedGroup 6 0x34aa03dc0e3199901de04f8cf08007000c0558c43066a01dc65480d101aa08da03bcc430156000c19a8d2f1dc6349c09480d71a5602ec23184271a46036c62b848d00ee34c403d917b0da6366a03bc48100ed01ee69380d71a56118c03d8003025202ec62185cf088234a423e84a70aba18d48ba448d83de1ee2220c5170926069414e44278006035c6958c4301560cd469781290caa273219ac3351f49000e06b8d2b0156029c0548c431a5a11fc001855f1a0e036479e80df18ae32a4691842708820cd421544418252035c69580bb1a5e321c32a8fb8884f000c05380a90156035c6958d2d0abe341c79e8427195107be0948484801340cc67840039a5a000c0048d29088232a406a81ee888334b400180091a52110462b80db03df348c140827b03de34c2242ce55190d110606b8d2b08fe04a405d80ab08821c3c3de8484888304a4643400981ae34ac23f812900121ee43db8e550f5e110469180d501b61244654444181ae34ac13f827b1a4a3484220805f80be349a220d0930a0e14248008cf080bf02ac79c40098252035c69580bb094e116c22c8ca91a4e035469182810881000e06b8d2b1a5a11fc09480091952034406a80d318ae348c00180cf25e612346988d2f1a520f5c0f18d268007315c68380d71a5604a405d80550f721ed472a80610006017a246c12901ae34ac06792f31a6238b4697400981ae34ac696847f025202ec055806b0012338402b816f0f5a1232004c0d71a5634b423f8129017602ac05480a50012341c06c930f18ae348c015805f205e1c3c23187bd1a4e033c220d2f31a620f5c697400980d6035c6958d2d08fe127c3d1806100123694694845b0881127e09480d71a5602ec055848d8f6a1216253842788c61232094c0d71a5602ac0948d2f085e1232094c0d71a5602ac09483d70b92349c213842101b603446948cb11a4632a424287110f463242094c0ab1a6204a4246cf391a4d04a60948d2d01ae34ac24080bb0862315c06d80d101b2348c6548d070c9e118c242855f095504a606b8d2b090202ec05580a71dc636946938d29084a10c403884590046006462b8d9d01b603440948d071a4632a467084850502015c0b08e3e890b03041128d1483df182469040e382a233c407a907881af035c69880dd01c607bc11b411b8c1234a2070c0290235035e24f8d2d1e22349c0718d230502037462b805501ae32a401580e11a0e3694694848508be200c678848d1db9127e0718d230502037462b80d7195200ac03580e11a0e02ec24381651cf512466438c56891b1c1c38987051e22349c0718d230502037462b805501ae32a4015806b01c2341c05d848d22b21eb4692816119c203ec248845f245234a2248c08304aa3f5c690448d814e02a405284851a52155c28d91950539109e62b8d2b0862109c693447193c2063c4a6445d88ba3d320d7c5fb035d119e34a83870c4a40e222ec44d0415111607f8818882b441c09b858902ba093420a8570883b06fc166440d85561cc21f1c58b238a3da2122c1370b1205741228f7d082a3cca0d7c69b0cf61cd42c384150a8e19e479a81af18e90f7e34c850087b33acc4e143d583b23d342c481d91eea180428043a9a40a1dcc6ea8e511e7e39947a4439b8a623ca21ccc4cd0ccd0e467cc91f8871f14ec328870c86e714ec40d8d9686c3146c920435187d2117c204918b01010d2630d895c8377107458b4017802e49a203cc06f1e0901de32584a880eb141c2a9400f80523fdc00740738052003c1a48029067a004c00d8ff7022a01cc7f9833d06920e641ce807680e701cc03a839d067e321459488770c2e21ea03bc0b100f201dc77c81ba86930cfc014800f00ee006c03c80ad02524794309433d85aa34d4187c029001d0bfe1468487071e1b1c3ca426f8b12431433e8375063a091c7a781850946455c8a992bb1ee209bc6d986391b064452179c6990e350bc62c4824720aa0bfc0ae82f285db06fc7a642b78b0e17ec34c8d5285431f043ba84dc851f2eec30d8aa320c22ee4142c1d9053d0a0e1c681c884c70dfc1f042578f421dec3c78de2847b03a483742398d824322118c1b10052079a109c3750dd20cf2108c52b06260bc2106cf710cea0612105ceeb0aaa3f22103cda524e2468423841c986ea19f418e85891d5a091c86285d322ae454c1508f711b6607246c186d483f33a5420680e50b121bcc18941f3a10210920f7c5c91f9d078e23e84590ffd07061b08fb2831300c402f929d018a34220c1c6eb21ed059e2158429015614fa0afc44f0851031e063815f0a061b9429e415f818e45a428140c78a06111400780c70a06127c5e2842b225a02dc05a83b70afd047e7d28fcf0db5031e1bb84fd04020b5c214400f801e1e44280833f02be003c2969071018e059c87e8665053e047c02180a90bb63f24913411f867e031c08f80ff001e43f40b3815f0a5a41c4332829f0306077c11b81890b3631ea0c4c52d0cfa06241ec8d1083070cfc0ef821f0b4e16ac147837318f5057e0af800e823f0cfc007815f0f22047c28041678d3e0e7422e8cc6823f14b4838866503c5031e00780c70432082c7a640c7801e1e44280833f001e1e44100818301fe140c296907109de364c0e081ef053e081c0f98c5f1a720c141478d3f1dca047c063827b19c6059c67e41ef841a) (ReplayFast.packedGroup 6 0x11fc696856d034e046202fc04d008e0fac070841f00be013c7af404d80620004046852f1c5e3c6c62b8c4304d20994136807b1dae348c69090631a5a15ec62a8d2b08fe341c030804d1a4e10d427688171a5d01ee2b4856d1dad0186018855d00c24a7474587fe80ef000484240618002115c231808d195100c601884fc80bf0fac198404f81f203dc1f58c43009d00c60288d2b00be014469584ed1a4e018426b80011e36315c018929d0e0e1e9c20383e90005018600084311e36315a02fc4ed08c2349a028c0011b31013e2e28428808342c467040358002493c73c8d2d199a00048428d27007633c40a78eb1195202fc1a88002801300a408c40039b4a34a2000c0011952034462b805501aa348c0278d2d0082341c0b280d71a56157c004847f000604a405d80a7009a348401a82511d020ab4382870b0e1e34943a787bd0382065c3998cf1054e38da026c05502ca11fc7578e551d0100d60008ca901a2315c02a80d51a46013c69680411a0e059406b8d2b0abe11fc00186750ce219dc05d80a9188606e41278bdd06be33c4692806d077e388a000c04f1a5a010468380d71a56157c23f8129017601ac07184a70f6e1ed43dd87130e9e01340ca8081000200d401580611a2a315c10e8d23054a0212026c04d199a01046838009014e054403b404d81ae34ac0278d2d0082341c2af847f025202ec019815500a2349c026918d0101013600480d71a5602ac22b845b204e34a2020c04f1a5a000c05580a701523cf406f8ca91a460104666804d0e76017c1288255084e3484678816b0372093c0a980eb0271017e0268715014e02a40558f3d1952036462b802b0012035c69580bb1e4e3c640418d271a52115c813404d814e02a40558f3d195203640f78c56808300240278d2d071633c40b58003008206cc05380a901563cf4654806b01b2315c01580df1a46035c695804f1a5a11fc0948c87196a1c1c13f828104f61c4c6928d311a420d7c127860904a23c646944041814e02a40558f3d195201ac06c8c570056037c69180d71a56013c696847f025234546438cb504b61c1c140827b0e2634c46908f19023500262838009008233c402f8ca902a2054c6838ccd01b2037c03d804d045d01ee001850700120104678805f1952054c66680f7009e425c08e405f809e000c33b85070082425c2928cf1001202940698d07029e333407b804722f2114c8e0404181ae34ac0278d2d08fe000c0538101147e0514692836502e234840208ca901a203540698c571a46341c390855f077e1d3c76940418006002408080a7028a0d94690806f147e3494144804f1a5a05c402f8c5701b2341c0aa80411999017e06b8d2b009e34b423f812900564c62004c0d71a56013c6968003025202ec0048ca900d6017c68380d901be315c6918055005601ec0608ce101b649946788427019e01fc69280a10e21036e242873a819f28fc00140c181fa42c203dc04f1a5a000c0b5816f02e233c46708d25064a3e9a02fc0091952035c695804f1a5a11fc09480bb0abe017c028c463231a00da004c0d71a56013c696847f000602ec05380d101aa034c62b8d231a0e0154028807b1a4a0efc13f81950e9238dc004407b81fa0c94097405181ae34ac0278d2d01a6341c2af80d101763384317874d1caa0cd2027c0030252035c69580bb009e341c0608ee31a4e036c62b818900621c14383870b0e6e1c4c3a7814719e2014401b8e57032632a42ae80d5053a348c28383bf02763494077807a80a33b8c693812901ae013c06d8c5703121c3c3de870b0e9e000c68380c11a5602ec0288ca901aa348c08a829d0aba033c0cb8d31077e049c692411580a232a40278d07028e33c40a78ccd008e000c07b8ee31a4e036c09480d718ae062438287a31a56029428390931a520fcc8e08114828f3b8c693812901ae013c06d8c5703121c143d180031a56029c080814721661102028cee31a4e04a406b804f01b6315c0c487050f46341c0018d2b014e05440288cf11a5204040a385072125036e0278d070006029c0688ca901b605440aa8cf1199a4b54020c0411d95036e7718d2701ae34ac0688ca908c6036c6918003009e341c0608129006e1c4438c87370f7a32fc69881631b8a28fc0938ce11f7e33c20b1c0d71a5603446548ee31a4e00dc38b874f01b6348c001804f1a0e030405d8d25077e0642060c16302c2349403dcdc519c101460aa807a809f07d469380a5015602a47e88d23014e3cf465480d918ae000c33886770252035c6958c43190e1c1472d80c108ae116c69483ed06c233c402887fb02a6333407b804f004e30140dc8d151f523482028c00301520294128825b04aa345469081b300a2454c12740c18252321c38387130056000c3388677017602a40528c431cea0304040825104aa109c68a8d2119e206cc02885c3049e054c8a9840f059e43ac66641f5814a02ac0548fd11a46029c79e8ca901b2315c00186710cee04a406b8d2b0176310c23181f519e23c3473a815304a2096c6668d1501ee013460285c307ce166482241f5814e02a40558f3d1952035c6958463014a3f4469180d918ae109c3fa87110f4615bc14e81f50883141c2204427800619d433886770152310c1288255084d11068498d28884f2f74690433598ae04a4740411d80520472071c0d708ca))) (q (ReplayFast.packedGroup 6 0x140202fcedb0b5d01761ff87c680ab04d41d440518d7e19ac1b6404f833606640ee85f5017101360bb819f250a267a019c6e90cfa0774811869d0065012e0ec82f0807f16240c281d303ca4b0c229802680770eac32e8fc2806f063c80d86ad06fe39fc4074035808e43ca019c2bb24fe3f4c93040318c2e00a44c1861713c60b843e690d8804b1a1c3f385be8033009400c81e6805f178c0dd402d97e200b40178ab10c2e38845f6402d805a2fb40178285156100b65f98133005a2fcc07f8033172e00d45b880370c4600ec5fa863517de1a1c5f88619179a1aa440387cf0f1200bc558890b058e185c5f6803f047607e452d803106b100fe311803b17ea2fc434f802f1562242c9568bed0cfa1624775843d0c322f342e986f3218a296c5f38b6d026a19e425f851080770e0c059403797e600cc5cb803516e200dc5fa802915fe4a7c34f81b71ede10f4913823b0b1219f40178ab1121618f484890c514b62f9c5b681350cf23d2425f8dd6806f03fc01a8b711c8a0e0c22281650166399c40887a107821924483802f090e24240d14035805e2ac407f890b071a091c1f08bf506fe399c05988110c461e84756861107822fb4151861d04e62f3404382f880672fc430b800f17d900c609a8be6805f186c5f8402d80522bfa015c52f0c81000e374909e800300040268d2a8003369469480031a4e0fa40008c57019210c422c90412089000e1f5802f084a125c6968f111a56450c8d0800118ae000c6838da51a52310c019802b018240cc75c806719e2171429285091a5e10d44e2402b892e34b40008c571e2234ac0648d3108f616dc0158ccd005a3694694807119c205bc01a80311a460a0473d403582de000462b80c91a6201546d28d2900e200ac6668d2100f20a1c72a90210e3a47243eb87af0c6618b42a084a1088500c624b8d2d19c205bc0008c57019234c405a80b700aa000c6838da51a5201c40158ccd00621c1472a872b0e6e060411e8d25060a0f4415883b1131e33c2018c00118ae03240158ccd005a0172017c02f07ae0fac01891a1000e1092018cf111a560a3c4e984a113e900be0178f111a5500be697800118ae10d41474001809e000c6838da5005633340008ebd1b3a3ac400a8ca91a9e11cc014803112f6054c0868cf113a205cc7c18fef02e9000e000803b006a32a40178d270006115c79b4003807600d4654800300aa00da001c003007634ac2af80cd1b4a34a4241816500e200fc37d803b1a56012c3238d30807f00bc69391371a620a0401f8d22809700bc89b8d26807f09e401d8035195200bc693804b0002310c14682871a4a3484047826108de0f4c160402f807600d465480031a56157c6d28d29005e00da01dcf111a4e000c0b28da51a5200ac666803b00a200fc654845f20ce078438a85370e5e482c670848b02f63bca01fc03f0075014601d8da51a523c44693802b199a000c2418051195200fe6d28001188600fa028c3e908be419c8c5843e807f36541fa80190046122c7e6846d20ea1af4030403b807636946948f111a4e0fa4001802b199a33c42848c830e7a1ecc204845f07fe32a46078036807700ac6668f111a4e00ec0018da51a5200fc67880eb029e142402f810e807f014401f8ce10ae63694001853521b614742698d94807f01442b98577005633347888d271b4a34a40008c4301d200fc6548d95004600641fa80618b623d6c045405f8e52320a026c04d18ae013e000853f1b2901367888d271b4a01342198d2f091610ac2e48f30809b3c440158ccd0002122c6ca83f5009a4c9401483d8809b12d464784fc807f117c7744003800634b201ac02b199a05540184003800200ac01f8ee3092e10941fa8035264a000a01ac497084a0fd47d28da50a0600d48508041a266154a01ac6bb006900fe24b8ecc806f3ac462b40338056333407380e9008100c669580c300563334019803118ae36946948e7d1f8100c603b8d2b1a4e00dc38887a31b4a324469440038002000c842800307d61574695802b199a315c01680c9084a02d423d803f1a5e10d47618030807f000c1f58da52342109405a8001007e01341a28418807f0fac0259050806323ac00084ad25e6192c69182531a61000e693855d1a5600c42bd800318ae14040b380358d3244fa018cd270aba34ac683803118ae000e0178002806300ac6d2803119c240cc01a40319a4e34ac69484590aba00ac66681611dde00fc654402fa53a3a2c0f1402b806200bc0158d2709da0fac900804d8a5e0eba015c04d000200c478d8c57005e32a401580bd0aba013c69585790ad6341c69681651b4a34a424183e908be017c678807b1da601fc03087b080ff0ef4694843f0a0e027c0be8d25077e4254691407b8e9a018672a8edc80bf05441a8404f80023c6c62b806108fa000a026c003009a34ac128800100623c6c62b802f195200ac2ae847d096e018421a8d271a5e13b402780e0809b094400080311e36315c0178ca90056157462185790ae615ac2bb8d071a5a05943a58f5b02a233c46d28d9501ea0fd42d8402f800200c478d8c57188638bc046804d1a2a00bc02f8d2b0af215ac23490631a0e34b4694826b04ce03140b2848300e2348c690827b1cf5017e0188001011a14bc24e805f09da293202fc031000202342978e2f1e36315c02f8d2700c2) (q (ReplayFast.packedGroup 6 0x213c0dc886d0d1e2e043118320837301b40378f850f1a1d1442b806b1eaa13e441e41b780da01bc7c2878f104a3bfc427885702961bac29381a7114a1a3c30c8b81095e22820cfc78d0e8a215c0cf81b7115a16a449641b790ae01b40358879125a3d5427c8910836706fc6f041a3807a01b403788651f0a219a0c1c857007a231446c88e32152060c44f419f8dd624b20cbc355109d06460c88880832b220431088b68327351c68683bf1a75064630d88c081ab3bb42dc8ef481a301a405c830500da01bc63f8cf51e7a034406a8319062e1fda0c4c9390c3a24020c2c17f11cd0606014889e82ff186446c417d80da01bc728817d11be24a47c288cc82fb39446ea806d00e201bc7b385111eca235a0bdc61d0c2e23ea0bbc9170c2e246209ccce51135046e449861b1265039e0bd887e8183220c30d88d0807b030401e84f9107a048c41380510e86373c3e18079021a42d2028c06d00d63d5403c403d82fe21f406086ef00d601bc1bc85231226046c3c6803d11aa039c123813922ee1a040288c3b115e050c8bc810d187904e647e887d00da01c403589271e7e1f543a38f55115e1dc42c4861d126d00f61bc80c10dde01b4035806f069e42a41ab8359115e0dfc165868111860b4419d8f15007a44a41ee826904be325208dc87d01821bbc036807100d61d143e98f551e7e22bc2e5892681830304423885700da210c42084c70a6e39cc3e887c91bee0612060c0c102fa04e4014882706e21bb488792110a5601e408d88f10c42187444480a11219046e036806b021a3d543a187c309be046c41d41398052060409c8176830b461c42741778c3618644418703118d04e60c0813900f201b403590a90f1a1d147aa81768273060430c8139107614a487a84cd089a0e647b6921d027e11d209cc18111e2185c38181390c36224a0bbc61b0c3205da0c0c069127e24b44688181061e23020c0c06d00de0b2c1c4835b0f1e2094730891882fb21f40be8029115d05f60be817f912e186c49e417d82fe05f4489417f80da01ac7aa873f1ca242a446a831d11fa1874050893682fb24f430c88fd063a17e42088617126d0306036806b00520304457817d11aa42a43c6874510fa3d540ad8913020e3e1c0bf867f0a5236bc44b417f8c3e24dc310841111f905f6374802906e2246c43e88af00da01ac9088ddb1225030601480c102fa21fc38188a10c3222b20bec02902f7186c45640c181821a5c30f9171109505de434870310bd0306060885f0e0621a430c88788183030429490f510550306036806b02ee056c060874282ef0434444870311e2186448840c18f86373c0348ddf05ce198426d88b9018222220bac247203a083470e861082e73d14430414f829e029a0b8c6190c3a2d6a0b5c44f0849058e2bc81a482ab17842f289cc82a71a7c1ba913d074e44ec6f8817f09ca1b720a8c029130d053e6da89a4829700a4053414784463c1a0a2c471135d03e672f89a480ff186403f40eb8c2e2e7a03fc0eb01f2001c03f905b094a0dcc311909a81d7023403f86171421023603f80eb20b501fe046807e81f303e47cf814681f303e47cf81d481f303e48c38144828f05140a38b8f011b12940468372828f461c07c4145828a0e3c47f834f0a76157407c82710a9215841c483830fb62d045ca87750f9e1a84091921b15fa2f5c902859317a105161c7814a81f314ec0a28bb1218203e45da4145829e05141a7853b0d1e1e1425280eb0a9223e450d856107120e0c3ed8b3d17261dd430b869b02462f6c57c8593240a2f3a0a2c14f028e05120a7ca5901d629520a3c53b026a486c36487cf0c4a1f6c7058bb0828b2f4c0758bae8277129430241398b1211742fd8210825f00a41a641298cb6049e07f86a8823b1a2c08b411b87fe040208ac115134e26a430d828512c1045e6e788092222107435441158c2e26a2089c029018d04064e6807f80fe03e44e788390c32186c82d89c112ca03f44d182c712961624080910b1385040614f91ed037e177c86940fd84de084c14140f9a0b6388479540f78712459a077c263078503ae252862681d3001c85f40a19fee0282073c5230ab1038e2cb82d2811f4b3c04740e180421632003c637000d037e3038e8681b7162408940d98cda092206bc10d098604d4286916d0b8d034e16a803f079d017e300913106861a6c33e85891fee38847a68f0700be175c08b820b07da1652067c0ff0d5903360df829e818b03fc73340c386f24a62060c341084502fe15c893b03b248d205ec1351bae3e12053c0a7162102ee1618678814f029c30b8b0f0c320f5457a40a7814e29da05bc6b7238d00ce1a185d6800718d434e80030065029e30d8b10814b112417d40a1807e0bc204fc6b719a9023e29883cc811b188c7b140858a4e3eea040c54b0dce408c04040838bce17ac4e640818a4e1a8a03fc02900f34aa44c18079130e186c1ea895c80ef261c954898300ee01e42088e95069101de03b807980fe25ea03bc97d1316261c4bf868f00f22624954807713061a9c40387c10c3636fc751895c80f3261c7478079130a02044bf8987131626048db8683237502062c4821080ff18644c34079930e01e42c385fb23da13f42fd858b24a21bac15b82f2806b403c2668f87006a487203dc33d026501e630c897a80ef17cc4bc40618d2e) (ReplayFast.packedGroup 6 0x4cc05e80031b0a245a001c05100060dc4014867d05a2431c0ef81d10b0e17f40728069022e14a41b885ad2422479c92286e906d6050c1ca837a822f487c0164083a026213a001c02d02a204cc01480031152261c142861b10fd000e0168151026602f40018d81117d000e0a8802d026602f4041828503221a2c00188d12152045c3c54003817a014401686a90bce000c427415d8c362202041c02d02ba213c5af80830d5105760168def00da01bc49c88d70366431a0a8c02d019e02f602888070f1202f40ae815082b31e243a0806d00d642a40ac4185917e44444544183a15622a207bc7cf0f1201b403880ef030642a407b41838f9e1e2446490a901dd0546016893300f62344854815082bb00a44038775001e05720c0c06d00d6218c7aa88b882bb22b40ae88c082ff3d5443c411da18e213a07bcf3f119903be036807101dd02f6403878900a200b405e8133023a03dc014817f042605de3c4806d00de05dc44d91cb113905fe01488a92152084c46740f7900e047401681330f1203dc45f8939030205fc467415b8d963f540ad418180da01bc7a0417f90ea201c3e787750e8201b4038806b005222a47aa9111121a06fc291864112560c747b3892282b7188c94d884e81ef04744028d8700d200a40ad862302fe226c45880f7113a03f430c88a082ff047440381770eea01a407e82f1007e06fc8a383ce82ef1e24854877511660576066911082b7162408e88070f1205dc403878921521d04036806b0c3205747aa815b020e3d3c0bec8c7011e23220bbc02900da01bc44d88b11d5a3d0444e415d9d5a21920accf5510c9047601681330c36224c440811d053d054e7aa885e823b201c3e7877500da01c40df811d111a3cfc4448619110e054c37486ef11323d9c44841538a623de4888887e823b20146c3811d0c32221a08ec5890cfa00b431e852b02ba188c14d8fc920521ba420a916b113103be4518f3f114d02f60288617100e003c3c48029115242a419e88ce80a3239c07780bd11ce00b408e88051b0e054c474805107c20dfc0598fd5032d014608e88070f1201420a9c11d100e1e2405e8029071a05da08ec02d019e02f60c088e7017a03be30d8884817b0b8445a802d11ce01a403f88e5023a1e2c0bb81c902fd01fe099802c80a300a40bb403d805221fa016c03d005a20aa01ec61b10a500ee3c38e70805b215c038802d007600a4372807f00a200f4437887310c221b46ba87d10faa373c3c790a910ca0dd40a98ec710c644440df8242807b00ec42b805100fe1b94014802d007a02f4077891f11be3d1439f8e51215223341ba8ec711e6186449240ef807a20dc01d807f10ae211c03680711e8a063c39f87451baa1e7c8b9850e817b01b4038806b114e227c05388a5031e131c0ac407f90ae13e4028c06d00e201443a1873f1b9e3754728807f1e7e1444263890280ff215c01d8029005a21bc4538905215204344668ddf06ea22f41a18a5080a300a44138051107900ee42d807f108e215c710802d108600ec03f80ef017a187448b40bd807a06bc0368071098e01bc05e91890d920dfc3118fc3022905de44f90a9118903be42b803d00da01c407788d905160dd40c188dd0f1a1f4c7c440ef80da01bc07787d50f1e3e140bb8375022905de42b828b107503be03680711f1205da042cf3f122100ee03f887301de1f4c042803a81df00b4077886e8077218c03f8873007a219c01688570f1a208c0d190e506ea091c311828b00750216016886f01de1f4c04240ef80da01c47c4886c810b215c375802d10de19ec03680710f1a068c1ba82d51eb60a2c2968869079e21ac26c887480ff209c01e802d00da01c4035807f125223a40c78159098e247203fc02d005201b4038803d010a3d1439f8dd51ece229c3a2879f02fa1d0c6e7818f00fe2414086912701de22f203fc02d00d201fc13789250c2e248a03fc06911e6090c30e81bf1246444406988bc805b01fc01681b9005a215c01e80290102218444f8185014d00b60168857007a01b40358827034e075437281c1118a0dd490888db1eaa043470c41c1904e070442b81d5030b3d140c787470e8a1f8c3cf83c306fe06120e0c1c103ab01fc42d41a7805a01fc0d388d7127e186418e8900834f00b441988570dca19ec1ba8f5b0a56069c45b86191181069e89e85151be100b6413807f10ae069c01681c109f224ba0e0c081108d00b60d3806d00d607040148081014e3d4401641c180fe01b4035891503821e343a28f550371070603f90a90371069e03f808510ae01b40378f450e7e3944854835706fe069a0ddc0291145069e0d381b9805222c20d3cf450e8e1f8c0c2cdeb2171021601e883680ff00f404281a710ce239c0c2831d118a01fc46e4185834e00f40c241af8c3a23920d3c08500da01bc4138f450e7e39447c281a7035e23ec30e88d1014224ca0dbc61d117d06be0d3806d00de02144138f450e7e39447c2831d11a1069e036806f010a209c7a2873f1ca23e146c386c510ae01a430c8617033e0c7418888cf116616240d78312833f231c05088f6810b215c33d803d00da01ac042886711c61bac2938f5b034e231444f90a90f1a1d147aa84f911b5021642b819f06ea0c74050808511ea1874495419f822a01b40378f85033e06dc423806d00de3e143c788251dfe)))) (q (q (ReplayFast.packedGroup 6 0x42a430b88d0804b115c3c490a9005a0b8426b87cf0eea1f94036807105d60b9488881070cbe1984459817d01fe060c2d283fd0bf21444466402180161e2485482e1118e1884441861d050a060a005c03d0f9e1dd403680710122002c0128047037e0bac17281070cc23e1c01086210a2223ca010c06d00e20082023c00b0c8100960058091008e0a7c012861f0c3a221a023c3fd0eea06fc8888047004a0654049802d01fe16ac038806b1b4a32ea023c02d0eea0b9432f91110fca187c2d280ff11010096449862111ed002e048802d05c200f43ba806b00de002c0df9111004a104c20882290462038c60080ff195e088c6554025807a1dd400581bf05d6041c64782e50cc201a4298809109e23e1c26891c50049002e01e853101221dd4005841320aa37cc023844d004b1f3c03680710049011e2988775082637cc3e7806d00e20eec0238f87004b034c30f80218a222232005c03d0122002c225840b066d002e0348775007a00b40a1853101221e2485487cf0fca01b4038806b012a197c33082c5004209346bf800b20ca3ca407183fd01fe05b4012800505c616946528c931126248c30483630c36144c65382ff194500962988069004209347948d7f00da01c407d846b19860b8c676400b80d2050c010824d004e0b14005809900da01c408380f501e60bac0128e3b1e1e022c66f8c4d014633e2045c67f0c160a7c8d780e30d421082012c069049a009c07a8003077a00b4352806d00d6326c64b860b025e2ce42104021858a197c034802501a2022c63f80f5004e0a7c01080e281a301a4036807100de33dc30980f51d6d022e034844708d641540718021004e03d40458e0d06de02a406840e3820a00b2012c2c50cbe14c4016806920ca0094071846b1e520084082c133117d038e038806f1a320b8c667402580d601bc65082e30009008601680ff00d2008416d85970406062c0f4884f0c46009204ac091007a1dd403482e7020e419404a8d7f01c600b4099811a812b00f43ba8003005a0b9c083906500d2050c29880910cfe0ef4352806d00e213c40a8809508d6041407d812f01fe44543018d0281f701a4126802708d60414125867f000600b4038835d203e0d8c07d8ec7210e42240a980ff222a05d43368339042e350c6b083bf1a2505d605586790c1a14143214105800601b40388cfb203e0d8c8448192812b14c43ba82e7020e13c4038806b012a32cc2238f38812b01a412680270eea000c01682e7020e050c33f83bd0d4a05d40828c9b0c160254097417580d209340138775005a050c33f807100d60d8c07d815301fe2f1c33c83390c16085c65d415380060ef4177802c82a300f4298877505ce041c278815100d601c40378cad088e1dd417381070a623ce4278415188d6184c2c78274828719dc16182e7020e323c18d91528123000c01e88110f421dd403482470122174c24a83751d8e14c4001802d048e0ef40df82eb05ca041c1618f711e9606a41bf83c1054609cc7c184f108d618440ba86230da202cc42d40918eea00f401680a506ea20146c3806902a2484432081bf225e0b941618f711e96050c1bf809120e61b3c31189cb031105460a881bf0c8105463ba803d014a1f3c172866102f6034e03680710a22248a052c2f1037e0bac17281070586023c028c0a1079d00f63c4806900a200f405288f102a2232418e80d301fa24320a8d0a90375034e052803d10221e8448281bb0f9e1dd4036807101a606fc87382e4814b20146c38051007a1f3c3a0806d00e201ac79f80a502a202f401480ef1eaa21ba0a8c06d0e8201ac014811d91423d5443440d3805a000c17080f70ea204ca05ec31d0052056495488a8814b01c403687cf1e7e00f43c4802d00d219f42c48029017a431404182f101ee05640528245116102f60148599114223cc854819e8107074c0f280290b1219f403480fd01ee05dc22482fb1e6604dc2a38fad031900f6041803d0c3600a4036874100d605fc45640839112186c488403d807a01b43a0806b02a5014630e8051010601b43a0806b0c4200a40a9887e8107115c32081bf010502ee01481828107115c3ba8741010600a405d9111030102ee3e78789000601a403788a9113603bc6bc803f1139020e22b8083005202163e78789000601a4036806f115203bc33e858903ca074c0698f33113a3e1445883590d3e02ea041c05100da115c3c4874100d642a47aa861910ea01a406988d080a3115c3c4877500d2243414f81bf0c42222401488a3222242a445c80d31191000e02881bf00050146041802d00a202144998133005222b4036806f1bc20cf44684003810600b405e8051010a24cc09980c5127e00a4456869f0dd2000c036833f191a1d6444a8303038a33aa042c083000602f401689250d5a00a4456802d00da01c407f82cd17c623040df81d9112a4444310877311f637542088084810700b405e86ab005a014434586850d0e213c041811700524a1c45841178052226a041c02d0d121a2c45d808300a200b4343884f0d0a0cf494388d6810701b403790a90f1a1f4c0418de1037e045c30b802d0d0a1964001805100da01c449c8923198e14d42894117805a1a1c08e4083a1521e343e9802d0d161964001806d00e2144445e4003805a054400188c10d1602f43554003805a02f4041802d02a2) (q (ReplayFast.packedGroup 6 0x13e31a804f0d3a03ec37486dd072e43fa027c0f30bea1a7407d86e906f218d480a85911dee013c07c83e5041203a432040f9856a0af407c40f382360e5c07d90ff00521ba408b813306f2487c76380f282371a743749018822f0204663839d1b6226b2082c133005203ca07dc2fd065103e62a8926e81e719040df80f281ef04cc079c4ff1bfa03be0b88b3a81cf087c1ed40818d4a020428140e389ce211206bc0f9014d035655c80d5050a302206ac6171819034e0698e5d050a2e62069cb9b0c362a5a068cfb72221031605e8a78818314bc83840bd8c36261a001c0030de902ee0018e24814b000c6f240a3800639ea050c0030991027600190768137000c8104099800638ca04ac0030e49004600180108127000c708409196d62eaa042ca050d2e01fc8b889fc8107186c4b5407f8c2e2802038d10b17d101be560861f183501b68888b2480d7185c60e40698c2e2af202ac2b30dc1011e30d8ac2807f186c541403d8c2e186c55e40358c2e27f2016ce2112d5009630c8bd6804337f40de400b805201e40108115005a06fc0058cef05d21de43e289e91bf227da005c22d12b2008408a92af142a19f400589bd005201e42088531026e280c09a80250ee637547288f49047620a477585231b5e10f45068f6714450096014802d037e01e40108024805b4abc50a905507fa25640148079004204541638589143e18644ee8f751fd227a2010c0210459009672f8114801708b40058a03005201e40108115143e00945118959026a00b471482f70c36185c34f8973142a19f42c48055218a499c04789e8805b256450f8021022a002c501802900f20ef40df802d0282055c70189e9020e00d2016c021022a287c0128a23037e00f417b869f12b2002c501802900f20ef4373802d01ae0df476389e8807b002c5018959026a00a403c85c7020e33bc01ad0651ba100b60108115143e009451186e70016280c4ac802900f2216434f83ad01ae021c25889e9034a10446e840258706002c501802900f2256409a90bd0b8e185c0df810719de419450a4021943e374450f885901fa1d7a005c00b1446020427d8021255e28540148411006900864ee8021022a4abc50a80a110b900869578a15004208b41a784110bf10086014807913d200847f689f6804300a4677400b943e3744362802100160452010c829005201e450f895904ae209477f8a1b01ca3742006cf4b048e0dfc1e286f88017287c42c861b0c3225cc13789dc800700b40058807019e002c403802d1b020034001807f117e012c0ae400d9182002c4038d810059000e006800311a200b400680031166002c403868b0d52177c46b85ed0bce233c42780e521fd000e00588070efe00b400180210d16483c35481e90bbe00940dc8029191622b42f3884e804b01bc0168003004201b46f081bf0016201c34586a90bbe1e64151877f241e07a41de86a50ba100860058807005a1ab4014889b00de01b46f081bf059a038a006c00b100e00b40108e67001a01b40378003005a1a145c0800b0f3639c432688c0801b01b40378003005a1a145c0800b100e1dfc006809d0136483c3cc80d51ccd00860058807005a000c4598e67103a43943cd91990c9a2342005c0290122002c016802500420e3406281270d122472010c021037e0244012864100060ef40b481ac804b1e24001806d004a00f409c889c807b00940058789005a42a46c088b2804b002c3c4802d024e1a2445290a911950086005802d007a008401280910eea011c01f8069113622dc05281b680d31dd40128047007e0084048800b005a1a2c88886a90bbe04cc45485890142479c22a403f9146444445c4021807e011c048877500060ef4016806903920082023c09100161dd4016838d018a049c6bd88b0807f002c016803d807a1e243ba800300da011a012c09109ae024c01f8083004900fe035807100da1f3c79f84d701221dd407b80ef071a444445e4025807e021401f800b0eea00b4012803d807a049a01fc06b012602443ba8069071a00fc012406b812602443a0806900da01ac04a8099014600fc05d861d11523d5443a40bb80da01ac08e40a3812602643c480a30306187445090a9118d028e04981d9012102162cc809309ae02440ac808502ed026626b80910107020c05e409580e201b43e78f3f09ae002c3ba802d01de24a488880c51179024e038806d0f9e3cfc26b80910016000c1de802d0126190405e809501ee24a406281ac812b024c26b809102d202f407b4093801600b416686ac812300a4049800b005a024404a8895112617b435486891115025630d88ad038a24ca048c0930122186c30f89328127002c3ba802d053e06fc01480910c3635f4456409180161dd4016887f22220b940948880808f011c67290a9022d011e44e9111116500f63c4877500da01bc32d835905ca2272012c02d004304cc0c2400b8052008400580e680430084005803d100a361c3a08003005200940b980a6804b0dd41238003005a3e4c452898711621a240ad837f070e0f8444d402180520084005803d0cfe1e24001806900da01bc44e8f8519ca0d64458889b05861a7c01280bb0b120a7c861867903a635fa012c00b25510086005802901cd002e3c490a900160304010800b05c200f43c48025037e011c0c1808b88224152023c00b0f12) (ReplayFast.packedGroup 6 0x159c3ed87750dca27f43008f1305da01b2018cc1d16fe186c561861917ae0254252818f1b6a1d4c3bc401d831e186c00e8031006a2dfa018c619058e0e0c3ad8fa10eee06fc01882cd1c4e2b0c04a8bd6806300940148c1d019e03bc733401d8c36063c00e82c7070602e43bb81bf13fa49444ff401d951e38845be400d93f600c400680291616009457489c500fe1294583804b003a29d2006c031001a00dc012807f1366063c01e8775222206fc3ae89fc807b1e6c3ed83c306fe0e1c50289c5140242e42528ffe801b00345a98085009600fa01bc031001a28040128029006e2ba45d18b31005e2a940404037938a00dc5a78b55031e12f201bc9c5004a00f401b802f00d500f60148b0d014e1a2c2f986a9031e129483e4037938a00dc0258046806f17cc0404031801a00945208a67006229a4017804b00a100c6533807f14ca3884028400d806e0034028887105aa00c430b8a64806f003401282d50c3600dc4708a99006203aa01bc00d006e0c1c006861b006e2aec49082d5006100de01b803d001a186c50282d500d2026c0c78ac3111e01bc1bf8e3900662afa037c5990d360b5403883430d7a0da4199406980d24adc9648375031e281416a802507c23dc4123837f07460e947808e391b06185c00a8023222a3062006c00d158200945d08c1514ce063c01b8c21007a28141208c030d1e158c7ce87dd0c3e0dfc3e48c1b0b1244b41a18120801b00dc61082d50686003419190db1ee1003601e8a05183e1a340128ba1182a299c16a8241001900f65008037007a305c372807f1e26304a01ec037007a0e9c037818f01820f8402340c1938a12941d386e500fe42e429a85650fc61e84836838d00e33c4c55e406f94d21b9403f8f1314c9014630d8a28807b00945d186e500fe3c4c5cf4037807a0e3401e89c50d3e30d4067880f0fbe009407f805117423054533806f031e46742b18567006e2f5429a849d0d7a43846e58609227501464e280cf101e1f7c012861b15322aec8788a28807b014401e92b7004a1a9406786f100a238f440882d500523d6c0608297130e14c403840c1804a185c5cf90dd1825014616a805101374b240184051940a014455d8ac1071e2ada028ca05004a014430d8a6680a30144067880f0fbe186c5d0818f1efe300a028c61b1829012695b898c806b0e3c5bc402580e600d4028804900d601440248035008e00d4024805107aa009204ac107021a023c5f5404980920a1404a4049812a014408085f30092020401f4095826627f2028c03500a230840998c1a80a300d4610805116a6020492482cc80a300a458540359402014401a40858c2e2d42028c0510c322754060808280a327b404289fb0a7604048c389ff02762802017c305005e04cc4db402f80a200bc61a85310b6e081a017c641037e00a4028802f1c9a13fa017c1bf0b6e1a940174051812a0c14099809b06ce094406283050266025404d8051220a23ac014817901bd03161828133012a173404dc05105fa4412028c095060a04cc34586a9100e1e240288e4d20b206fc320809b14d630b418a8b8502d20c0204dc2fd060a39340df864120b21a2c09986a9100e1e2404a8a6f062a2e240d6836680a30c1404a802902662c6451a8b1301360144053409b829a031204ac68b070e03e404d86a9076a20647ac88051022121c0b2877d0f420f0432482810196025204dc09b23323d5c3ce409b81f20e1c6c08d891c0e43bc402864d0502059424380cb0efa025631687970fae025404d8059061103e61c390df060a03a2079c0cb02ca024a077c6850bce194c322903913962bac59a8b69103a0b143c485d50fe60d4a06fca8b163230c45d48b5d1712179c329879907821fcc3ce878122c900be6fe802e81b310cc08040cd863e1924398409d89e6027205cceff04ae2092040c0cd1c99018635085a080ab39340774051831e406c37f8e68809f00a49544021837e00a40108416807b00f4037404980521b8a008c5850b06072c008403181fa014200ec2ab078d003e00e8285003a003c00e8ff7009200c433e80810dd2013c1b883970eb20e4c8a68ec70dba037c6dc82dd1b460f8a027c01d053e00740e88049064e00747fb804f179630d2027c01d009200c433e8589005219e416f91af1f0230d2024c031003a19f404086e900520a7c02480730b1204441fc83fb036a0fc458d4049803a0a7c02480310dd20e5c36e914d0eb224c433e8371010200a406f8db91b760b7480b8533248a051a024c0310dd20e5c027914d126200741b880810aa231e405c819b065900c600e92230052018402a801d00920a7c04080d916360074024829f01021ba47e481b124660e7c01840d98dd20dc41cb915a80ab488c00e802900aa018614c81ab00c1015600e92230332066c37480d91f260f2c2b7805481b30074024829f03be0744911869f033204b433680810052106c08c85ad01b2088c10f875481b320b40a491ef004d012600e92230cda036407985b30092058a073c61b12bd03663749223003a2684965866d01b203e42d685b30446039a07cc01d01e7104403040d98a5e1ba41cf83a10dae3d1a027c6df09361b72018c0d90dc10076014865701f21ba41bc8ec701e64274099804f0d4a00740188a6d130e10b45fb40f981e6427408240f3809e3f3a074c1331425))) (q (q (ReplayFast.packedGroup 6 0x2fc1ed8065221e16b42788dc70bb2005c0e740bf800e4044337834b1b8613e415f80bf1dfa3c6c18d802500ea12cc0f880db1aad02fe00390110cde0d2c6e184f9017e00948418075096602ce0f880b2817f001c05f83c91d0902fe00380bd009a4044336866f230e0d2c8218123043613c42d680170bb20a4205ec007230e3b42026c007230e0d2c82184f90dda0ae47cb804d126902ce06d80e0810702cc05f808301c6036405e8c4e81c735a42848cfe810701cc0348082817f02fc039806918d502fe63880d91ad902ce0598d0100f602fa070cd6d1ae6036463840dfa34249c46a2807b1a91036e06d89f9141d036e2a0853913dd033e6d2809a80772d8c01d85350a8204c404240c580ea355a04dc05b0135011621e850b0089030633a86710932177205fcd051ae614246b840bd98da142463840bb81ea4972007c00f000d005600a8400813f02ec66b400f89f2461c1a58029001e046405d8cd71fb2334c05e9271013d02f603d8167188d02ee05d91a119a502ee034927119a9003e014808b1d76156c014808b001e02fc95540b398e60d1c628403f8b1e00fa057c953009e381204dc027011d025633991928127469432e84ba811713e400340898a021bac043c50107be1ae2040c439020101fe21b810080f710c40804073886a0402034c42f020101862528100809f17bc080400d8a420032022c44d001900f626a800c804f14a400640218a62477a001c057000500562cc81da80173c6c27884fc800f001c005400f99de001e61a8029001e008406788070eea001c013841122ba00f40df81df002a041c17580bc807b30d4013808b001d009e0228007a446001c057800f186a14b45538206801f195c003c007007a003a003c007001f30d400780cf100e1dd4013864103b200a402784fe800f30d400782d5000e0dfc7a54007986a009c32081d9001e488c2968375019e20146c381d7000e272c70086230a6a091c9168f4f01b6441c8924027986a14c41038c35001e00a477b802700c20b5c5b64061986a14c404483ae804f30d400785311dee009c209808908ee11e42448060804f30d4007802905ae01a40e6802680d330d4007802905ae13440344007800e285a02dc4cd001900ae06582810055014e243828102de0072027c6411d42001c5b7403d986a0e3400740078c3a185c00340259f0e0032003c00713b5005629891f71e51001e003879303ae04cc0e6810101fe033c403804f037e411c20183fd209a041c3ba8e5f002a185c5b988d307350056080813301fe033c403804f000e06fc823840307fa413408388110f421e4c128837505aa0e3403d831d048e3dc41f0800d03520dfc6c1908301a64a941e183c10c2e02cc22285450196243c03f4007826603fc3c98073002a4b241c683e1004a1f641bf800705461a4c37e8e62802b025400a883f001a016c08a4015822a1a942cc804f05c2025416b813300a6005426880690c060b643c981cd0a62140c02d800d089a114479d80e1012600f479690a7015207f430a8af10671016e09980cf100e1dd40278e5f100a185c2ce808113e9014e02782e1012a0b5c0998793039a0404067880d0f56201c3ba80ff004e02242098087093a045472f8db5020e014c02d85a30875025602782e10c624a9c86c804e812719b434f8210810f14c489a403d802a1134799803d024a021c13e407380e604ca047c51d0019021684b800c81031a24247407f8a860a04049403b8076374a00cc095011e3b841fb80850b5a0204047809b01763e942a78ee100521bac6d2801900fe35aa05dc08f1f4a02146e1820f1915026e0428dc3011e3e9410a8c8a812b3b8c047c6970dd64a0c08f40858bfe45a2041cc4b0a1231a2040c6eb22d217d4818807080ff1a5c8b48071008e17fc29e835f046636346ec40718d2e00a48b4853d00d501be27c863a80c34adc030406da56e1e92035d2b703e5019e95b806680d34adc88a405da56e0e1202ad2b71ff1014695b832a808f4adc2d0403fa56e19e2010cc35001f00fc00781d9008e008401f404b891605aa023c029001e0b5c2988411154e47ca01fc29f001d00be295800c801f04cc00789968057121c05d400f805e195c091800f0c8206fc07b400f801e04cc015803f0246040450b8a070096011c006404b9c8e03a2023c6850096133402380e88097003c09987cd152a37bc40387750f8217dc6fc910b14c1011e4bb878480574adc3778379007e04cc00781010a461b0c168852f005600340df804700961a140288a5d1c12295a028d2b70dde0de4361802b037e148c01f81330f7e2fda025ca6f17f201745f04047a56e17cc37783790d8600ac0df81330a5e015201fc12300f100f62a6813f01c500de2f48100806b0b141c38776805b096493a400d801a002c03f89fd005a186c500403188060402006cc3500fe00a403c800d0aba0abc4fe8031006a4b3c208808f17c6041c72480fd022900d64ea8619140100c60418a00804b1f641ba8169048e06b488090a6803b032c049400d9402003401289b2801b27ec014801d1466063c0068ae1006228144e284bd094a2c3403f86e5160e00d41c08f1315b100d60148a33031e37a2018c01d005228cc0068ae113f6185c583818f070638e458480e50dc5007600689fb129e063c30b801d140a271425284bd0062) (ReplayFast.packedGroup 6 0x1fb4380830b005b0dfc0628fc30121005e30f80038006189407440038006005c01682c50ee6373c3be804f1b8100b6176911080070e1c02182c50c5218ac346802d069e01342dd81eb006a2e340278dcf0fd244446ef81c300a240ec1e0879b0e8213cc0b780f10142473404c80030e761cb426284cb027a1c9c08782c900fa3d0a028c043009a013c6e79138809f1a343158629008616ec01a8b8d070e0b143ce881f07860f0485781650552097417280510ee500d61c38034809b0e1c1628dc1006b1dfc3c087750f3a4472016c043058a18940168dc1009a2e1a016c6290c561a342dd802d0f161e040278b8c805b1a343158629008616ec01a8625005a2e1a01ac2c505ca00d470b91830e621dcc0b282a900a31bdc07884f30131013e1c382c50f161e3c3c48dcf0fd220943cd8ddf01da42bc1e1809d078101363bf87810eea1e243ce80d0803b0f0c00e83c0808718940214049a4da007481d404394260a144b8401d82c2007201ec7010f0220943ce86cd078603cc1e040378b020b141c3868d06161e0c3f585c0800308e40004033842a0002018c0fd000100be113800080570884000402181c2000200fc0b90001006e00d801f00d201ec633401f98c603646b2401b9aba31840398d5e802b029c08e8e291349004e31f84970211003e05e8000800f00d48c18e17063e1cc40b28057005500060c3800f000e04040008029022e031a008c00709f9003e00780ff00020444008852f040d00460078001011603fc08b8015001e000407f81170116106401481190c76334a007c013001e0004100840525a608d41498011065e0c8c88c82d91d56030408580f51f96041477c80ad07e61dba008c001001e080400d8011003e163c0284011800200a40568010803f000407d832f0206015200dc0670001004e007800100523e2c008c033018d003e0078599000203ec014823f018e004c00d801f2059003e00784fd0002005c07d805f1e9a3c1c16a8294801f21340898000801b020c0064001800204ac0968023016a1092004cd6700e63192000c0090cca0002002c02f007a023a000c0010012003c0ec801705ea10ac04482368003000427e800f0012010c75880dd00420012007c009002e431c89885b5211e0a4410280a9210900260078009000200a403c8031002203540718a09177e2552008c031009a004450989f1011a281a008c019006e282c0088950806f42dc5df83b912ad00c64cd8993132e26641dc8994803303dc07180e907720392007d2b3016e00260008005006e03e420280cf0d76041c000802900c2027c0048065009200c40078f6b160a298c8cb8b4c801f29c40618b2109ee3042004c001080a03e406786bb013e0024083800f020e00a400c811b009e1f3204fc0090052012a030c061017e0454688807318a63ac41d7406581d629b45ad8c0b177e30c2027c04f1a9900de0009288803300a405f811919ae00646624005896607c40044001806e000400381670856047c06f8c58800300a40458119000e046c04f8cbd0002019462340019d620014112822b0432332c668876d0001046e83f8945070e046c03c4037811600da057c0b524b9024e29b85410161003e00780928033003c05740078032001a038c071000d0246007809080bf017c00340338066001a08fc00f0cb9047600781f68237003c4a441179e26001a08ac00f1c09044629e8006812f003c04b410b801e470a084d113000d041e6e18006820b003c78541018dca001a07fc6eb000d03f6358800681f71a6c00340f98d32001a07bc00f1361034e00780d281eb003c1db40ef801e0eca075c00f174d03a600789ba81cb003c4da40e3801e26e2070c6b7000d033e35c8006818b003c54e40c3801e2eaa05cc6b5000d022600781fe8093012452f408780922532037c00f000e186c71089628013003c05c8009034206742158037800e17fc0444009800e030c37580b9001233540148ebb00de356404380370a3101be003860100dd030e68780c3001e001c01480790012335405c8145021a25244178dc31ab2256c75d80af006e146492880e5006606fc4a0840d1289030e0048cd50172001c00780290c023e8c75d40b9819e001c27c80c5080a370c06180b8818b001c27c8009004a4284061c0db0189002600380c31b86356400484f909da36946a880d918ba3ac478d91031a9e45d44ef89d713a614ec6ab40cf800e369427c8fa522d207ec6ab40c3800e00a435786b30bfe3e942108d570856126436d811909f207ea05fc00f034102e677180ce8163003c5d2800f249a02c45108a0f143a01842b387e30f4241b44ba80e5106102c62db8da508562f1405880ab016a308a05bd169000d012627e8049017e001a008c38720be189430d908b103a207c18f80590eea1f846ef81090b7a042c2c08010809300a403c80070186279c375899101c201244f286990d7202e430f80b713c502e64b480e51d21012600780070dd6034c23380b9055604544b4861900922742070ce93000d030e4f3800709fa19a474840bf803227aa05ec343000d01968d0927119a601ec66a40178c02001a007c017001e13f200bc0070696005c8d09007000d01360268a1302aa2862026c04f0be1005e00380170c02001c1bb80c30cad005e003812320860d2c8c390111b8619bc336804d017a)) (q (ReplayFast.packedGroup 5 0xc510800b001200a403c899b070e3d340df91830a6a0fbc78383fd07c60e44022800480270024001801180220a145db4011801600240148079001a003c07382ed0199003614280088017002403780e88013000c0148079001238c4086800b144203a44288a130c3e0a843bf879b103a003c4cd838721a22e3487290af00a60f02005c0291c62003c0048079021a185c4cb8fe713e10026000808680070044000c00d1b4a202c000800b001202d479c90830042022c25c8025000601d4059400380c60006004800d001600047d884f080030034001802b1d62000427490cf0cad000e0068da51e62008400184e91b4a009c04591430932008c83d925d0105000e004800d01f2022c014800b000612cc29882d706363f8c8a9803e8013002401482991b4a1094770809b016a02ea004c02909d605ac276801300060dd4275808b01563c6c717851f0011004e00f84eb03d90026006802900420a64276808b1b4a004c7708083001100360b3802100060034018805d24e236948d084291f9e3e940418365159100367d284210135002e27080290096005402d80210cde022c005807509c2134427186771b4a011c057800c802b008433784e1005200cc04a815e801719bc33b80b70026011a001c00b0006007c0098070801702dc001400980b6009c6d280090135000e00780028013125c6d28040800700540188003005201b477040038062008407780030ce619dc27184cf012e006c019914500b9000e01080ef000614c42748097003600bc758802b04ee16d44e340038062008401480030aba03bc6d2809b00d602ac04b800b210a002406d8d628013157406d800880170084005801a8007000c045811c8007022c00189ee802b00a4018848b00d5000e045814b0116005c8d589a501621a3c072803b00061a3c26380931fc21b3427a881e800702c417089a5010a04c400a8e35242e1e2c3c78781104a1b2c366848700060594052920f1329005e07289a5235614d417084d701621a3c01d86cd103a20943ba87a104ae035c0a783c30072032c70d8ce91329000e001800f0c4a266a001c00300521b1403b4003803a005c31286c50c4600b400e82c50d1a00643bf881d061a03dc00184f30d99000e00e80030032207434682c501ee1604951877305ca168c730866301a6022c07240198006007434682c50b021ff42db8019006a034a00cc08b003100d626080f6803b00d42dc8059002e000c31486250c561a341c3803d171a012400e816f0f361e743ba87a92222071c2d1807f01020324051403580060b1401a8dc10b3e00da01ac00302aa005c2c082c50c4a1a3436286230b82) (ReplayFast.packedGroup 1 0x42000c00480110002279c00289f5000628842ae802900f2002c004800f13363f9c08682ed000d00160078001001a004c505885513ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24771 : (runProg 6 (evenMask 217) (s24771,get4 s24771 0) p24771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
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
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h78 h84 h99 h100 h107 h108 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s24771 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3840,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1724,(R Z5791 u107 107),Z1724,Z1724⟩,(R u84 Z2707 84)⟩,⟨⟨Z269,Z4195,Z269,Z269⟩,⟨(R u7 Z1139 7),Z5211,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z6890,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z430 65),Z4551,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,Z5376,Z1339,Z1339⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z7375,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,Z3339⟩,⟨⟨(R u71 Z748 71),(R (R Z4791 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1554,Z5565,Z1554,Z1554⟩,(R u57 Z2509 57),Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R (R (R Z4902 u12 12) u76 76) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1764 u100 100),(R Z5835 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u7 Z316 7),Z4271,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z5246,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2042,Z6947,Z2042,Z2042⟩,(R u121 Z3059 121)⟩,⟨⟨Z493,Z4624,Z493,Z493⟩,⟨Z1377,(R Z5416 u120 120),Z1377,Z1377⟩,⟨(R Z2345 u125 125),(R Z7568 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3386⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4813 u12 12) u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1589,(R Z5629 u120 120),Z1589,Z1589⟩,Z2576,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4015 u12 12) u76 76) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u53 53),(R Z4958 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1894 u53 53),Z6162,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2869⟩,⟨⟨(R u7 Z337 7),(R Z4359 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),(R Z5289 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2086 57),Z7059,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3209 126)⟩,⟨⟨Z641,(R (R (R Z4734 u12 12) u76 76) u78 78),Z641,Z641⟩,⟨Z1427,Z5462,Z1427,Z1427⟩,⟨Z2413,Z7703,Z2413,Z2413⟩,Z3452⟩,⟨⟨Z873,(R (R (R Z4838 u12 12) u76 76) u100 100),Z873,Z873⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5695 u100 100) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2637 u35 35),Z3708⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4059 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1105,(R (R Z5023 u78 78) u107 107),Z1105,Z1105⟩,⟨(R u54 Z1936 54),Z6848,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z369 71),Z4440,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,Z5332,Z1288,Z1288⟩,⟨(R u108 Z2163 108),(R Z7217 u28 28),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z710 7),(R (R Z4770 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1485,(R Z5507 u120 120),Z1485,Z1485⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7785,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3517⟩,⟨⟨Z907,(R (R Z4861 u12 12) u76 76),Z907,Z907⟩,⟨Z1656,Z5742,Z1656,Z1656⟩,Z2667,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z998 84),(R (R Z4884 u12 12) u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1735,(R Z5802 u107 107),Z1735,Z1735⟩,(R u117 Z2761 117)⟩,⟨⟨Z292,Z4215,Z292,Z292⟩,⟨(R u7 Z1146 7),Z5220,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z6895,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z446,Z4563,Z446,Z446⟩,⟨(R Z1362 u28 28),Z5392,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2310,Z7418,Z2310,Z2310⟩,Z3353⟩,⟨⟨Z758,(R (R Z4797 u12 12) u76 76),Z758,Z758⟩,⟨Z1566,Z5576,Z1566,Z1566⟩,(R u121 (R u117 Z2538 117) 121),Z3591⟩⟩,⟨⟨⟨Z35,(R (R (R Z3976 u12 12) u76 76) u78 78),Z35,Z35⟩,⟨(R u84 Z1014 84),(R Z4929 u78 78),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R Z5854 u120 120),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107)⟩,Z2842⟩,⟨⟨(R u71 Z321 71),Z4291,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,Z5262,Z1196,Z1196⟩,⟨Z2053,(R Z6961 u28 28),Z2053,Z2053⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4647,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1385,Z5425,Z1385,Z1385⟩,⟨(R u126 Z2380 126),(R Z7591 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3415⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,Z5642,Z1594,Z1594⟩,Z2596,Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4024 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1062 117),(R (R Z4976 u78 78) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1902,Z6767,Z1902,Z1902⟩,(R u54 Z2882 54)⟩,⟨⟨(R u7 Z341 7),Z4383,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),Z5301,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2097 57),Z7084,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4738 u12 12) u76 76) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u84 Z1435 84),Z5472,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2429,(R Z7736 u28 28),Z2429,Z2429⟩,Z3469⟩,⟨⟨(R Z885 u20 20),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1634,(R (R Z5705 u100 100) u120 120),Z1634,Z1634⟩,(R u99 Z2645 99),Z3719⟩⟩,⟨⟨⟨Z194,(R Z4079 u78 78),Z194,Z194⟩,⟨Z1114,(R Z5034 u78 78),Z1114,Z1114⟩,⟨Z1954,Z6857,Z1954,Z1954⟩,(R u121 Z2952 121)⟩,⟨⟨(R u1 Z389 1),Z4467,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5344,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2173 108),Z7298,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z719 7),(R (R Z4774 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1496 u125 125),Z5515,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2481 108),Z7803,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3545⟩,⟨⟨Z917,(R (R Z4866 u12 12) u76 76),Z917,Z917⟩,⟨(R u1 Z1666 1),(R Z5765 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2672,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R (R Z4889 u12 12) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1755,(R (R Z5815 u107 107) u120 120),Z1755,Z1755⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R Z297 u78 78),Z4227,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1161 71),Z5229,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6900,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u57 Z3031 57)⟩,⟨⟨Z476,(R Z4579 u120 120),Z476,Z476⟩,⟨(R Z1366 u28 28),(R Z5400 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7451 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3372⟩,⟨⟨(R Z779 u12 12),(R (R Z4803 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1580,Z5602,Z1580,Z1580⟩,(R u121 Z2547 121),Z3609⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3992 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1018 84),(R Z4939 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1831,(R Z5861 u120 120),Z1831,Z1831⟩,Z2850⟩,⟨⟨(R u71 Z326 71),Z4311,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),Z5270,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2071,(R Z6993 u28 28),Z2071,Z2071⟩,(R u108 Z3107 108)⟩,⟨⟨Z599,Z4676,Z599,Z599⟩,⟨Z1389,Z5435,Z1389,Z1389⟩,⟨(R u126 Z2391 126),(R Z7596 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1600,(R Z5658 u100 100),Z1600,Z1600⟩,Z2610,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4037 u12 12) u76 76) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z4988 u78 78) u120 120),Z1076,Z1076⟩,⟨(R u117 Z1911 117),Z6777,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u54 Z2890 54)⟩,⟨⟨(R u71 Z361 71),(R Z4411 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R Z5310 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),(R Z7118 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3246⟩,⟨⟨Z654,(R (R (R Z4744 u12 12) u76 76) u78 78),Z654,Z654⟩,⟨Z1461,Z5482,Z1461,Z1461⟩,⟨Z2437,(R Z7743 u28 28),Z2437,Z2437⟩,Z3491⟩,⟨⟨(R u84 Z894 84),(R (R Z4849 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1640,Z5715,Z1640,Z1640⟩,Z2652,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4092 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5055 u78 78) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1971 u118 118),Z6875,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z402 1),Z4515,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1320,(R Z5358 u100 100),Z1320,Z1320⟩,⟨Z2187,(R Z7322 u28 28),Z2187,Z2187⟩,(R Z3315 u120 120)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1530 126),Z5544,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2489,Z7835,Z2489,Z2489⟩,Z3550⟩,⟨⟨(R Z940 u20 20),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5771 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2680,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1759 u100 100),Z5823,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u7 Z308 7),Z4251,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),Z5239,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6923,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z4611 u107 107) u120 120),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1373,Z5407,Z1373,Z1373⟩,⟨Z2334,Z7506,Z2334,Z2334⟩,Z3380⟩,⟨⟨Z794,(R (R Z4808 u12 12) u76 76),Z794,Z794⟩,⟨Z1584,Z5611,Z1584,Z1584⟩,Z2560,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1022 84),(R (R Z4949 u78 78) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1842 u35 35) u44 44),Z6030,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4331,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u84 Z1219 84),(R Z5280 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2080 u120 120),Z7007,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3119⟩,⟨⟨Z620,Z4691,Z620,Z620⟩,⟨Z1393,Z5441,Z1393,Z1393⟩,⟨Z2404,(R Z7650 u28 28),Z2404,Z2404⟩,Z3443⟩,⟨⟨(R u65 Z854 65),(R (R Z4833 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1604,(R (R Z5674 u100 100) u107 107),Z1604,Z1604⟩,Z2620,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4044 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u54 Z1083 54),(R Z5007 u78 78),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1925,(R Z6839 u28 28),Z1925,Z1925⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z365 71),Z4427,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z5319,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7143,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3257⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4749 u12 12) u76 76) u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5493,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2452 u107 107),(R Z7761 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3501⟩,⟨⟨(R u84 Z903 84),(R (R Z4853 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1652,Z5736,Z1652,Z1652⟩,(R u99 Z2658 99),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4111 u78 78) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨(R Z1976 u118 118),Z6886,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z422 65),Z4536,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,Z5368,Z1331,Z1331⟩,⟨(R u108 Z2280 108),Z7347,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3326⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1541 126),(R Z5551 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u108 Z2498 108),Z3569⟩,⟨⟨(R u84 Z945 84),(R (R (R Z4875 u12 12) u76 76) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1703 65),Z5778,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2691 u20 20),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R (R Z4881 u12 12) u76 76),Z958,Z958⟩,⟨Z1726,(R (R Z5793 u107 107) u120 120),Z1726,Z1726⟩,(R (R Z2713 u100 100) u120 120)⟩,⟨⟨Z270,Z4199,Z270,Z270⟩,⟨(R u7 Z1141 7),Z5214,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R Z6891 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018⟩,⟨⟨(R u65 Z431 65),(R Z4555 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,(R Z5379 u120 120),Z1340,Z1340⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z7386,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,Z3341⟩,⟨⟨(R u71 Z749 71),(R (R Z4793 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1557,Z5571,Z1557,Z1557⟩,(R u57 Z2521 57),Z3577⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1011 84),(R (R Z4903 u12 12) u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 Z1803 99),(R Z5836 u120 120),(R u99 Z1803 99),(R u99 Z1803 99)⟩,Z2825⟩,⟨⟨(R u7 Z317 7),Z4275,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R (R Z5249 u100 100) u107 107),Z1182,Z1182⟩,⟨Z2044,Z6950,Z2044,Z2044⟩,(R Z3069 u107 107)⟩,⟨⟨(R Z514 u12 12),Z4627,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1378,Z5421,Z1378,Z1378⟩,⟨(R Z2346 u125 125),(R Z7578 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3388⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4814 u12 12) u76 76) u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1590,Z5630,Z1590,Z1590⟩,(R u54 Z2579 54),Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4019 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1053 117),(R (R Z4963 u78 78) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1895 u53 53),(R Z6410 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R Z2876 u120 120)⟩,⟨⟨(R u7 Z338 7),Z4363,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z5290,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z7062,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z644,(R (R (R Z4735 u12 12) u76 76) u78 78),Z644,Z644⟩,⟨(R u84 Z1429 84),Z5467,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2415,Z7721,Z2415,Z2415⟩,Z3454⟩,⟨⟨Z881,(R (R (R Z4839 u12 12) u76 76) u100 100),Z881,Z881⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5696 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2640,Z3710⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4063 u78 78),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1107,(R (R (R Z5026 u78 78) u107 107) u120 120),Z1107,Z1107⟩,⟨Z1937,Z6851,Z1937,Z1937⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z370 71),Z4443,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1296,Z5335,Z1296,Z1296⟩,⟨(R u108 Z2164 108),(R Z7255 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z713 7),(R (R Z4771 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1487,Z5508,Z1487,Z1487⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7788,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3519⟩,⟨⟨Z908,(R (R Z4862 u12 12) u76 76),Z908,Z908⟩,⟨Z1657,(R Z5744 u120 120),Z1657,Z1657⟩,Z2668,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z999 84),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1743,(R (R Z5804 u107 107) u120 120),Z1743,Z1743⟩,(R u117 Z2764 117)⟩,⟨⟨(R Z294 u78 78),(R Z4219 u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1148 7),Z5221,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6896,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u57 Z3022 57)⟩,⟨⟨Z457,Z4564,Z457,Z457⟩,⟨(R Z1363 u28 28),(R Z5394 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7434 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3355⟩,⟨⟨Z761,(R (R Z4798 u12 12) u76 76),Z761,Z761⟩,⟨Z1574,(R Z5585 u120 120),Z1574,Z1574⟩,(R u121 Z2541 121),Z3593⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3983 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1015 84),(R Z4931 u78 78),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),Z5855,(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107)⟩,Z2843⟩,⟨⟨(R u71 Z322 71),(R Z4301 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,(R Z5265 u120 120),Z1197,Z1197⟩,⟨Z2054,(R Z6972 u28 28),Z2054,Z2054⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4651,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1386,(R Z5428 u120 120),Z1386,Z1386⟩,⟨(R u126 Z2382 126),(R Z7592 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3422⟩,⟨⟨(R u1 Z817 1),(R (R Z4824 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1595,(R Z5651 u120 120),Z1595,Z1595⟩,Z2602,Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4027 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1064 117),(R Z4978 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z6771,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2884⟩,⟨⟨(R u7 Z342 7),(R Z4387 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),Z5302,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),(R Z7085 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z650 u78 78),(R (R (R (R Z4739 u12 12) u76 76) u78 78) u100 100),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u84 Z1438 84),(R Z5473 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2430,(R Z7738 u28 28),Z2430,Z2430⟩,Z3470⟩,⟨⟨(R Z887 u20 20),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1635,(R (R Z5706 u100 100) u120 120),Z1635,Z1635⟩,(R u99 Z2647 99),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4083 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R Z5042 u78 78),Z1116,Z1116⟩,⟨Z1957,Z6860,Z1957,Z1957⟩,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z392 1),(R Z4492 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5346,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2175 108),(R Z7310 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z720 7),(R (R Z4776 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1497 u125 125),(R Z5518 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2485 108),Z7806,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3546⟩,⟨⟨Z932,(R (R Z4867 u12 12) u76 76),Z932,Z932⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5766,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2674,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1003 84),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1756,Z5817,Z1756,Z1756⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R Z298 u78 78),Z4231,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1163 71),(R Z5232 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z6918,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z486,Z4583,Z486,Z486⟩,⟨Z1368,Z5403,Z1368,Z1368⟩,⟨(R Z2321 u61 61),Z7477,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3373⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1581,Z5603,Z1581,Z1581⟩,(R u121 Z2548 121),Z3611⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3995 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1019 84),(R Z4944 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,(R Z5866 u120 120),Z1834,Z1834⟩,(R Z2851 u53 53)⟩,⟨⟨(R u71 Z330 71),Z4315,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),(R Z5274 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6995 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R u108 Z3114 108)⟩,⟨⟨Z602,(R Z4683 u120 120),Z602,Z602⟩,⟨Z1390,Z5436,Z1390,Z1390⟩,⟨(R Z2396 u78 78),Z7603,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3428⟩,⟨⟨(R u65 Z845 65),(R (R Z4830 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1601,(R (R Z5660 u100 100) u120 120),Z1601,Z1601⟩,(R Z2611 u118 118),Z3670⟩⟩,⟨⟨⟨Z87,(R (R (R Z4039 u12 12) u76 76) u120 120),Z87,Z87⟩,⟨Z1077,(R Z4990 u78 78),Z1077,Z1077⟩,⟨(R u117 Z1914 117),(R Z6783 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u54 Z2891 54)⟩,⟨⟨(R u71 Z362 71),(R Z4412 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R Z5311 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z7129 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3254⟩,⟨⟨Z657,(R (R (R Z4745 u12 12) u76 76) u78 78),Z657,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5485 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2448 u107 107),(R Z7746 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3495⟩,⟨⟨Z897,(R (R (R Z4850 u12 12) u76 76) u107 107),Z897,Z897⟩,⟨Z1641,Z5727,Z1641,Z1641⟩,(R u99 Z2655 99),Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4095 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u118 118),Z5197,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1973 u118 118),Z6881,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z415 65),Z4523,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R (R Z5360 u100 100) u120 120),Z1322,Z1322⟩,⟨Z2202,Z7332,Z2202,Z2202⟩,Z3321⟩,⟨⟨(R u71 Z733 71),(R (R Z4782 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1533 126),(R Z5548 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 Z2491 108),Z7846,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3563⟩,⟨⟨(R Z941 u20 20),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5772,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2683,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1007 84),(R (R Z4896 u12 12) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1760 u100 100),(R Z5825 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u7 Z309 7),Z4255,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z5242,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z6926,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z490 u76 76),(R Z4615 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1374,(R Z5409 u120 120),Z1374,Z1374⟩,⟨Z2336,(R Z7528 u28 28),Z2336,Z2336⟩,Z3382⟩,⟨⟨Z804,(R (R (R Z4810 u12 12) u76 76) u120 120),Z804,Z804⟩,⟨Z1585,(R Z5614 u120 120),Z1585,Z1585⟩,(R u54 Z2566 54),Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4007 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z4951 u78 78),Z1023,Z1023⟩,⟨(R Z1844 u44 44),Z6054,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u117 Z2865 117)⟩,⟨⟨Z334,(R Z4335 u107 107),Z334,Z334⟩,⟨(R u84 Z1220 84),Z5285,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7025,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u126 Z3202 126)⟩,⟨⟨Z621,(R Z4700 u120 120),Z621,Z621⟩,⟨Z1421,Z5458,Z1421,Z1421⟩,⟨Z2407,(R Z7691 u28 28),Z2407,Z2407⟩,Z3445⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1605,(R (R (R Z5677 u100 100) u107 107) u120 120),Z1605,Z1605⟩,Z2626,Z3692⟩⟩,⟨⟨⟨Z141,(R (R Z4047 u12 12) u76 76),Z141,Z141⟩,⟨Z1088,(R Z5014 u78 78),Z1088,Z1088⟩,⟨Z1928,(R Z6840 u28 28),Z1928,Z1928⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z366 71),Z4431,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5324 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7158,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R Z3258 u125 125)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4750 u12 12) u76 76) u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1473 u61 61),(R Z5496 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2453 u107 107),(R Z7766 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3503⟩,⟨⟨(R u84 Z904 84),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1653,Z5738,Z1653,Z1653⟩,(R u99 Z2659 99),Z3759⟩⟩,⟨⟨⟨Z247,(R (R Z4112 u78 78) u120 120),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5205 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6887,Z1977,Z1977⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z424 65),(R Z4543 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R Z5370 u120 120),Z1336,Z1336⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z7356 u28 28),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,Z3328⟩,⟨⟨(R u71 Z742 71),(R (R Z4788 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1544 126),(R (R Z5556 u107 107) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u108 Z2499 108),Z3570⟩,⟨⟨(R u84 Z947 84),(R (R Z4876 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1704 65),(R Z5780 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2694,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u67 67),(R (R Z4882 u12 12) u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1729,(R Z5795 u107 107),Z1729,Z1729⟩,(R u117 Z2757 117)⟩,⟨⟨Z271,Z4203,Z271,Z271⟩,⟨(R u7 Z1143 7),Z5217,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z6892,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z436,Z4559,Z436,Z436⟩,⟨Z1341,(R (R Z5387 u107 107) u120 120),Z1341,Z1341⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7390,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3351⟩,⟨⟨(R u71 Z751 71),(R (R Z4794 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1558,Z5572,Z1558,Z1558⟩,(R u57 Z2522 57),Z3579⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1012 84),(R Z4921 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R Z5850 u120 120),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107)⟩,Z2830⟩,⟨⟨(R u71 Z318 71),(R Z4279 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,(R Z5253 u100 100),Z1184,Z1184⟩,⟨Z2047,Z6953,Z2047,Z2047⟩,Z3071⟩,⟨⟨(R Z515 u12 12),(R Z4639 u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1379,Z5423,Z1379,Z1379⟩,⟨(R Z2347 u125 125),(R Z7588 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3390⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4819 u12 12) u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1591,Z5637,Z1591,Z1591⟩,(R Z2584 u58 58),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4020 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1056 117),(R Z4965 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1899,Z6713,Z1899,Z1899⟩,(R u54 Z2879 54)⟩,⟨⟨(R u7 Z339 7),Z4371,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z5298,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),(R Z7072 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3211⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4736 u12 12) u76 76) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u84 Z1431 84),(R Z5470 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2417,(R Z7733 u28 28),Z2417,Z2417⟩,Z3456⟩,⟨⟨Z882,(R (R (R Z4841 u12 12) u76 76) u100 100),Z882,Z882⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5699 u100 100) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u99 Z2642 99),Z3713⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4067 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1108,(R Z5030 u78 78),Z1108,Z1108⟩,⟨(R u54 Z1940 54),Z6853,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u121 Z2949 121)⟩,⟨⟨Z386,Z4447,Z386,Z386⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5337 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2166 108),Z7295,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1490,Z5511,Z1490,Z1490⟩,⟨(R (R Z2478 u46 46) u64 64),Z7789,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3521⟩,⟨⟨Z909,(R (R Z4863 u12 12) u76 76),Z909,Z909⟩,⟨Z1658,(R Z5750 u120 120),Z1658,Z1658⟩,Z2669,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1000 84),(R (R Z4887 u12 12) u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1744,(R (R Z5808 u107 107) u120 120),Z1744,Z1744⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨(R Z295 u78 78),Z4223,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1149 7),Z5222,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z6898,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z459,Z4567,Z459,Z459⟩,⟨(R Z1364 u28 28),Z5395,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7447 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3357⟩,⟨⟨Z772,(R (R Z4799 u12 12) u76 76),Z772,Z772⟩,⟨Z1578,Z5586,Z1578,Z1578⟩,(R u121 Z2542 121),Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3984 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1016 84),(R (R Z4934 u78 78) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z5856,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u71 Z324 71),(R Z4303 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),Z5266,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2055,Z6976,Z2055,Z2055⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z4663 u120 120),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1387,Z5429,Z1387,Z1387⟩,⟨(R u126 Z2386 126),(R Z7594 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3424⟩,⟨⟨(R u1 Z823 1),(R (R Z4825 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1597,Z5652,Z1597,Z1597⟩,(R Z2607 u118 118),Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4028 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1067 117),(R Z4985 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z6773,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2885⟩,⟨⟨(R u7 Z343 7),Z4391,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),(R Z5304 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),(R Z7097 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z651,(R (R (R Z4741 u12 12) u76 76) u78 78),Z651,Z651⟩,⟨(R Z1443 u76 76),(R (R Z5478 u107 107) u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2431,(R Z7739 u28 28),Z2431,Z2431⟩,Z3471⟩,⟨⟨(R u84 Z891 84),(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1637,Z5710,Z1637,Z1637⟩,(R u99 Z2649 99),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4087 u78 78) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R Z5044 u78 78) u120 120),Z1119,Z1119⟩,⟨Z1965,Z6869,Z1965,Z1965⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z396 1),(R Z4496 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1317,(R Z5349 u120 120),Z1317,Z1317⟩,⟨(R u108 Z2177 108),Z7314,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z4777 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1498 u125 125),Z5519,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2486 108),Z7809,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3547⟩,⟨⟨Z935,(R (R (R Z4868 u12 12) u76 76) u107 107),Z935,Z935⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2677,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R (R Z4892 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1757,(R Z5820 u120 120),Z1757,Z1757⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u7 Z305 7),(R Z4243 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z5234,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z6920,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4587,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1369,(R Z5405 u120 120),Z1369,Z1369⟩,⟨Z2325,(R Z7491 u28 28),Z2325,Z2325⟩,Z3375⟩,⟨⟨Z782,(R (R Z4806 u12 12) u76 76),Z782,Z782⟩,⟨Z1582,Z5606,Z1582,Z1582⟩,(R u121 (R u117 Z2550 117) 121),Z3612⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3996 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1020 84),(R Z4946 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1837,(R Z5867 u120 120),Z1837,Z1837⟩,(R u117 Z2862 117)⟩,⟨⟨(R u71 Z331 71),Z4319,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,Z5275,Z1210,Z1210⟩,⟨(R Z2078 u100 100),(R Z6996 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u108 Z3116 108)⟩,⟨⟨Z609,(R Z4684 u120 120),Z609,Z609⟩,⟨Z1391,Z5437,Z1391,Z1391⟩,⟨Z2401,(R Z7633 u28 28),Z2401,Z2401⟩,Z3430⟩,⟨⟨(R u65 Z847 65),(R (R Z4831 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1602,(R Z5661 u100 100),Z1602,Z1602⟩,(R Z2612 u118 118),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4040 u12 12) u76 76) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z4991 u78 78) u100 100),Z1079,Z1079⟩,⟨Z1919,Z6788,Z1919,Z1919⟩,Z2897⟩,⟨⟨(R u71 Z363 71),Z4415,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z5312,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z7132 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3255⟩,⟨⟨Z663,(R (R (R Z4746 u12 12) u76 76) u78 78),Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),Z5486,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),(R Z7754 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3498⟩,⟨⟨(R u84 Z901 84),(R (R Z4851 u12 12) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1646,(R Z5729 u120 120),Z1646,Z1646⟩,(R u99 Z2656 99),Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4099 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u118 118),Z5200,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1974 u118 118),Z6884,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z418 65),Z4527,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,Z5366,Z1326,Z1326⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z7333 u28 28),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3323⟩,⟨⟨(R u71 Z736 71),(R (R Z4783 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1535 126),Z5549,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u108 Z2493 108),Z3564⟩,⟨⟨(R Z942 u20 20),(R (R (R (R Z4873 u12 12) u76 76) u107 107) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5773,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R Z2688 u20 20),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),(R (R Z4897 u12 12) u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1761 u100 100),Z5826,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u7 Z310 7),Z4259,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),(R Z5244 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R Z6936 u28 28),Z2030,Z2030⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z491 u78 78),(R Z4619 u107 107),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1375,Z5410,Z1375,Z1375⟩,⟨(R Z2342 u125 125),(R Z7529 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3384⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4811 u12 12) u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1586,Z5616,Z1586,Z1586⟩,(R u54 Z2567 54),Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4011 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R Z4952 u78 78),Z1044,Z1044⟩,⟨Z1871,Z6122,Z1871,Z1871⟩,(R u117 Z2866 117)⟩,⟨⟨(R u7 Z335 7),Z4339,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z5286,Z1222,Z1222⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7043 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u126 Z3203 126)⟩,⟨⟨Z625,(R Z4723 u120 120),Z625,Z625⟩,⟨(R u84 Z1422 84),Z5459,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2411,(R Z7694 u28 28),Z2411,Z2411⟩,Z3449⟩,⟨⟨Z859,(R (R Z4836 u12 12) u76 76),Z859,Z859⟩,⟨Z1606,(R Z5691 u100 100),Z1606,Z1606⟩,(R Z2634 u35 35),Z3696⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4048 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u54 Z1089 54),(R Z5015 u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u54 Z1930 54),(R Z6843 u28 28),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z367 71),(R Z4435 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z5326,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7176,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3259 u125 125)⟩,⟨⟨Z705,(R (R Z4768 u12 12) u76 76),Z705,Z705⟩,⟨Z1481,Z5498,Z1481,Z1481⟩,⟨Z2454,Z7771,Z2454,Z2454⟩,Z3505⟩,⟨⟨(R u84 Z905 84),(R (R Z4857 u12 12) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1654,(R Z5740 u120 120),Z1654,Z1654⟩,Z2661,Z3760⟩⟩,⟨⟨⟨Z261,(R Z4115 u78 78),Z261,Z261⟩,⟨(R u7 Z1135 7),Z5208,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6888,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z427 65),Z4547,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,Z5371,Z1337,Z1337⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R Z7360 u28 28),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,Z3333⟩,⟨⟨(R u71 Z745 71),(R (R Z4789 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1547 u78 78),Z5560,(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2504,Z3572⟩,⟨⟨(R u84 Z948 84),(R (R Z4877 u12 12) u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1712,(R Z5787 u120 120),Z1712,Z1712⟩,(R u84 Z2696 84),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z997 84),(R (R Z4883 u12 12) u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1734,(R (R Z5799 u107 107) u120 120),Z1734,Z1734⟩,(R u117 Z2758 117)⟩,⟨⟨Z289,Z4211,Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5219 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6893,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z440,Z4561,Z440,Z440⟩,⟨Z1358,Z5391,Z1358,Z1358⟩,⟨Z2295,(R Z7413 u28 28),Z2295,Z2295⟩,Z3352⟩,⟨⟨Z754,(R (R (R Z4796 u12 12) u76 76) u120 120),Z754,Z754⟩,⟨Z1560,(R Z5574 u120 120),Z1560,Z1560⟩,(R u121 Z2535 121),Z3589⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z3975 u12 12) u76 76) u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1013 84),(R Z4924 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5851 u120 120),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,Z2833⟩,⟨⟨(R u71 Z320 71),Z4283,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1191,(R (R Z5255 u100 100) u120 120),Z1191,Z1191⟩,⟨Z2052,Z6958,Z2052,Z2052⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z519,Z4643,Z519,Z519⟩,⟨Z1384,Z5424,Z1384,Z1384⟩,⟨(R u126 Z2377 126),(R Z7589 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3413⟩,⟨⟨Z811,(R (R Z4820 u12 12) u76 76),Z811,Z811⟩,⟨Z1592,(R Z5640 u120 120),Z1592,Z1592⟩,Z2590,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4023 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),(R Z4966 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),(R Z6738 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u54 Z2881 54)⟩,⟨⟨(R u7 Z340 7),Z4379,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z5300 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z7073,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3231⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4737 u12 12) u76 76) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1433,Z5471,Z1433,Z1433⟩,⟨Z2423,(R Z7735 u28 28),Z2423,Z2423⟩,Z3458⟩,⟨⟨Z884,(R (R (R Z4842 u12 12) u76 76) u100 100),Z884,Z884⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5700 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2644,Z3715⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R Z4071 u78 78),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨Z1110,(R (R Z5033 u78 78) u120 120),Z1110,Z1110⟩,⟨(R u54 Z1943 54),Z6854,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u121 Z2951 121)⟩,⟨⟨Z387,(R Z4459 u120 120),Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5339,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2171,(R Z7297 u28 28),Z2171,Z2171⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z716 7),(R (R Z4773 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1495 u125 125),Z5514,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7794,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3524⟩,⟨⟨Z915,(R (R (R Z4865 u12 12) u76 76) u120 120),Z915,Z915⟩,⟨Z1659,Z5761,Z1659,Z1659⟩,Z2671,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),(R (R Z4888 u12 12) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1746,(R Z5810 u107 107),Z1746,Z1746⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨Z296,Z4224,Z296,Z296⟩,⟨(R u71 Z1158 71),Z5227,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z6899,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z462 u12 12),(R Z4577 u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1365 u28 28),Z5397,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7448 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3359⟩,⟨⟨Z774,(R (R Z4800 u12 12) u76 76),Z774,Z774⟩,⟨Z1579,(R Z5587 u100 100),Z1579,Z1579⟩,(R u121 (R u117 Z2544 117) 121),Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3988 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),(R Z4936 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1830,(R Z5860 u120 120),Z1830,Z1830⟩,(R Z2849 u53 53)⟩,⟨⟨(R u71 Z325 71),Z4307,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),Z5267,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2058,Z6980,Z2058,Z2058⟩,(R u108 Z3105 108)⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4671,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1388,Z5433,Z1388,Z1388⟩,⟨(R u126 Z2388 126),(R Z7595 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3425⟩,⟨⟨(R u65 Z840 65),(R (R Z4828 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1598,(R Z5655 u100 100),Z1598,Z1598⟩,(R Z2608 u118 118),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4031 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,(R Z4986 u78 78),Z1070,Z1070⟩,⟨(R u117 Z1909 117),Z6774,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2888⟩,⟨⟨(R u7 Z344 7),Z4399,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),Z5305,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),Z7112,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3242⟩,⟨⟨Z653,(R (R (R Z4743 u12 12) u76 76) u78 78),Z653,Z653⟩,⟨Z1447,Z5481,Z1447,Z1447⟩,⟨Z2435,(R Z7742 u28 28),Z2435,Z2435⟩,Z3472⟩,⟨⟨(R u84 Z892 84),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1638,Z5712,Z1638,Z1638⟩,(R u99 Z2651 99),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4091 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5046 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1968,Z6872,Z1968,Z1968⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4504 u100 100) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1319,Z5351,Z1319,Z1319⟩,⟨Z2180,Z7320,Z2180,Z2180⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z723 7),(R (R Z4778 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1499 u125 125),Z5536,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2487 108),Z7815,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3548⟩,⟨⟨(R Z938 u20 20),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1694 65),Z5769,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2678,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1005 84),(R (R Z4893 u12 12) u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1758,Z5821,Z1758,Z1758⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R u7 Z306 7),Z4247,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z5237,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6922 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z3045 121)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4599 u107 107),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1372,Z5406,Z1372,Z1372⟩,⟨Z2332,(R Z7502 u28 28),Z2332,Z2332⟩,Z3376⟩,⟨⟨(R Z783 u12 12),(R (R Z4807 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1583,Z5610,Z1583,Z1583⟩,(R u121 (R u117 Z2551 117) 121),Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3999 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1021 84),(R Z4947 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5868,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z332 71),Z4327,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),(R Z5277 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6999 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u108 Z3117 108)⟩,⟨⟨Z615,Z4687,Z615,Z615⟩,⟨Z1392,(R Z5440 u120 120),Z1392,Z1392⟩,⟨Z2402,(R Z7649 u28 28),Z2402,Z2402⟩,Z3441⟩,⟨⟨(R u65 Z849 65),(R (R Z4832 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1603,(R (R Z5669 u100 100) u120 120),Z1603,Z1603⟩,Z2613,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4043 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5006 u78 78),Z1082,Z1082⟩,⟨Z1924,(R Z6808 u28 28),Z1924,Z1924⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z364 71),Z4419,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z5314,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z7135 u28 28),Z2136,Z2136⟩,Z3256⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z4748 u12 12) u76 76) u78 78) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5487,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2450 u107 107),(R Z7760 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3500⟩,⟨⟨(R u84 Z902 84),(R (R Z4852 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1649,Z5730,Z1649,Z1649⟩,Z2657,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4100 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u118 118),Z5201,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1975 u118 118),Z6885,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z421 65),Z4531,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5367,Z1328,Z1328⟩,⟨(R Z2212 u44 44),Z7337,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3325⟩,⟨⟨(R u71 Z739 71),(R (R Z4784 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1539 126),Z5550,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u108 Z2497 108),Z3566⟩,⟨⟨(R u84 Z944 84),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5776 u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R Z2689 u20 20),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1009 84),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1762 u100 100),(R Z5829 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u7 Z315 7),Z4263,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5245,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z6937,Z2041,Z2041⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z4623,(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1376,(R Z5415 u120 120),Z1376,Z1376⟩,⟨(R Z2344 u125 125),Z7537,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3385⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4812 u12 12) u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1588,Z5626,Z1588,Z1588⟩,(R u54 Z2573 54),Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4012 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u53 53),(R Z4953 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1893,(R Z6130 u28 28),Z1893,Z1893⟩,Z2868⟩,⟨⟨(R u7 Z336 7),Z4347,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),Z5287,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,(R Z7058 u28 28),Z2083,Z2083⟩,(R u126 Z3206 126)⟩,⟨⟨Z638,(R Z4727 u120 120),Z638,Z638⟩,⟨(R u84 Z1425 84),(R Z5461 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2412,(R Z7695 u28 28),Z2412,Z2412⟩,Z3451⟩,⟨⟨Z864,(R (R Z4837 u12 12) u76 76),Z864,Z864⟩,⟨Z1614,(R Z5693 u100 100),Z1614,Z1614⟩,Z2635,Z3707⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4055 u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1103,(R (R Z5018 u78 78) u120 120),Z1103,Z1103⟩,⟨Z1931,(R Z6846 u28 28),Z1931,Z1931⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z368 71),Z4439,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1282,Z5327,Z1282,Z1282⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7182,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z707 7),(R (R Z4769 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1484,Z5502,Z1484,Z1484⟩,⟨Z2463,Z7774,Z2463,Z2463⟩,Z3506⟩,⟨⟨(R u84 Z906 84),(R (R Z4858 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1655,Z5741,Z1655,Z1655⟩,Z2666,Z3762⟩⟩,⟨⟨⟨Z268,Z4191,Z268,Z268⟩,⟨(R u7 Z1137 7),Z5209,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z6889,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z428 65),Z4548,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,Z5375,Z1338,Z1338⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7372,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3337⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,Z5564,Z1553,Z1553⟩,Z2507,Z3574⟩,⟨⟨(R u84 Z950 84),(R (R Z4878 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1723,(R Z5790 u107 107),Z1723,Z1723⟩,(R u84 Z2701 84),Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24771 ok24771)
