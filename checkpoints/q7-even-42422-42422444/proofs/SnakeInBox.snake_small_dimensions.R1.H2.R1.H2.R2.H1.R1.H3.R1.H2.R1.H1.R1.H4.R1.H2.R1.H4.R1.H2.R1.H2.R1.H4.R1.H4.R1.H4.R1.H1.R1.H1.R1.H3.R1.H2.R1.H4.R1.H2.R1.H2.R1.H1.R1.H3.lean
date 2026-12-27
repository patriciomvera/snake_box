import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s23507 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 954848888547246108) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3288703013) (lf 981901273039798330) (lf 3288703013) (lf 3288703013)) (node (lf 12618104419007622332438) (lf 891820483057057800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3391803)) (node (node (lf 401441) (lf 981879282807029804) (lf 401441) (lf 401441)) (node (lf 9076653869361651826838) (lf 1117004865827602504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321377) (lf 6494001592850987663380) (lf 15101321377) (lf 15101321377)) (lf 3416479)) (node (node (lf 120407060603027) (lf 98960878813236) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 8412724223781565628506) (lf 15235342531) (lf 15235342531)) (node (lf 7449960523) (lf 936849889374634032) (lf 7449960523) (lf 7449960523)) (lf 918839886428602432)) (node (node (lf 12013854883) (lf 7822284278442500816950) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 101165002031112) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975) (lf 1117018061242564708))) (node (node (node (lf 7158066364012550996100) (lf 8412670146501176623132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040468655) (lf 1035953265466703930) (lf 16040468655) (lf 16040468655)) (node (lf 136354475983060) (lf 7453151215494289850380) (lf 136354475983060) (lf 136354475983060)) (lf 3424585)) (node (node (lf 1220629) (lf 963864884029227052) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 1117018059967332424) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 8191246162823429537812) (lf 15504007331) (lf 15504007331)) (lf 1116978478823964700)) (node (node (lf 103914386186389) (lf 8412580087702768582708) (lf 103914386186389) (lf 103914386186389)) (node (lf 117111747289221) (lf 134700912082952) (lf 117111747289221) (lf 117111747289221)) (node (lf 24562753638) (lf 1044957171689521246) (lf 24562753638) (lf 24562753638)) (lf 125353386082376)) (node (node (lf 11611185285) (lf 7896161326730020814902) (lf 11611185285) (lf 11611185285)) (node (lf 16040730831) (lf 891797393312530440) (lf 16040730831) (lf 16040730831)) (lf 16040845503) (lf 8486276978811053899804))) (node (node (node (lf 145140366778372) (lf 9150593952646429409308) (lf 145140366778372) (lf 145140366778372)) (node (lf 3959857203) (lf 8486421113790339317824) (lf 3959857203) (lf 3959857203)) (node (lf 15101305045) (lf 8560009903114404757516) (lf 15101305045) (lf 15101305045)) (lf 3490139)) (node (node (lf 12147925125) (lf 8486457131592242069548) (lf 12147925125) (lf 12147925125)) (node (lf 174826644299830) (lf 1026932872340865100) (lf 174826644299830) (lf 174826644299830)) (node (lf 1099004218327990436) (lf 7453205266386399789082) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1035922481624170540)) (node (node (lf 12819095707) (lf 918833287144243252) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489704943750) (lf 1103478676466827296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974899) (lf 1008922874092453972)) (node (node (lf 8486322024707295297670) (lf 981884781439172662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 882795691481792520) (lf 5839167571) (lf 5839167571)) (lf 3260681) (lf 819740897981153308))) (node (node (node (lf 1433739) (lf 9150395803058917769260) (lf 1433739) (lf 1433739)) (node (lf 9002857885867424759972) (lf 981890278997311552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070935) (lf 6272586620770541846548) (lf 14967070935) (lf 14967070935)) (lf 3309935)) (node (node (lf 118209782210711) (lf 9150611975841031946284) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115557171377) (lf 1026937270387376212) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870067985174806694) (lf 7674737335355692335136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100064618414134)) (node (node (lf 15100813469) (lf 8412724202890844700724) (lf 15100813469) (lf 15100813469)) (node (lf 1486246156249423938) (lf 738667307118723080) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 2007269) (lf 1026940571136852058)) (node (node (lf 1400875) (lf 105560230330426) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 855780690384781320) (lf 46734814781461) (lf 46734814781461)) (lf 3260709) (lf 981870486714007580)))) (node (node (node (node (lf 1335429) (lf 1035913683047874588) (lf 1335429) (lf 1335429)) (node (lf 103915460059277) (lf 116555346772026) (lf 103915460059277) (lf 103915460059277)) (node (lf 16577650887) (lf 909835981346619400) (lf 16577650887) (lf 16577650887)) (lf 3244351)) (node (node (lf 5570207763) (lf 94565114003500) (lf 5570207763) (lf 5570207763)) (node (lf 12416639157) (lf 1035944469373550664) (lf 12416639157) (lf 12416639157)) (node (lf 15101206689) (lf 7231916391796985692180) (lf 15101206689) (lf 15101206689)) (lf 85770967138332)) (node (node (lf 981870491076804746) (lf 981883680853540916) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734143692867) (lf 1026940568922259546) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181262891) (lf 891820490707484740) (lf 7181262891) (lf 7181262891)) (lf 1026926277485690944)) (node (node (lf 8338730055520019054755) (lf 864791191127326774) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 936830091722391560) (lf 112713566560397) (lf 112713566560397)) (lf 206716307161192) (lf 1117019160754192486))) (node (node (node (lf 2483200005) (lf 8043744272225569259548) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 136347495776314) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275482) (lf 828747003226963980) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277139)) (node (node (lf 46732801187861) (lf 94565114118188) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 8412670172889455689804) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731139264581) (lf 8560289130689348747284) (lf 57731139264581) (lf 57731139264581)) (lf 864785695783780396)) (node (node (lf 103914386137229) (lf 918833285130944564) (lf 103914386137229) (lf 103914386137229)) (node (lf 954875284410613892) (lf 134701985955848) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1958063) (lf 8560181070686570725444) (lf 1958063) (lf 1958063)) (lf 9060565064)) (node (node (lf 15369281669) (lf 8486457137089800208438) (lf 15369281669) (lf 15369281669)) (node (lf 14966972615) (lf 101165807435784) (lf 14966972615) (lf 14966972615)) (lf 15973728446) (lf 810733698726395932))) (node (node (node (lf 1663115) (lf 1035913683316555804) (lf 1663115) (lf 1663115)) (node (lf 3691405331) (lf 8265096213702441074752) (lf 3691405331) (lf 3691405331)) (node (lf 14832803997) (lf 7305676342096147333132) (lf 14832803997) (lf 14832803997)) (lf 3408225)) (node (node (lf 117110136348821) (lf 8412679162496524402732) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953575583) (lf 1117004865827848268) (lf 12953575583) (lf 12953575583)) (node (lf 61029808136231) (lf 1044936278955327514) (lf 61029808136231) (lf 61029808136231)) (lf 1116987274916986924)) (node (node (lf 14966841503) (lf 8412670159695316156468) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874311) (lf 134703463465030) (lf 57729796874311) (lf 57729796874311)) (lf 2023669) (lf 1035944471856726100)) (node (node (lf 12416589991) (lf 9150593966940080570422) (lf 12416589991) (lf 12416589991)) (node (lf 6107586627) (lf 792724797103849480) (lf 6107586627) (lf 6107586627)) (lf 3227927) (lf 7822239228152575868956))) (node (node (node (lf 1695879) (lf 7527091331768779194412) (lf 1695879) (lf 1695879)) (node (lf 9002857885867424645268) (lf 1008911876761583680) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038159) (lf 7453178241490100633620) (lf 14967038159) (lf 14967038159)) (lf 3424627)) (node (node (lf 1515671) (lf 819754092120686644) (lf 1515671) (lf 1515671)) (node (lf 869299194305052832) (lf 1117009263874359380) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 66527500755017) (lf 7231889378995314442276) (lf 66527500755017) (lf 66527500755017)) (lf 100064618692662)) (node (node (lf 1335331) (lf 8486529193584326639668) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 101164465094664) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121147495) (lf 1117012563684425818)) (node (node (lf 783720904639398026) (lf 123151745351738) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 186922681532436) (lf 936845484885409800) (lf 186922681532436) (lf 186922681532436)) (lf 3260711) (lf 85769020981276)))) (node (node (node (node (lf 1335431) (lf 8043699236229295472668) (lf 1335431) (lf 1335431)) (node (lf 846773498580123812) (lf 117654858416186) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16711868629) (lf 1044949469739221000) (lf 16711868629) (lf 16711868629)) (lf 3440961)) (node (node (lf 10403094675) (lf 7822284272944942678060) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 117654858416200) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 891813891221798932) (lf 7181475939) (lf 7181475939)) (lf 954848892238331932)) (node (node (lf 18143888236557) (lf 98963160514612) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 1026943867457142880) (lf 55531042054213) (lf 55531042054213)) (node (lf 876621) (lf 1071964475802632260) (lf 876621) (lf 876621)) (lf 112159246352456)) (node (node (lf 55528894275589) (lf 100062672257078) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793800333) (lf 792716001010696200) (lf 121509793800333) (lf 121509793800333)) (lf 16712016057) (lf 774704901707366428))) (node (node (node (lf 13221601413) (lf 8265123215508996046876) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 1008911876090298432) (lf 11879702701) (lf 11879702701)) (node (lf 999920078253867162) (lf 7674539165976971395084) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473749)) (node (node (lf 10182981059645083369476) (lf 8043699245025388494892) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559213) (lf 8412679180088710447180) (lf 12953559213) (lf 12953559213)) (node (lf 57731139018789) (lf 7231916392896497319958) (lf 57731139018789) (lf 57731139018789)) (lf 918828891312324652)) (node (node (lf 8117414157133615939732) (lf 1035926877187407924) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56629748359235) (lf 134703730999304) (lf 56629748359235) (lf 56629748359235)) (lf 16040730801) (lf 954875280248963148)) (node (node (lf 125906229436549) (lf 8265105215404137693238) (lf 125906229436549) (lf 125906229436549)) (node (lf 53331750395977) (lf 909815090625380360) (lf 53331750395977) (lf 53331750395977)) (lf 3252619) (lf 7822230220953321111580))) (node (node (node (lf 112710479093893) (lf 7084360466799689891884) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 9150539929242110165056) (lf 12282388643) (lf 12282388643)) (node (lf 192420978090070) (lf 891813890684928012) (lf 192420978090070) (lf 192420978090070)) (lf 3539297)) (node (node (lf 152837887811602) (lf 8412697176895033917484) (lf 152837887811602) (lf 152837887811602)) (node (lf 1581121) (lf 8412697198885266473044) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 7674638256163890004000) (lf 128108608643271) (lf 128108608643271)) (lf 981883683873701940)) (node (node (lf 53330676293661) (lf 8412679166894570913844) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 1103509465208782916) (lf 44535120437257) (lf 44535120437257)) (lf 2023651) (lf 981902375839809622)) (node (node (lf 15637880997) (lf 1035927976967716918) (lf 15637880997) (lf 15637880997)) (node (lf 14295916739) (lf 936839987327189000) (lf 14295916739) (lf 14295916739)) (lf 3244315) (lf 8412535038512355262492))) (node (node (node (lf 927837191354269830) (lf 8264961094718503436332) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11437512784544503578662) (lf 9150611986836148224064) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332689952801) (lf 828750302298767380) (lf 53332689952801) (lf 53332689952801)) (lf 3408249)) (node (node (lf 1515681) (lf 7822239241346715402292) (lf 1515681) (lf 1515681)) (node (lf 5033730115) (lf 9150566962934502342742) (lf 5033730115) (lf 5033730115)) (node (lf 15638257893) (lf 828759099868315690) (lf 15638257893) (lf 15638257893)) (lf 9060286522)) (node (node (lf 2886000675) (lf 9150620987438333214772) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 936825693675814920) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647) (lf 123154362876000)) (node (node (lf 95668988559498) (lf 954875276826345530) (lf 95668988559498) (lf 95668988559498)) (node (lf 14832804037) (lf 108863999754248) (lf 14832804037) (lf 14832804037)) (lf 3375413) (lf 7896071240443822080028)))) (node (node (node (node (lf 1597579) (lf 918820093004709916) (lf 1597579) (lf 1597579)) (node (lf 846773498580074636) (lf 1026943867054456890) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16711950549) (lf 6493920523659648335884) (lf 16711950549) (lf 16711950549)) (lf 3178821)) (node (node (lf 12013723795) (lf 8486367059599694495788) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 1117012562409111624) (lf 1515701) (lf 1515701)) (node (lf 15504023779) (lf 1071957876316946452) (lf 15504023779) (lf 15504023779)) (lf 1035913685262712860)) (node (node (lf 1279039888305635340) (lf 7822284277342989189172) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111747289283) (lf 9150621013826612281444) (lf 117111747289283) (lf 117111747289283)) (node (lf 630829) (lf 1071965575314260038) (lf 630829) (lf 630829)) (lf 117656804573256)) (node (node (lf 15369281699) (lf 8043699250522946633782) (lf 15369281699) (lf 15369281699)) (node (lf 990906280989720716) (lf 936831191234035720) (lf 990906280989720716) (lf 990906280989720716)) (lf 1810621) (lf 7822194192156302082076))) (node (node (node (lf 882795696851353733) (lf 9150566931048665137180) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1450157) (lf 7896125303430559924288) (lf 1450157) (lf 1450157)) (node (lf 15101305051) (lf 7231844329804901122060) (lf 15101305051) (lf 15101305051)) (lf 3490135)) (node (node (lf 117108525670547) (lf 918828889097732140) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 8412724216084984234060) (lf 12684992669) (lf 12684992669)) (node (lf 125909316706469) (lf 6272613645666841002010) (lf 125909316706469) (lf 125909316706469)) (lf 1008900883859898412)) (node (node (lf 10805829787) (lf 7896125296833490157620) (lf 10805829787) (lf 10805829787)) (node (lf 963883583311200390) (lf 1103489670241091596) (lf 963883583311200390) (lf 963883583311200390)) (lf 15973613744) (lf 1117004867103031372)) (node (node (lf 161635054706722) (lf 9150548930943806783542) (lf 161635054706722) (lf 161635054706722)) (node (lf 15101206735) (lf 747687700647411720) (lf 15101206735) (lf 15101206735)) (lf 3514795) (lf 8412526031313100505116))) (node (node (node (lf 918820095354028164) (lf 8264952087519248678956) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 169328347856932) (lf 963875880487796800) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321431) (lf 7305793435686459179020) (lf 15101321431) (lf 15101321431)) (lf 3424615)) (node (node (lf 12282224791) (lf 8486511174787770613804) (lf 12282224791) (lf 12282224791)) (node (lf 175926222913568) (lf 8412724220483030745172) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266394278) (lf 999900283084193824) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 98965107064884)) (node (node (lf 12953329823) (lf 8412697181293080428596) (lf 12953329823) (lf 12953329823)) (node (lf 12101532530700077023240) (lf 666609712007053320) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1859763) (lf 117657073172566)) (node (node (lf 127555161342116) (lf 963875879145439290) (lf 127555161342116) (lf 127555161342116)) (node (lf 14430134419) (lf 855777391849848840) (lf 14430134419) (lf 14430134419)) (lf 3490077) (lf 864776894657544220))) (node (node (node (lf 663565) (lf 9150404810258172526636) (lf 663565) (lf 663565)) (node (lf 7010591510958326464662) (lf 963882476215304264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457250336) (lf 7453205263087864905748) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506553)) (node (node (lf 50031738724379) (lf 8412535051706494795828) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 1026938369899003990) (lf 14161584323) (lf 14161584323)) (node (lf 16712016101) (lf 1044936280029069354) (lf 16712016101) (lf 16712016101)) (lf 126453166161978)) (node (node (lf 11476967587) (lf 954863182198292534) (lf 11476967587) (lf 11476967587)) (node (lf 5167996941) (lf 693635708220506120) (lf 5167996941) (lf 5167996941)) (lf 16712130743) (lf 1035953267949748324)) (node (node (lf 3288703019) (lf 1026932871938015290) (lf 3288703019) (lf 3288703019)) (node (lf 1761367) (lf 127555697704968) (lf 1761367) (lf 1761367)) (lf 3522869) (lf 8486367050803601473564))))) (node (node (node (node (node (lf 1106053) (lf 981870486714122268) (lf 1106053) (lf 1106053)) (node (lf 3020201997) (lf 1008922871206674490) (lf 3020201997) (lf 3020201997)) (node (lf 14967038151) (lf 936856480001851400) (lf 14967038151) (lf 14967038151)) (lf 3440955)) (node (node (lf 663585) (lf 1008900880973905964) (lf 663585) (lf 663585)) (node (lf 9076653868811560468630) (lf 981901273039798344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025113761) (lf 828753600833699860) (lf 123710025113761) (lf 123710025113761)) (lf 3383707)) (node (node (lf 711654513434574986) (lf 918833285130829876) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161633475) (lf 8486511200076538052698) (lf 14161633475) (lf 14161633475)) (node (lf 7449960491) (lf 1044936280431722544) (lf 7449960491) (lf 7449960491)) (lf 954868683179196480)) (node (node (lf 15235080355) (lf 7896071254737473241142) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301387) (lf 882786895388639240) (lf 121510062301387) (lf 121510062301387)) (lf 16577781943) (lf 126452897759334))) (node (node (node (lf 1409359877) (lf 8486457122796149047324) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 125351439925306) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 8559955859918876213260) (lf 1794139) (lf 1794139)) (lf 3457353)) (node (node (lf 29139004465171) (lf 981879282807144492) (lf 29139004465171) (lf 29139004465171)) (node (lf 2039993) (lf 126450951569480) (lf 2039993) (lf 2039993)) (node (lf 1035953273856082082) (lf 8560181044298291658772) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 810742500255236140)) (node (node (lf 103914386186381) (lf 8486367063997741006900) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840311429) (lf 134701180551176) (lf 125907840311429) (lf 125907840311429)) (node (lf 1958119) (lf 1071984267011932264) (lf 1958119) (lf 1958119)) (lf 125353654517832)) (node (node (lf 15369347237) (lf 8043735279319965663286) (lf 15369347237) (lf 15369347237)) (node (lf 13893198023) (lf 738678302235164680) (lf 13893198023) (lf 13893198023)) (lf 16510730462) (lf 774704904928591900))) (node (node (node (lf 1155211) (lf 8486529180390187106332) (lf 1155211) (lf 1155211)) (node (lf 3557187619) (lf 918839884214009920) (lf 3557187619) (lf 3557187619)) (node (lf 15101305037) (lf 7010501415318493364236) (lf 15101305037) (lf 15101305037)) (lf 3539291)) (node (node (lf 14295408773) (lf 954857686116761644) (lf 14295408773) (lf 14295408773)) (node (lf 106115691372703) (lf 9150611993433217990732) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099005867796758692) (lf 7674566195271317061658) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 94567060553772)) (node (node (lf 14966579355) (lf 9150503893848021368884) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 1103490771094913056) (lf 44535120453701) (lf 44535120453701)) (lf 811059) (lf 1026937272333533268)) (node (node (lf 11879637157) (lf 9150566945342316298294) (lf 11879637157) (lf 11879637157)) (node (lf 6107603027) (lf 891802890870751240) (lf 6107603027) (lf 6107603027)) (lf 3195157) (lf 7084369465202851627036))) (node (node (node (lf 1695883) (lf 819749694074175532) (lf 1695883) (lf 1695883)) (node (lf 9002857885867424759956) (lf 9150566950839874437184) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245099679) (lf 828747003763834900) (lf 122610245099679) (lf 122610245099679)) (lf 3482023)) (node (node (lf 7896026205551422750854) (lf 1035922479409578028) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115557105825) (lf 9150611997831264501844) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908841) (lf 8560181050895361425440) (lf 1908841) (lf 1908841)) (lf 963870384875814966)) (node (node (lf 123708011454621) (lf 8486511179185817124916) (lf 123708011454621) (lf 123708011454621)) (node (lf 120410416455883) (lf 747674506507681800) (lf 120410416455883) (lf 120410416455883)) (lf 2007253) (lf 1035947770123173978)) (node (node (lf 58827831877675) (lf 1116998268757737530) (lf 58827831877675) (lf 58827831877675)) (node (lf 186922681647172) (lf 882802288551657480) (lf 186922681647172) (lf 186922681647172)) (lf 3162407) (lf 1008892084880883740)))) (node (node (node (node (lf 1597573) (lf 85769021095964) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 1117009263874179130) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 936857579513495560) (lf 122609976533143) (lf 122609976533143)) (lf 3350935)) (node (node (lf 1812127763) (lf 1116987273641410604) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 116555346772040) (lf 12953526455) (lf 12953526455)) (node (lf 1013431976714698912) (lf 7674638249566820237332) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 85771235573788)) (node (node (lf 981871590588432522) (lf 1008905279020417076) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042021443) (lf 9150612001129799385178) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076604459) (lf 909834889216999492) (lf 61030076604459) (lf 61030076604459)) (lf 1035933476740448320)) (node (node (lf 1351717) (lf 954863182198407222) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 999880487445102600) (lf 121510062301381) (lf 121510062301381)) (lf 206716307161192) (lf 136348770959466))) (node (node (node (lf 4630683653) (lf 8412679153700431380508) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 918839882200711232) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224209946) (lf 7231817308207136849932) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375445)) (node (node (lf 46732801122309) (lf 1116987273641525292) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414164371814563866) (lf 954875278302806092) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6778806341) (lf 828747003898052630) (lf 6778806341) (lf 6778806341)) (lf 94567060275244)) (node (node (lf 121506572181645) (lf 981883680853655604) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878448541828) (lf 16443179016) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911055) (lf 8560226106682844512324) (lf 16040911055) (lf 16040911055)) (lf 9329000520)) (node (node (lf 99517413499013) (lf 954863183674900534) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040714439) (lf 855771894291628040) (lf 16040714439) (lf 16040714439)) (lf 3162371) (lf 7084360458003596869660))) (node (node (node (lf 1155085) (lf 1116978477548781596) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 8412670166292385923136) (lf 12282405043) (lf 12282405043)) (node (lf 14832738461) (lf 828759097855049740) (lf 14832738461) (lf 14832738461)) (lf 3440993)) (node (node (lf 117110136283269) (lf 963864885371519020) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292335) (lf 963886875604074580) (lf 12819292335) (lf 12819292335)) (node (lf 108203214782563847118798918) (lf 828759099197227040) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 98965375107124)) (node (node (lf 1318945) (lf 954862084163272756) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 134704134553680) (lf 44535120453641) (lf 44535120453641)) (lf 2007267) (lf 116557561544788)) (node (node (lf 15637815463) (lf 8486529194683838267446) (lf 15637815463) (lf 15637815463)) (node (lf 102157552558725185994768402) (lf 101166210138120) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3277079) (lf 7896026204447548293148))) (node (node (node (lf 1433759) (lf 7822239236948668891180) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 9150593972437638709312) (lf 1499191) (lf 1499191)) (node (lf 14967038111) (lf 7674539170375017906196) (lf 14967038111) (lf 14967038111)) (lf 3506547)) (node (node (lf 12416458901) (lf 7084369478396991160372) (lf 12416458901) (lf 12416458901)) (node (lf 869299194036617376) (lf 8265123247394833252438) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500738633) (lf 7010555471708161441828) (lf 66527500738633) (lf 66527500738633)) (lf 100064887128118)) (node (node (lf 2617548835) (lf 1026919678201331764) (lf 2617548835) (lf 2617548835)) (node (lf 981896882577490058) (lf 882782497342062600) (lf 981896882577490058) (lf 981896882577490058)) (lf 8121147479) (lf 1026943869403299936)) (node (node (lf 783720904639398026) (lf 125351037042746) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916741) (lf 1044931877552914440) (lf 14295916741) (lf 14295916741)) (lf 3309863) (lf 864776895194464284)))) (node (node (node (node (lf 1597575) (lf 8265060165114212745244) (lf 1597575) (lf 1597575)) (node (lf 792728653582860428) (lf 1026940568519524410) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761493) (lf 1071984262045827080) (lf 1761493) (lf 1761493)) (lf 3506497)) (node (node (lf 12013707411) (lf 7896071249239915102252) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 1026940568519524424) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 909828289731313684) (lf 7181492323) (lf 7181492323)) (lf 981870490002604060)) (node (node (lf 15944730714125) (lf 1116991671687921716) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 9150612004428334268512) (lf 55531042086981) (lf 55531042086981)) (node (lf 876589) (lf 909835988728627270) (lf 876589) (lf 876589)) (lf 112159514787912)) (node (node (lf 10773348923200854310916) (lf 1116992771199664182) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 990906280989769924) (lf 101165136265224) (lf 990906280989769924) (lf 990906280989769924)) (lf 1121531563521933496) (lf 7084324429206577840156))) (node (node (node (lf 11074183301) (lf 8412697168098940895260) (lf 11074183301) (lf 11074183301)) (node (lf 1450159) (lf 1026926274868215872) (lf 1450159) (lf 1450159)) (node (lf 999920078253801626) (lf 6272613637970259607564) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490133)) (node (node (lf 10537312403) (lf 8265060173910305767468) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 963882477557563468) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 936849887629803542) (lf 6778560549) (lf 6778560549)) (lf 954857688331354156)) (node (node (lf 8117414157133615939724) (lf 98963160629300) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687899719) (lf 134704133701640) (lf 56630687899719) (lf 56630687899719)) (lf 15638077617) (lf 981896878281670732)) (node (node (lf 8412526040113556504708) (lf 8412679167994082541622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6510223433) (lf 936836688792256520) (lf 6510223433) (lf 6510223433)) (lf 3260675) (lf 7896017197248293535772))) (node (node (node (lf 112711552835717) (lf 810742495758942252) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 8265105220901695832128) (lf 12282388627) (lf 12282388627)) (node (lf 123710025195727) (lf 909828289194442764) (lf 123710025195727) (lf 123710025195727)) (lf 3391845)) (node (node (lf 1252047979033059346) (lf 981879283881033772) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 175926223028272) (lf 8486484175180238897236) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805324288199) (lf 882806692772347936) (lf 135805324288199) (lf 135805324288199)) (lf 981883684142137396)) (node (node (lf 6510092321) (lf 963869283418030132) (lf 6510092321) (lf 6510092321)) (node (lf 57729259970569) (lf 1103496271203270726) (lf 57729259970569) (lf 57729259970569)) (lf 2023635) (lf 1008923973335646294)) (node (node (lf 15637881009) (lf 9150620988537844842550) (lf 15637881009) (lf 15637881009)) (node (lf 14295916691) (lf 1044926379994693640) (lf 14295916691) (lf 14295916691)) (lf 3375389) (lf 8486322014807327686684))) (node (node (node (lf 106505) (lf 8412535047308448284716) (lf 106505) (lf 106505)) (node (lf 11437512784544503578646) (lf 1035933474525855808) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818512) (lf 7010483405318030360596) (lf 193520556818512) (lf 193520556818512)) (lf 3424633)) (node (node (lf 101165808402580) (lf 7896026217641687826484) (lf 101165808402580) (lf 101165808402580)) (node (lf 5033746499) (lf 8412724221582542372950) (lf 5033746499) (lf 5033746499)) (node (lf 16712016103) (lf 7010555475006696325162) (lf 16712016103) (lf 16712016103)) (lf 116557561364538)) (node (node (lf 3422871587) (lf 1116991671688314932) (lf 3422871587) (lf 3422871587)) (node (lf 5436448843) (lf 1044912086343319560) (lf 5436448843) (lf 5436448843)) (lf 7986667575) (lf 123154631311456)) (node (node (lf 1417261) (lf 963882476215304250) (lf 1417261) (lf 1417261)) (node (lf 14295802005) (lf 111063023042568) (lf 14295802005) (lf 14295802005)) (lf 3391797) (lf 8043645193033766928412)))) (node (node (node (node (lf 1335443) (lf 9150503880653881835548) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 1035951066443415610) (lf 11879702699) (lf 11879702699)) (node (lf 1843413) (lf 828743704692031500) (lf 1843413) (lf 1843413)) (lf 3162439)) (node (node (lf 12013756563) (lf 864785693569187884) (lf 12013756563) (lf 12013756563)) (node (lf 16711622837) (lf 1026943867054456904) (lf 16711622837) (lf 16711622837)) (node (lf 15369789635) (lf 7305793440084505690132) (lf 15369789635) (lf 15369789635)) (lf 1035913685531148316)) (node (node (lf 1279038238836817932) (lf 7896071253637961613364) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311491) (lf 1117018059967381604) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 936859785516154954) (lf 1957999) (lf 1957999)) (lf 119856096297032)) (node (node (lf 125905692565667) (lf 8412634131997808754742) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 1044917583901540360) (lf 14027448523) (lf 14027448523)) (lf 16376365244) (lf 7895981168451274506268))) (node (node (node (lf 1237127) (lf 8412724189696705167388) (lf 1237127) (lf 1237127)) (node (lf 12953460909) (lf 8043699256020504772672) (lf 12953460909) (lf 12953460909)) (node (lf 14832853205) (lf 7305631306099873546252) (lf 14832853205) (lf 14832853205)) (lf 3359067)) (node (node (lf 117110136283283) (lf 9150503889449974857772) (lf 117110136283283) (lf 117110136283283)) (node (lf 864795044384964764) (lf 8486511192379956658252) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 128108474179749) (lf 828750302701420570) (lf 128108474179749) (lf 128108474179749)) (lf 1026915282100977708)) (node (node (lf 12819112095) (lf 8265060178308352278580) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 1103490769752735756) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15570960560) (lf 981901276059746388)) (node (node (lf 12282290339) (lf 8265123229802647207990) (lf 12282290339) (lf 12282290339)) (node (lf 15101206733) (lf 765702099425329160) (lf 15101206733) (lf 15101206733)) (lf 3547567) (lf 8486313007608072929308))) (node (node (node (lf 918828891447050372) (lf 8412526040109193527340) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 169328347856916) (lf 9150548936441364922432) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101321423) (lf 8781532961585907662860) (lf 15101321423) (lf 15101321423)) (lf 3457383)) (node (node (lf 14429905047) (lf 1008900881645305900) (lf 14429905047) (lf 14429905047)) (node (lf 106115691421881) (lf 1008922871877861460) (lf 106115691421881) (lf 106115691421881)) (node (lf 8781695141208057757862) (lf 1044936279357980704) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 98965375500340)) (node (node (lf 15100813471) (lf 8486484157588052852788) (lf 15100813471) (lf 15100813471)) (node (lf 1663051) (lf 675616911396012040) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 1117010364661170262)) (node (node (lf 127555698213028) (lf 981890277923356730) (lf 127555698213028) (lf 127555698213028)) (node (lf 14698569923) (lf 891806189405683720) (lf 14698569923) (lf 14698569923)) (lf 3522845) (lf 85766739279900))) (node (node (node (lf 270345) (lf 864785690750566444) (lf 270345) (lf 270345)) (node (lf 9076653869361651925158) (lf 981896874993221704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556703776) (lf 7674566191972782178324) (lf 193520556703776) (lf 193520556703776)) (lf 3539321)) (node (node (lf 1270064574820999186) (lf 8486322028001467220020) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 15235326147) (lf 9150611998930776129622) (lf 15235326147) (lf 15235326147)) (node (lf 1908965) (lf 8560181056392919564330) (lf 1908965) (lf 1908965)) (lf 9329000506)) (node (node (lf 12013838499) (lf 1008906378532044854) (lf 12013838499) (lf 12013838499)) (node (lf 5436448837) (lf 720657306387382280) (lf 5436448837) (lf 5436448837)) (lf 2023655) (lf 125353386131556)) (node (node (lf 24741897609229) (lf 1035940071326974010) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 130854232637448) (lf 52232641470535) (lf 52232641470535)) (lf 3359031) (lf 864776897476165660))))) (node (node (node (node (node (lf 1138821) (lf 1008892084880998428) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 1026937269984591930) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577716439) (lf 1044942872669356040) (lf 16577716439) (lf 16577716439)) (lf 3506491)) (node (node (lf 663601) (lf 1026915279751823404) (lf 663601) (lf 663601)) (node (lf 106115288719541) (lf 1008922871206674504) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305041) (lf 828755799856988180) (lf 15101305041) (lf 15101305041)) (lf 774704907143184412)) (node (node (lf 8043492070650799079562) (lf 954862082686664756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 1008926170412744794) (lf 15235375299) (lf 15235375299)) (node (lf 7181459531) (lf 8560172052492199690288) (lf 7181459531) (lf 7181459531)) (lf 954868683447631936)) (node (node (lf 12013887651) (lf 8412580088802280210486) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 891794094777597960) (lf 114912724082829) (lf 114912724082829)) (lf 16577650871) (lf 126453166194790))) (node (node (node (lf 4630585349) (lf 954848890023739420) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 1117018059967332410) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 5903633720499123699724) (lf 52232909840411) (lf 52232909840411)) (lf 3195211)) (node (node (lf 46732801122323) (lf 1026915279751938092) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 136347495776328) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 8191291198819703324692) (lf 1876069) (lf 1876069)) (lf 819749699509993516)) (node (node (lf 103914654638221) (lf 864790091615698996) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377182341) (lf 134701314785288) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911023) (lf 7453376426261984362564) (lf 16040911023) (lf 16040911023)) (lf 126452897726536)) (node (node (lf 12148056197) (lf 8265096208204882935862) (lf 12148056197) (lf 12148056197)) (node (lf 14966972619) (lf 747685501624123400) (lf 14966972619) (lf 14966972619)) (lf 16510730430) (lf 9150359765465805717532))) (node (node (node (lf 1269899) (lf 1026906484061798428) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 7896161332227578953792) (lf 3959873587) (lf 3959873587)) (node (lf 15101304989) (lf 7231871351402665394188) (lf 15101304989) (lf 15101304989)) (lf 3318163)) (node (node (lf 14295670933) (lf 9150539918246993887276) (lf 14295670933) (lf 14295670933)) (node (lf 12953575607) (lf 1035940071595622476) (lf 12953575607) (lf 12953575607)) (node (lf 61029942616103) (lf 891813891624452122) (lf 61029942616103) (lf 61029942616103)) (lf 94567328989228)) (node (node (lf 12819095703) (lf 8043735278220454035508) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 134702523875376) (lf 57729259987013) (lf 57729259987013)) (lf 679987) (lf 1026937272601968724)) (node (node (lf 12416508069) (lf 8412724203990356328502) (lf 12416508069) (lf 12416508069)) (node (lf 6107619411) (lf 1044925280483049480) (lf 6107619411) (lf 6107619411)) (lf 3277077) (lf 819740898920677404))) (node (node (node (lf 1302663) (lf 7084369473998944649260) (lf 1302663) (lf 1302663)) (node (lf 9002839869819446395028) (lf 8412724209487914467392) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070927) (lf 7231817312605183361044) (lf 14967070927) (lf 14967070927)) (lf 3359091)) (node (node (lf 1237141) (lf 9150620983040286703660) (lf 1237141) (lf 1237141)) (node (lf 869299194305118384) (lf 1035944469642133588) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500755045) (lf 8560226086891635212320) (lf 66527500755045) (lf 66527500755045)) (lf 1008906381149601846)) (node (node (lf 15101075617) (lf 1008905279691817012) (lf 15101075617) (lf 15101075617)) (node (lf 120410282221763) (lf 765688905285599240) (lf 120410282221763) (lf 120410282221763)) (lf 2007221) (lf 1035947770391609434)) (node (node (lf 58827831861283) (lf 112155286896698) (lf 58827831861283) (lf 58827831861283)) (node (lf 186922681647124) (lf 891809487940616200) (lf 186922681647124) (lf 186922681647124)) (lf 3211559) (lf 1026906483658801180)))) (node (node (node (node (lf 1138823) (lf 1116978477548503068) (lf 1138823) (lf 1138823)) (node (lf 103915728511117) (lf 1008923970718318650) (lf 103915728511117) (lf 103915728511117)) (node (lf 9076798001593970114710) (lf 1044943972181000200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375425)) (node (node (lf 5570224147) (lf 864785691287486508) (lf 5570224147) (lf 5570224147)) (node (lf 12953526455) (lf 1117009263874179144) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 8781442893991406600212) (lf 1859683) (lf 1859683)) (lf 85770967253020)) (node (node (lf 1286173) (lf 1026919677798334516) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 1117012562409242714) (lf 46734412161093) (lf 46734412161093)) (node (lf 58830516477995) (lf 936856486981271620) (lf 58830516477995) (lf 58830516477995)) (lf 105562445267008)) (node (node (lf 55528894275619) (lf 981884780365283382) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724033677) (lf 1044916484389896200) (lf 114912724033677) (lf 114912724033677)) (lf 25233924214) (lf 6641602571436743295004))) (node (node (node (lf 10000375941) (lf 963856089278496796) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 954868679756546112) (lf 16040583343) (lf 16040583343)) (node (lf 1558295504352788506) (lf 7305604284502109274124) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391829)) (node (node (lf 10182836931262867980292) (lf 7822338316140471222316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414162721943142426) (lf 9150539935839179931724) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778806309) (lf 828750302432985110) (lf 6778806309) (lf 6778806309)) (lf 94567328710700)) (node (node (lf 6936696433977169445004) (lf 1008905279020531764) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026937276495052932) (lf 134703328296968) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927441) (lf 8560226107782356140102) (lf 16040927441) (lf 16040927441)) (lf 136348502523976)) (node (node (lf 125906229502117) (lf 9150539923744552026166) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040845519) (lf 882793492458504200) (lf 16040845519) (lf 16040845519)) (lf 3195139) (lf 810733699665920028))) (node (node (node (lf 42334217805837) (lf 6715425585324827770924) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 8486457142587358347328) (lf 12148170915) (lf 12148170915)) (node (lf 1826911) (lf 7010555458514021908492) (lf 1826911) (lf 1826911)) (lf 3490145)) (node (node (lf 7822230220957683957892) (lf 9150548925446248644652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819292319) (lf 9150548947436481200212) (lf 12819292319) (lf 12819292319)) (node (lf 108203214782563847118798886) (lf 7231916398394055458848) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 98965106786356)) (node (node (lf 4362346525) (lf 9150539922645040398388) (lf 4362346525) (lf 4362346525)) (node (lf 57729259986953) (lf 134705745166440) (lf 57729259986953) (lf 57729259986953)) (lf 2007251) (lf 1117009265149542484)) (node (node (lf 12416589989) (lf 1026920777712959542) (lf 12416589989) (lf 12416589989)) (node (lf 14430150867) (lf 855775192826560520) (lf 14430150867) (lf 14430150867)) (lf 3293463) (lf 8043600157037493141532))) (node (node (node (lf 1695903) (lf 7896026213243641315372) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 8486529200181396406336) (lf 30239992635415) (lf 30239992635415)) (node (lf 8265145767599913156766) (lf 6272613642368306118676) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3252619)) (node (node (lf 1319061) (lf 819754093060210740) (lf 1319061) (lf 1319061)) (node (lf 869298094524989600) (lf 8412697199984778100822) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15638257893) (lf 828755801064947750) (lf 15638257893) (lf 15638257893)) (lf 1116992772206690358)) (node (node (lf 2885984291) (lf 9150611980239078457396) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 891789696731021320) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147447) (lf 1035951068658057312)) (node (node (lf 95669055742090) (lf 7114129466) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916693) (lf 104465953177608) (lf 14295916693) (lf 14295916693)) (lf 3195179) (lf 7527136358968959959068)))) (node (node (node (node (lf 1204363) (lf 8412634117704157593628) (lf 1204363) (lf 1204363)) (node (lf 846773498580123788) (lf 119853881704506) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1843415) (lf 5903624713299868942348) (lf 1843415) (lf 1843415)) (lf 3522881)) (node (node (lf 14161191059) (lf 8043645201829859950636) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 1035947767908483144) (lf 12953526453) (lf 12953526453)) (node (lf 7181459523) (lf 936849887495585812) (lf 7181459523) (lf 7181459523)) (lf 1026906486007955484)) (node (node (lf 18143888187405) (lf 864790089333997620) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021381) (lf 1117015860944126048) (lf 55531042021381) (lf 55531042021381)) (node (lf 827469) (lf 936857586492899398) (lf 827469) (lf 827469)) (lf 116557292929096)) (node (node (lf 11611185315) (lf 7822338321638029361206) (lf 11611185315) (lf 11611185315)) (node (lf 990906280989769868) (lf 882787994900283400) (lf 990906280989769868) (lf 990906280989769868)) (lf 2007261) (lf 774704902646890524))) (node (node (node (lf 13221666949) (lf 8486484144393913319452) (lf 13221666949) (lf 13221666949)) (node (lf 12953460911) (lf 105560230395968) (lf 12953460911) (lf 12953460911)) (node (lf 990912328639266970) (lf 6493974566855176880140) (lf 990912328639266970) (lf 990912328639266970)) (lf 3539285)) (node (node (lf 12147925139) (lf 8412634126500250615852) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 8265123241897275113548) (lf 12685058221) (lf 12685058221)) (node (lf 13134550210374361710628) (lf 1044936278686892054) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 963864887586111532)) (node (node (lf 8117414155484147122316) (lf 1116991671688036404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468220762355195970) (lf 134705744510984) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 15973810384) (lf 1026932874287022156)) (node (node (lf 1368103) (lf 8486466144289054965814) (lf 1368103) (lf 1368103)) (node (lf 123709085573325) (lf 1044923081459761160) (lf 123709085573325) (lf 123709085573325)) (lf 3293443) (lf 8043591149838238384156))) (node (node (node (lf 112711552966797) (lf 7527082324569524437036) (lf 112711552966797) (lf 112711552966797)) (node (lf 819754100241744018) (lf 8412679173491640680512) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101321435) (lf 936849886958714892) (lf 15101321435) (lf 15101321435)) (lf 3457381)) (node (node (lf 12282159251) (lf 9150566939844758159404) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028256) (lf 981901274113589332) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526599) (lf 891813892027105312) (lf 131407143526599) (lf 131407143526599)) (lf 1008905281906409524)) (node (node (lf 10805829789) (lf 9150548929844295155764) (lf 10805829789) (lf 10805829789)) (node (lf 57729796874249) (lf 1103509465343000646) (lf 57729796874249) (lf 57729796874249)) (lf 2023603) (lf 1026938372113596502)) (node (node (lf 101166882275492) (lf 1116992771199942710) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698602707) (lf 792726996127137800) (lf 14698602707) (lf 14698602707)) (lf 3391773) (lf 819740901202378780))) (node (node (node (lf 270349) (lf 8486322023603420708908) (lf 270349) (lf 270349)) (node (lf 105015642841239) (lf 1116998268758081600) (lf 105015642841239) (lf 105015642841239)) (node (lf 193520556818464) (lf 7231844334202947633172) (lf 193520556818464) (lf 193520556818464)) (lf 3449251)) (node (node (lf 1269787) (lf 8043600170231632674868) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1008923971389489238) (lf 13356277955) (lf 13356277955)) (node (lf 1908967) (lf 891813892698193962) (lf 1908967) (lf 1908967)) (lf 123154631229498)) (node (node (lf 6644097059) (lf 864791188308705334) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921869) (lf 1071933684510195720) (lf 44535388921869) (lf 44535388921869)) (lf 2040055) (lf 1117015861950873696)) (node (node (lf 26941055131685) (lf 981896874993221690) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 114361557975048) (lf 121510330671253) (lf 121510330671253)) (lf 3424565) (lf 8265006121918684200988)))) (node (node (node (node (lf 1597587) (lf 8043735265026314502172) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 123152416636986) (lf 11879702695) (lf 11879702695)) (node (lf 2040021) (lf 7010429357724455305228) (lf 2040021) (lf 2040021)) (lf 3211591)) (node (node (lf 14161240211) (lf 918828887084433452) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 123152416637000) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 8560172037099036901396) (lf 15369789603) (lf 15369789603)) (lf 85771235967004)) (node (node (lf 1279039888305586188) (lf 8043645206227906461748) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377182403) (lf 1117019159479009382) (lf 125908377182403) (lf 125908377182403)) (node (lf 201218077835366) (lf 1044946176573243466) (lf 201218077835366) (lf 201218077835366)) (lf 123154362794056)) (node (node (lf 125906229436579) (lf 8486421108292781178934) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027448519) (lf 720660604922314760) (lf 14027448519) (lf 14027448519)) (lf 16577847487) (lf 8043555121041219354652))) (node (node (node (lf 1368199) (lf 8486511165991677591580) (lf 1368199) (lf 1368199)) (node (lf 1581233) (lf 8265060184905422045248) (lf 1581233) (lf 1581233)) (node (lf 14832853197) (lf 7453205258689818394636) (lf 14832853197) (lf 14832853197)) (lf 3391835)) (node (node (lf 12147990677) (lf 8265096202707324796972) (lf 12147990677) (lf 12147990677)) (node (lf 1564735) (lf 1008918473831350348) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004484) (lf 7231844337501482516506) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 1026915282369413164)) (node (node (lf 14966595743) (lf 8412634130898297126964) (lf 14966595743) (lf 14966595743)) (node (lf 1035945575395639430) (lf 1103509461450686476) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 974947) (lf 981901276328181844)) (node (node (lf 12282355879) (lf 8412697182392592056374) (lf 12282355879) (lf 12282355879)) (node (lf 123159329751244) (lf 792723697592205320) (lf 123159329751244) (lf 123159329751244)) (lf 3383707) (lf 810733701947621404))) (node (node (node (lf 918828892453707914) (lf 8486313016404165951532) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 169328347742228) (lf 8265123235300205346880) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321375) (lf 8560181039900245147660) (lf 15101321375) (lf 15101321375)) (lf 3244399)) (node (node (lf 118208171532435) (lf 8486529189186280128556) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115691421857) (lf 9150593983432754987092) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076843046387410583718) (lf 7305793446681575456800) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1116991672695062580)) (node (node (lf 123708011454623) (lf 981883681927544884) (lf 123708011454623) (lf 123708011454623)) (node (lf 58829979623499) (lf 693631310173929480) (lf 58829979623499) (lf 58829979623499)) (lf 1108019663920054450) (lf 1008926172358901850)) (node (node (lf 127555698294950) (lf 1008911876090232890) (lf 127555698294950) (lf 127555698294950)) (node (lf 14698569875) (lf 936842186350477320) (lf 14698569875) (lf 14698569875)) (lf 3178789) (lf 918820090991296540))) (node (node (node (lf 401417) (lf 918828887084318764) (lf 401417) (lf 401417)) (node (lf 9076653869361651925142) (lf 1026932871938015304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321437) (lf 8191075026037589147668) (lf 15101321437) (lf 15101321437)) (lf 3187075)) (node (node (lf 87421711769747) (lf 819754095341912116) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624729795) (lf 9150621006130030886998) (lf 13624729795) (lf 13624729795)) (node (lf 16712016101) (lf 882806693846089776) (lf 16712016101) (lf 16712016101)) (lf 136348770959418)) (node (node (lf 15235063971) (lf 1026920777309962294) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 747678904554258440) (lf 44535388872717) (lf 44535388872717)) (lf 2023639) (lf 125353654567012)) (node (node (lf 3020251173) (lf 112157300195386) (lf 3020251173) (lf 3020251173)) (node (lf 52232641372183) (lf 891817184522125320) (lf 52232641372183) (lf 52232641372183)) (lf 3522871) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 1204357) (lf 1026906483658915868) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 1035944469373550650) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967038103) (lf 1071964470836232200) (lf 14967038103) (lf 14967038103)) (lf 3522875)) (node (node (lf 1543675923) (lf 1035922479140782124) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 1026937269984591944) (lf 12416639157) (lf 12416639157)) (node (lf 15101304993) (lf 828759098391920660) (lf 15101304993) (lf 15101304993)) (lf 810733704162213916)) (node (node (lf 981871590655615114) (lf 963869282075623476) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 9150593986731289870426) (lf 1613893) (lf 1613893)) (node (lf 7181459499) (lf 1044939579503476798) (lf 7181459499) (lf 7181459499)) (lf 963875882702389312)) (node (node (lf 15235113123) (lf 8486367065097252634678) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849541) (lf 909808493555515400) (lf 121509793849541) (lf 121509793849541)) (lf 2039929) (lf 1117019160485757030))) (node (node (node (lf 1409392645) (lf 9150539909450900865052) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 126450951569466) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275530) (lf 6272586616372495335436) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293515)) (node (node (lf 29139004465157) (lf 1035922479140896812) (lf 29139004465157) (lf 29139004465157)) (node (lf 1414164371814629418) (lf 8265096220299510841420) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7047258211) (lf 8560226080294565445652) (lf 7047258211) (lf 7047258211)) (lf 94567328596012)) (node (node (lf 121506840682637) (lf 9150449850652492824628) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276964839618) (lf 134701583253512) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1958095) (lf 7674737355146901635140) (lf 1958095) (lf 1958095)) (lf 126453166161992)) (node (node (lf 15369412773) (lf 8412670160794827784246) (lf 15369412773) (lf 15369412773)) (node (lf 16040714443) (lf 792721498568917000) (lf 16040714443) (lf 16040714443)) (lf 16510599358) (lf 6715425576528734748700))) (node (node (node (lf 1400971) (lf 9150611967044938924060) (lf 1400971) (lf 1400971)) (node (lf 3691405347) (lf 8043735284817523802176) (lf 3691405347) (lf 3691405347)) (node (lf 14832804045) (lf 7010528436916257636364) (lf 14832804045) (lf 14832804045)) (lf 3342687)) (node (node (lf 117108525670533) (lf 8265105209906579554348) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575599) (lf 9150621000632472748108) (lf 12953575599) (lf 12953575599)) (node (lf 57731273252903) (lf 936849887898239002) (lf 57731273252903) (lf 57731273252903)) (lf 1116987274648551468)) (node (node (lf 14966579351) (lf 8265096207105371308084) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 134703329247300) (lf 40136939708425) (lf 40136939708425)) (lf 1666396739890462770) (lf 1035944471588290644)) (node (node (lf 15637733541) (lf 1008906379203444790) (lf 15637733541) (lf 15637733541)) (node (lf 5839151171) (lf 765703198936973320) (lf 5839151171) (lf 5839151171)) (lf 3211543) (lf 7527091322972686172188))) (node (node (node (lf 1433735) (lf 819749695013699628) (lf 1433735) (lf 1433735)) (node (lf 9002857884217955877012) (lf 8486511185782886891584) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070879) (lf 7305604288900155785236) (lf 14967070879) (lf 14967070879)) (lf 3391859)) (node (node (lf 1319063) (lf 1116987273641803820) (lf 1319063) (lf 1319063)) (node (lf 869299194305118368) (lf 9150621005030519259220) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273498697) (lf 7010528450110397169700) (lf 57731273498697) (lf 57731273498697)) (lf 1035927979182309430)) (node (node (lf 1008911880453079196) (lf 9150593965840568942644) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 120410416439491) (lf 792710503452475400) (lf 120410416439491) (lf 120410416439491)) (lf 2023543) (lf 119856096428122)) (node (node (lf 1342130966025822242) (lf 116553870278714) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1531270608053633044) (lf 909823886718533640) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227943) (lf 1035913683047759900)))) (node (node (node (node (lf 1204359) (lf 7896125283639350624284) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 1026938369496236090) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101255893) (lf 1071965570347876360) (lf 15101255893) (lf 15101255893)) (lf 3408193)) (node (node (lf 5570256915) (lf 7527136367765052981292) (lf 5570256915) (lf 5570256915)) (node (lf 1515703) (lf 1026938369496236104) (lf 1515703) (lf 1515703)) (node (lf 6913040483) (lf 882806691967041556) (lf 6913040483) (lf 6913040483)) (lf 954848891969896476)) (node (node (lf 18143888236565) (lf 1035926877187293236) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 8486529217773582450784) (lf 55530505183301) (lf 55530505183301)) (node (lf 876645) (lf 1044942878038360132) (lf 876645) (lf 876645)) (lf 1116998270033264704)) (node (node (lf 55528894341157) (lf 1026920777310076982) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301325) (lf 720658405899026440) (lf 121510062301325) (lf 121510062301325)) (lf 25233924200) (lf 6715389547731715719196))) (node (node (node (lf 11074117765) (lf 9150548916650155622428) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 981890277923422272) (lf 1450033) (lf 1450033)) (node (lf 999920078253867210) (lf 7453178237092054122508) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424597)) (node (node (lf 10182981046450943836164) (lf 7896125292435443646508) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559221) (lf 8265105227498765598796) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 7674566193072293806102) (lf 7047258181) (lf 7047258181)) (lf 918828891043889196)) (node (node (lf 8117288054694580748428) (lf 1026919677798449204) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276964839556) (lf 134703462531080) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040927409) (lf 136348770959432)) (node (node (lf 125905692565637) (lf 8043744286519220420662) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712209) (lf 891800691847462920) (lf 1712209) (lf 1712209)) (lf 3227907) (lf 7527082315773431414812))) (node (node (node (lf 95118293049477) (lf 810742494819418156) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 954868681233039424) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034775) (lf 882806691430170636) (lf 53332690034775) (lf 53332690034775)) (lf 3514795)) (node (node (lf 152835740327954) (lf 8265123224305089069100) (lf 152835740327954) (lf 152835740327954)) (node (lf 864796144030826654) (lf 8265123246295321624660) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 108203214755541699262988326) (lf 7305703374689027883040) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 918833289358835764)) (node (node (lf 6509830173) (lf 8265105214304626065460) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874309) (lf 1103490773510832196) (lf 57729796874309) (lf 57729796874309)) (lf 2007219) (lf 981902375571374166)) (node (node (lf 15637815461) (lf 9150611981338590085174) (lf 15637815461) (lf 15637815461)) (node (lf 14698586323) (lf 891803990382395400) (lf 14698586323) (lf 14698586323)) (lf 3326231) (lf 8264961085922410414108))) (node (node (node (lf 1695919) (lf 8043600165833586163756) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1026926275271098432) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 6493974571253223391252) (lf 1843297) (lf 1843297)) (lf 3375481)) (node (node (lf 1515669) (lf 7527091336166825705524) (lf 1515669) (lf 1515669)) (node (lf 4765294659) (lf 8486484176279750525014) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 1044936279760633894) (lf 136904835916005) (lf 136904835916005)) (lf 1116992772475125814)) (node (node (lf 6644080675) (lf 1035926877456089140) (lf 6644080675) (lf 6644080675)) (node (lf 1679437) (lf 909804095508938760) (lf 1679437) (lf 1679437)) (lf 7986798679) (lf 1035951068926492768)) (node (node (lf 94569476931722) (lf 136347495497786) (lf 94569476931722) (lf 94569476931722)) (node (lf 117112149942421) (lf 107764488110088) (lf 117112149942421) (lf 117112149942421)) (lf 3244331) (lf 7822284264148849655836)))) (node (node (node (node (lf 1335435) (lf 8486421093999130017820) (lf 1335435) (lf 1335435)) (node (lf 846771849111306380) (lf 1117012562409111610) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 2040023) (lf 6272559594774731063308) (lf 2040023) (lf 2040023)) (lf 3547567)) (node (node (lf 10403111059) (lf 8412580083304722071596) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 119853881704520) (lf 12953526453) (lf 12953526453)) (node (lf 7181459491) (lf 1044936278552674324) (lf 7181459491) (lf 7181459491)) (lf 1026906486276390940)) (node (node (lf 1279039888305635348) (lf 7527136372163099492404) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681079912863791333380) (lf 1035953265735155812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827437) (lf 1044943977549987910) (lf 827437) (lf 827437)) (lf 116557561364552)) (node (node (lf 12148056227) (lf 7896125297933001785398) (lf 12148056227) (lf 12148056227)) (node (lf 990904631520952460) (lf 891795194289242120) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007229) (lf 7527046286976412385308))) (node (node (node (lf 13221798021) (lf 981870487788011548) (lf 13221798021) (lf 13221798021)) (node (lf 12953460909) (lf 7822338327135587500096) (lf 12953460909) (lf 12953460909)) (node (lf 999919527894007962) (lf 828750301761896460) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359063)) (node (node (lf 14295408787) (lf 8486421102795223040044) (lf 14295408787) (lf 14295408787)) (node (lf 12685058205) (lf 981896876067078220) (lf 12685058205) (lf 12685058205)) (node (lf 128108474425541) (lf 8560172038198548529174) (lf 128108474425541) (lf 128108474425541)) (lf 981879286095626284)) (node (node (lf 8117414157133615890572) (lf 7822338320538517733428) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468229559387742274) (lf 134706147213320) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 15973810352) (lf 112159515033676)) (node (node (lf 161631833481250) (lf 963870382929657910) (lf 161631833481250) (lf 161631833481250)) (node (lf 14027448525) (lf 1071944679626637320) (lf 14027448525) (lf 14027448525)) (lf 3449251) (lf 8264952078723155656732))) (node (node (node (lf 774704907278172292) (lf 7822230229749414133804) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 8486466149786613104704) (lf 1482805) (lf 1482805)) (node (lf 123710025195679) (lf 1044936278015803404) (lf 123710025195679) (lf 123710025195679)) (lf 3359079)) (node (node (lf 14429642899) (lf 8412724198492798189612) (lf 14429642899) (lf 14429642899)) (node (lf 1441187619047604256) (lf 9150566961834990714964) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870068535266394310) (lf 936849888300892192) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1026919680415924276)) (node (node (lf 123705863954589) (lf 8265123228703135580212) (lf 123705863954589) (lf 123705863954589)) (node (lf 12101532530700077023300) (lf 1103509466014089296) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1859795) (lf 1035945571368353878)) (node (node (lf 1044936280432230564) (lf 954868679756480570) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14430134467) (lf 101166478606344) (lf 14430134467) (lf 14430134467)) (lf 3440925) (lf 9150404801462079504412))) (node (node (node (lf 401421) (lf 819749697295401004) (lf 401421) (lf 401421)) (node (lf 135802505322647) (lf 954875276826345544) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401457250336) (lf 7305631310497920057364) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473785)) (node (node (lf 32437539397651) (lf 8264961099116549947444) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624713411) (lf 8486529212276024311894) (lf 13624713411) (lf 13624713411)) (node (lf 16712016103) (lf 909828291207708714) (lf 16712016103) (lf 16712016103)) (lf 125353654517818)) (node (node (lf 11208532131) (lf 918834384642457654) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 675621309442588680) (lf 42336231399437) (lf 42336231399437)) (lf 16712130791) (lf 1035953267681312868)) (node (node (lf 26941055131661) (lf 1008918473160097850) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 122058139484168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3506485) (lf 8412580074508629049372)))) (node (node (node (node (lf 1597603) (lf 8265096193911231774748) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 1117015860944044090) (lf 12819243183) (lf 12819243183)) (node (lf 2040033) (lf 7305577262904345001996) (lf 2040033) (lf 2040033)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 954857684640268332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581241) (lf 125351439925320) (lf 1581241) (lf 1581241)) (node (lf 15504007363) (lf 7674737328758622568468) (lf 15504007363) (lf 15504007363)) (lf 1116978478555529244)) (node (node (lf 103914654638235) (lf 8265006135112823734324) (lf 103914654638235) (lf 103914654638235)) (node (lf 125908377247941) (lf 134699569741832) (lf 125908377247941) (lf 125908377247941)) (node (lf 24562753642) (lf 1044949475108126800) (lf 24562753642) (lf 24562753642)) (lf 123154631229512)) (node (node (lf 12148121765) (lf 918834386655871030) (lf 12148121765) (lf 12148121765)) (node (lf 14966989007) (lf 101165404733448) (lf 14966989007) (lf 14966989007)) (lf 16577716415) (lf 8412490002516081475612))) (node (node (node (lf 1630343) (lf 1008892085552283676) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 8412634137495366893632) (lf 3691421747) (lf 3691421747)) (node (lf 14832853149) (lf 7674566187574735667212) (lf 14832853149) (lf 14832853149)) (lf 3440987)) (node (node (lf 14295474325) (lf 8412670155297269645356) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244535) (lf 8486529206778466173004) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099005867797004452) (lf 7305631313796454940698) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 1035922481355735084)) (node (node (lf 10671579287) (lf 8486421107193269551156) (lf 10671579287) (lf 10671579287)) (node (lf 1035945575865442438) (lf 1103489670777962516) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 974931) (lf 1008922873824018516)) (node (node (lf 15503646887) (lf 8486484158687564480566) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 101166075904008) (lf 1728595) (lf 1728595)) (lf 3178761) (lf 9150395794262824747036))) (node (node (node (lf 1302667) (lf 810742498040643628) (lf 1302667) (lf 1302667)) (node (lf 103915996881045) (lf 8412697187890150195264) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245099727) (lf 8560199054298754662412) (lf 122610245099727) (lf 122610245099727)) (lf 3285391)) (node (node (lf 118209782145171) (lf 1026915280154820652) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691323553) (lf 8486529211176512684116) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266164902) (lf 8560172043696106668064) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1116991672963498036)) (node (node (lf 12953329821) (lf 9150566944242804670516) (lf 12953329821) (lf 12953329821)) (node (lf 1486237360156401730) (lf 720652908340805640) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 2040053) (lf 1008926172627337306)) (node (node (lf 127555698294948) (lf 1026926274868150330) (lf 127555698294948) (lf 127555698294948)) (node (lf 1744981) (lf 101166881308680) (lf 1744981) (lf 1744981)) (lf 3227941) (lf 954848888547131420))) (node (node (node (lf 663561) (lf 954857684640153644) (lf 663561) (lf 663561)) (node (lf 9076626847213796245654) (lf 112157300195400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321425) (lf 7305649324896429572116) (lf 15101321425) (lf 15101321425)) (lf 3219847)) (node (node (lf 120407194837147) (lf 864790088797077556) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 1117010363385987158) (lf 14161600707) (lf 14161600707)) (node (lf 2040041) (lf 891813893100847152) (lf 2040041) (lf 2040041)) (lf 105562176553024)) (node (node (lf 11476983971) (lf 100062672142390) (lf 11476983971) (lf 11476983971)) (node (lf 5436448781) (lf 792714901499052040) (lf 5436448781) (lf 5436448781)) (lf 2023607) (lf 1117018060974129252)) (node (node (lf 26941055082509) (lf 1117004865827602490) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248672326) (lf 936853181466918920) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3359035) (lf 918820090991411228))))))
set_option maxRecDepth 524288 in
private def p23507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9429f858c9c6b031c1fb4e33893a126c0104e318a821632717c3e507c6028418381370732052c1d7847a9c5b154c2174e2b8ac2166a714c23100e1389e294852700e1389611182d482af055c0384e238192099a710c0a90235387e15e82d49c3b08ec1744e1b84820ab270cc23705c9385e0a881189c2b180c709c6730b1938461e1842c9c1f112c1598071008604ca706c5990725382e21e84349c130bd419c4e0780620162702c13d0bd1380e2228136987b380c5d880731879380e03d807516dd117e22f8e0187aa10ba6ffc13f012e040a6fec09b020537ee13780ce813b040c083809d085d37e6251855c9bef11242cd4df58afe168a17fc30105fe15726f9c2b704c1049e1c7812700b136ce13780871b66172c0674df18cae0ca2171c2e30b3537be1ce833a9bdb116c6f5c5270b4537a61e184269bcf15442c94de584960982170c2e10b3536de2be84590b4d16c62d88db69bc7120c0b34de1888e166a6aec2b9042d1a0e10f81490bd10a060b681e70502064a19ac2ef06691a0632b832c84ef09dc13a855c8cff0ea419c467d84820a9a2e8c39d067104ae095838f00b103ee06885d101f519ae33582ce8ceb1714000466d8b6617c2335c22d0b4519a62be85a28ccb049402b46639b66172c6ea4661845a0b3a32fc4bb065918e631c85468cb70e3402d465985ea0cb232bc2fb05f215722efc57d08b2168a140c5df0bdd09e613c85550501134601f84d08c9f19d433446218cea196230bc6750c41175634085d48b5f19b42d745df8cda177a2d5c67d0b55185630b86148c0f185c30345f98c2e17e22edc6170bb51936327864c8c83193c32046398c9e18e2319c64f0c65176632785d88cab198c32d46238cc6188a323c6630ca916ce34185b28c8b1a0c32b460b8c16191a314c6450cc10f2e32f83ca8b5b19fc2d645478cd6151a2d9c6650a8d0f2e31483ca800316cc00045af8b5e00022d6c5ad000116ae2d580009a6b08940f8405b8086016a25fc561097d09962b2826484cf1594133436980920da21b5c04906d5070601e81c083e3011c0f841eb808e07aa0f4c04703d10cee01f833a81c700ec07140598086016202bc04300ad0176021805c8987158426144c18ac213021fbc56307ed098e2b2826284d3159413442618aca09822c9c55f0b2504160228104820701140814109808a042219ec03f06790cfe01f833e867300fc19c4c7985fa3572097c03d1a6904b609785990259308663c8111021e308263ccc3d022631e26abc4831aad0d0601f83408bd7166417245b5800216d42f54ddf89ea14da6eec0d5013d350e0238d429bb70e7c29c45e9873e01c22e2c65f0b8916fe2f485be9bb308cc03846258cfe18921b6c04906d9148626485208ccf1a0433385468ba317242e841ef82f207ba30fc60b0c3d05fe023817e9baf088c16c41ef808e08140f74dd58116033a6e9c3c5089e10a2300c6810c01088e339861082ff05fc11181f08b6b19142da45b98b7218ca6e8cd6508e918f6340863c9b1717242f745ff9b1617fa339c6750ce518b6340862c9b9f090412d4dcd844e14da6e5c28f04f516f616985bd0bfd37266d082589b8f090412c4dc58bf2185c33d8d3a9b8708f41724dc18bf2185c33d858c9b7f0aa42ff86830cde162a6dec3a100e11976120825903060aa22f3c6830bfd16c62f385b10cba14726ddcda10b15368e12085ed9b46162a2f2c1711b6e079c2f2867f0bd936e60b182ec9b6f05c40dc461b85e60ff419b45c98cda17222f1c67d0bc517a633e861a820f011408345cb8b96197c2f445c38cfe170a6dac23d05d907b602381ec9ab701246ad41ed844a07b2085c045021536ce0b881b68217025c0854d85808a042a2fec5230b4916ee2dd85fc830736142ff41818302060c2ae4db187ca36be319858d0b7316e433c4dad847a14ea6d5c0db04fd36a62b484e90b11369e07c81169b4b18cc12085b90bee096a6bccd790bfd368e12d8da18ce217ce34085f29b3f19c42c64d978aca365a2dbc6730b6e18441694d9d845e0b4a6cdc3c107c936662b7833307fd365e12582629b2b028412d4d938abe13fc2c94d918a8a096a6c7c17b004118360a884748b7b16f43064d8d878610a26c5c5bd0c1a0b522fdc6830bf53626239862d0d0219226c3c15105a917d62fa82d50b6e18426c2c6830be1360e11f825a9b0310f42cd46698cd2151a317c6750c5d18ee31d86830ba535fe2ba85a49afb18ac6bdc6830c7535e6341866e9aef0ffc31586378d0618da6bacd6f0ab935ce2eb8d718cea17d211ac23500e135be00d801d0945351e2a58d469adb0acc2cd4d6b888e0c7c1c94d698b12359e2398d658ce619d432544bd8ac212f26b1c3c107c53586003801d0651102e1d48147081611b26afc2b10b35134e32f85ca89a30cec26884d30ab905f60318069004105ee0bd817d0ab9357601f83a30671356e1d2836c9ab314d429d8221075a01c26abc39f027a11b26aac4430731354e03281669aa315940d384c29a9f0e7401f82f5067535360d8819d0041352e22582b90b3535262a68d4785663516225859a9a87089c0f641e982fe07a2329c6810ca535062a68d3f8886166a69ec56b0b1934ee2b6858c9a730f441e980209a6f091415f82a69a6b05fc11181c09a67113c1e284269a630ec4697c33306ad) (q (ReplayFast.packedGroup 6 0x31bc03a8c18987b00f403e8c80982f305c03e8c8c982f30f4264806700220bcc28e850b03d601cc60b46bf876601a4033803f007a004435f8c951922320c1de8347069a0dbc6478c97070214b46498c9905e6132428e850b03e2321235fc0ed0d7e334a790cd670b1d334e77a842107e6334a684cd0906a60d1c68b4d099a120d346874cd399a600fc1a38ee09e3f3454691c3471a191afe1d984131e361afc677c07b19ad197e00980030cbd1afe1a68347007a004c0018cd3065a160427d81db19de07740d185311a46132435f4cd380f6334a78ec12900ad3c6e01f8ee180f6335265fc0651dc131fe0e88c7e985b30b465f8113187530b608a810f18593c6627d832a9e2f0f342238e4c8b0313b42c08ef29df301541cc47838af63be2280c5010a391afe3c185130d7d3c56032800f1b091b7627d832c8d8f1b1c36e818f0efd3c4e2f982589d8b3b142c74b9d96ba2dec5ac811116f12d765ae8b5f02262e725aec115021e2d72788cf0117e13c3e01f8bf106922fe2786c03f171a0d245c24f0b807e2ed41a48bae9e130a8c77f4f0787823662782c71501521a32781c03f1e060d2c1a88c9a9e0700fc5c2834317053c061a583511a113bfe2ba85929dfb01a46c083bc9cd70ae47354efb8be6096a77cc03f007a148c26f4d45856e351277bc43f0b3536266c483e29deb0a8c67b4ef3807e00f4778c49909b918e62b786391b313bbe01e803b058a09e20c4c5570ab606220dcc16b03713bb60be833a9dd70eac19d4ee98afe1692313c5af0bde079a28ec3610a3a18a43134ee787ae0876182855c83d3087410381e888bf10f41b1845e9dcb022c08780fa8b63132428585b09dc738942c74ee18242397276fc2b90266380c0488d849dbb055c76944a98be217e42d9867b0952162231dc4290c76046276dc5230af6168a76cc5690b113b5e2c2855c9dab036c2c28ece9d5f14fc2a08eae9da711142454e73851239ca768c57f058a169a767c3d5085e39642064ecd849e02ec1334d198572015410a4d119a222fec1a38d189d9715dc2c94ec79d8e0032764c043008e06b410b4ec78086011c11b819f04253aee0cf82689a0733e462b81f71a0500360068ebb0d4d3ae60f1878a9d6b144c364400d801a1dcc74bce0f0d9117f62bd85fc9c1f144c3c54d938a2e1e0267bc5751b2531b60248045087e10ca3b9c5750d6b0a7c6c946b3888631b22a3c16505d900363598513001a1dcc359854718da3ae22a3c6b3001a151c22186a28a8f144c3b942038a8e18cc1f1400d8d66080c754800d0296012402186b50c9a11ec1d785191d6a31c62258394801b018c030805f001a011470786a38a323ad2101c2030d66145c02480430a32144c75a877d0e96111c18f839684071acc14f82030a26145c3be42038d6a18cc1ef810d0086005400286a304ae02a406683e50a7e163460d82030ce11a8e27d85610a321a8c75a823d055e35442cd838b0a751ad633c8d3b1d2d1ace14f86a50d6a1aca35bc1a7097d1ace35982450ada1ada631cc7118c6044460d4c33887230ca35bc049008e16343388ebf0d621adc33386c50a0a141c67b46b7809201141df83c31c161ada35ac6b50d493b1633885f31b9d1ad67628043008a1ad434282b3017e04d235ace9b0d6e03e469d86710c7a106c20986b91ba61ad2762c4471d873afc3584ec19b82096a75fc5110d893af60d182129d6f0acc02180451d6d3aee28986fa9b8b371412d4eb98a321cda626c1fb03ea3132675c6710be6371a621cc4303ee33aa636c04900860eec1ca4c338092011422a8432984f011c6138c330222044c6364c33984e010c0238c17021e30ca75bc44502c604ca75ac5130e6d3ace1e183e49d370124022843b1d353ac62fb86331b353abe1f28ead84b63aae2fc86349d3b010c02382149d370f3c21a4cb9856a3a6a630c2b11d39309e0218047008a309c65c811518c13aa6289869c9d3b010c0238e9c9d4f1d9c752c5130d6d3a8e02480451d430f5423084368d471a8c28986da9d3f1e1428986c09d3b08dc10a4e9b833e085a74cc2bd0b4d16ee2b682730b1a16ec33d4e978a261baa073c043008a0394073812c986304540878c309cd30ac47344c1d821e044460e4e958afa169a749c03100b5080e2f9820304b93a460c281870ab93a3e2278e8d8c7a192423a4e8b80b60ae402c4e8982d616aa743c36906da10f472f4e8580ee02045af4e83827601c2740c13d00e11cd61d5833e8e233a0438883110e693a06189830d0e4139fe7128d3a89ab0eac2d1430188060c042d184d5067539f610f82ce8a3f142c28f4e7b887e04d273cc60f05a939de01b80209ceb04fc04b80e29cb30e8c72c4e7384960adc1314e71828208941674e6f88e61924325862d0ce60fa41f283450a7e1622736cd710c2139ae2258055026d39a611b82ec9ccf02f41314e65833e0982731c0c5052e098a730c4410b35397e1ea84309cbb02440814e5b860e0f8a72cc2fd06750cbe02a8218864f0c9c005832e9caf15642604e558c5a0f8a729c3cf07ed39460d682669c9f0a5c1344e4d863e0fda725c0db1c9316142064e47847a14da17cc557097e12f401b82f90651391612582649c870abc1314e41863e130271fc6031ae2373a71ec58501b609f271dc44d086138e624e80209c6f1924325862d0ce6) (ReplayFast.packedGroup 6 0x2fbc5d4834309122fd21c5c38706be00fc2128b2b17022fc45f7834317ea121403a8b690b361cc409482b5071510961c3803f084a2dde0778b84967f03bc30e46dd8692300a212c35f070e109230ecf0317111096212834508091096212861b81de2e32212c08103a603bc5bf440581de2e0a1c5c00f0006106c0664387870e01ec1c5803f01e203bc63b438b870e00fc64880ed19a90e1e1a5834706be00fc1c38f1f1a1214cc03e8cfc870f0d7c1a3834d01de32740e98c3c86bf01a4009800307160d7c19483f3070e10941a5834d080a329a212c01300060ca41f980691e1a2e24202c41b07790e1e00980031e320d7e1c380ef07161b741af8405084a0d341dd8ca6880b1b741af8405084b0eec5c44405870e1b740e98073080a0e34645440580fa30621afc6dd080a0e2c1c384df060e0d7c1a68c8106be308c653435f86de00f401d8b8916ee2df41c0838d170e2d641798b3f171a131c30d861d0c4a0d7c21184251e2a2de259fc53300ee2dfa36ec38b0696323c1c3438b807e0e2c36e8c9f007e01fc5c2473b82d606da36ec0ef070d11c60f18d3688a316e42c7438b8716004c00183bb0c2d0e2e1c3803f00d20ef4077838d183e00fc0398b84870f137c1838405007e004c001838707161144194832d070211c464886dd007e344c226803d198a10cc212873b09f6076c0c581a707d21b443aec6350bf20972238c38b08a20e1c20284711702004c001832907022fcc1b784df0eba2fe432f853319122efa3aec2f300762e4c01e8bcb098e186c30e862506be10945cf86dd997e166a238c38b0026000c2288329071a0d34238860b80e6315a238c01300061b74228c38b007e0fcc5c08c91069a325c299807d190d0e2e1c58c9517ea03b4677438b880a0e2c1c3834b170203b45d4847100762e4c1fe84df0b3632fc5cf808b01a2173c3058450871700fc64880ed007e3b845f84387880a00fc009800307e20ca4221838b087a0e1c78a8c7d167e324468a8d13198a1094076875d08e2335263ec01300060fc4194843d1e2a0e1c1c5844317ea2e045f98b9f084a03b43ae847117512cfe009800307e20ca421e8f15070e112c1c58599080a113401f803b001e0d2c1a68c951966346c6638d1f019a0ff4212865f04c21d3c3bac55b0aaa10323a1c44306511cfe0018b3e8e63000c78e46bf9b76360a26fc0130006158c2b0832c880b101426f873f0d7e11fc39846bf8e7e137c35f873181de2fda35fc4df080a1cfc24086bf01de020c5d446bf89be1cfc35f47118e221cc418787428e7f101426f873f08fe120403d877498df37046e74775807e03bc3a9ccd70696335239fc07b01de03b466c4405880a3bd43ba8c6f18fa1db419984e90ad21d4c2c486710c5a31fc1a384130e7d31fe2028c7d0eda3bd43ba84e909be31fc0778bf898ff137c07784051dea1dd463e876d09d215a42c486710c5a31bc26f803d179613245fd852d17ea0d0c5f783f30e7f0fa439f4c7d89be101463784f518fe3bd463e80ef19072fe41a28bee98fb1dd407783f317f231f42104c7f9dea00fc009800309ea03bc68483f3084216041964c7d89d2324a637c4df007e03bc0768f1b17e11dae33885f31b05137e26f803f170a1dac03f8c9e8ed700fc26f8ca108fe1daa60bc38d167f3a2c2cd476b880a137c59f84e3075e01a41de84fb09ea1dac3b68ef50eea15a42c486770cde188c31b8357060e0c4439f844707ee0efc1e68d990ea52cfe01f8ca1194611fc77a877509d21e0c3b644df80d2137c1a58347069a2cfc6538c9d195211fc63f4b3f89be0d1c2028c7d18de2cfc01e852d182e326464184c909ea1db2637c34b18de3252645c07d191531f626f834b18fa11fc240807b18f531f6652848900f631f230bc41b0651137e77a84df007a2df420284150eea185c5c684c7192713ac3b685810ed5185e5c086171712323e078808316f5185e609861682eb05d40b985b2971716242d9866e89bf2e0426f861781e22dea26fcb8b0c2e137a3b8c57b09c1185e23f86168e8f16e42c444df971601a40328ef508da10841e7843b07ee137c30bc083171112de25b876b0a1e1dc226fc0690e8e0ef2202c06900ca11bc1d984df1dea185c5c48b8117160ef40788b7b080a10842368447079e0fdc3a3c38d00ea2d62202c03d16fa2e2c01f8b8517123bd40098003082610146098b8d068a131c5c1832d1de61d1a609c53301022dfa30bc46f09be00fc30b80ef17e1300e1a28c02980f304c1a28c068c2f3bd41d984df007a03bc5fa8bcb191e2fe4296861717f5323e26f83b3007a2f2c77a801300060d142638bef07e6108419685810e8f1e1c7378746991b126425f477789d213ac3bb4c89831600f40ea4c858aca351230bc4c909ea185a35fc0ef17e9137e26f80ef0d7d185e790878689bf0ecc034861709be0d1c1a68ca7193a31fe1de8c23871a01cc611477f8be6097226fc617076601a401f8c9f19460ef41a98c9b071a01cc60f44db89be154426d46178d7e0ecc77a8c8518fe138c79084fb0efe11cc325861709660d5a63fc03f18fd321635f83b3068e2cfc640cc1718df01f40e98c8a967f004c00185630ac20cb459f4c1780d20ef42968c170a6630f603e8c88982f0dbc2998381071a0e2c2cd8c3d18de03c460b4c6f80ca0ae4158816700fa))) (q (ReplayFast.packedGroup 6 0x5d41038385010201d45b3420780d2004c1b4417580062c845d381751d0a0e14745417580d2081c1de83830b3500ae09581250372009c07880eb02ea09bc179802b175a02045f1402b810e00f4015834505b62e945da8bab1bf6171c2d6816b03a22e8a16dc3450056021c01e808117c22f245f58dfb0b8e16b40b581d1177905d609281b9004e03c40ba826f976202045f34175804e05d416d828f05e105d609582f3004e049410481b901e203ac034826f05be0ef41cb82ef089610f4223802b068a3c545ae868f07c20c4434a83591dea04940758087007a108434f83f90b02163c06886990cde171c2b485ad00ea05d45b143599d0a2e9a16fc48508360b7c2cd42ef975a01d45b542df8ac22cb41cb871084df0b7c137820685bf01a41de838f0b3609be590808116510826095812503720e2c01380f1010218720dcc125004e04ac07581b903a610920dcc1d30a62301c01e803f09b60a8c043803d0472073414c84c304122f4c6028bc509920bbc015816b0b6a06e2104c3450eee1b1c5e04125804e03c40958347069a049403d8209039e337c03e81d31999082603d812b004e08241a680f103a601cc620420980f6009c078807300fa30d2102c0690026000c30b83bc839f137c104412582560494013412787be1082092c34b01e201f4092834b069a074c03d8ce4824b01ec668402781d6049c0138bf51e1e02145ef812506b2049c075803b1726021c0138bf502560d0c5f781cf07fa02145ef82050b8e170c3988f0f007a2f2c137865f177e05ac2d682f317e60e2403c8b6884df00ec5c98087007a2f2c03283df015e043420d816705be104c13c8bed04de1b8a1acc12701d600ec5c98087004e2fd4095834317de02145ef82050b8e170c3988f0f1656004c001832906560f7c1f884bb05c62efc01480af021a106c6a941cf8e62049c095802717ea0d0c5f78f0f007a2f2c01f803b17ee12041d981cf0dca09e42d0859f17f609fc264855909c21db20e7cbf700762e4c01e8bcb007e09bc0e78bec840b1cc4093812b004e2fd41a18bef1e1e03ac01d8b93010e00f45e5803f1bf62fb42c88bf709020ecc0e7c5a10b3e2fec264876d096e1382092c029039e2efa013c127004e04942e686290256320c01e8bcb007e14b42908d10824b01a43988489077a049c398803d179600ec5c980eb010e37ec5f68b2b024a08145b44125871e12242cd812505ba354a102c12b024e009c64185330989009e075803b024e2e4c0438b2b025608245b480270cca0e045f982f3040a171c1ac4205807a2f2c03380110b5a10140b58bd7177e07ac10284c580ee2f7a1acc12701d600ec5c98b2b04122da4332812b070201d45d484c5010e03441fc83fd17ee3bd46ab8421079e382c1ac8efc8e7f1724068466580d20ef4262c4890e6108260348003071a0ef474582090b35049e0958069007e0d2c1a6807300f6049c6848d1f18ae336c1c684890779049e03d807d00e604ac1a58347098a340467e8c4b024e332a262c53300f601cc095834b007e000c78f8b4b18aa1d4c1c8859b041a19921c8c01300060e44262473181d60284376c03b01e516461fe80d0825700fc09586ed0b223c046848d150a6601f467f4591807e1bb409585910e6201fc68a4731807e049c0398c50824f137c0018127182d1bb6078859086a31bb41a883531a591bb669383551a511646095803f0b2233543988ccf0e7e1e1c10686ed0e8600fc5a1806906aa338410383bc8ddb00fc3764787807e000c02d86ed8dda1d0e0e98ce28e7f00fc0398c3a8e6301f409546ed86aa0d4c670838d19b9164603d812a898b0fc41944387887a0e52178c06700ca0b3a103c4850b3504ae01f8003165e2fc40788baf0256020c605848500ea2db42cd83bb1d1504ae01f803b172e03ac5f8812b01e22ebc04380d10b8e081c0418c0a840f00fc5d78069077a1314103802700562db41c68c00840f00fc01d8b97010e00f45e7807516da0e346008385040e30245ed82f10809081e0018057007e081c1c344c5807e00ec5cb8baf010e00f45e780a100ce0044735807516da0e341c28c01181200ac178840503d62f6a202c1710b590d66032800f023e040a104c013000611043a1412b807e2fc410480f1007e04ac6054209841200fc5978489175e12141dd873f00ea2db2104c3f9007e2fc4597806904120ebc1de840509c616441ac84210c46111c33b859b0b1e0a3c01e803f179e00ec5cb806700ca1bb41378bfd05b60b3a202c20900d20ef401f80eb17e20fe401e8bcf014230341518421088e1e0c2028c0f098a1e1c3bb831f0c3712f42d8c55707ed101601f8bf101e22ebc1048531070f02045f2435f8a5a168a104c03f18162fc4078812b81062eba075c03f06be0e1c59f80eb16ee101409583450c3504ae07880ef18262dea075c06901d62cfc1de838706be00fc01e800316562e045f88bcb190614b42998d1117be01dc5b4812b070a166c5f987310b6208245eb4b3f870e0d7c01f8b3f17e22fbc1a18bf4967f0d7c1c38b3e8c3b00fc5d68bb306862eba212c03f084a3004605834f1819109636e8c05068630421c5cbe306862fa2075c38706be00fc1c584250c3a2ebc0758b848c3b18745c180eb1759187630e848901de2dea30ec3430c3a03ac5d9442587160e1c1af803f17e2) (q (ReplayFast.packedGroup 6 0x13c426c4ab791a6146455b4d29877e151469448b38a2614444594d4589ba13641d583389a5336541fb4d2797360972688c02d00ad342655e851911b5340628b889a99ff0ec4239422382a2088a67ec0a11b0533be24e8199097d2cfe2c6818b167d2d7624c8b5c99cb124c663499b8a22266a0e7c583039d338e5f2836c99c3144c4624c8b845e322a66ecc030fed2bc61e08af099b32c2428a8ab699af0c441f14cd3847e199c6cf4cd18a262352667c5490a96135a665cead07d1331e19984e9198e1632322c6450cdd331e33b86550995327e2878c9e998b08fc2b885b2997f145c42f497192da139c4b84cb78a262242659c4c3097e0c8c71c4cb1857a367245fc8bf1962145c5704cb18a2622fe45f850f118532be27d853a8f2b1e54289880a995325cc2898860994f160c13f4ca5891a062c25f4b6987822da46c14bff8932160c5ff479f8f3e32862878ca08f3f1e7c4224ca38a2e239a0c7c18f175b2eb469d4ca18a2e1e8a64fc513112d3276287879f8a261e7a64dc04b0239326611e8538992f0eec2454c958a262382649cc031923320c647c85f0a2e25aa645c14b05b132261dd8534990f15e427f82918522164a641c50f0a26216a640c5750b45215e42b8513129531fe2718e4698fb14443cb4c51831e0c0e11f8258843b0c0c10e4c4d8a22144c45d4c4b89f214d2621c18b0db9310627d8534987b144c2888854917308bc1d7853a916b22d461e85170a2a22e261ec8df0a322b0261dc519103130d62a98430984b239c28c8ac8916b144428785131169308e42f85191281306619484c0982f00bc02c4be9847e2fa2609c511146d303e288850f155130261178210980f139476c4c0381522daa5ffc1bf09b92dae7578b6a976308e45d84bfb97ee2c4428a8abc97ef14442878ab897832f044224bcf979e29ba5f9c5110a1e2b0a5f6c5110a1e28fa3d7c5110f5d2fae0548eaf17492fa60c5825897cf0da45f2c30505ee2f8e27d84bc8dbb126436e4be187360da25efc57f0b4d2f7649e851112d52f4e6c883e697a314545554bcf8a2a290a5e4c2390a752f1628a8ac89783145440c4bbf8626358a5d9cbb312d62ede28a8940976b143c288881497671444287893c9763068c1084aed87860f045764baf87862dda5d6c23f1b912eae2be855c974f0a7c0eb4ba5967e16325d1c0b900412e6e6d0858e97330db41db8398972f11d46b28588972b05447464b93888e0c8471a4b9182a22e3e15f8e7e8e5b004c39646ff80261bfa394c0130e512e3607a8e1a97170f0c5c4c05505722e1e5bd858e97072e0c5744b859bae16325c1c50f15c52e062878b0a96ff08e410c453d8a7a16225bec30506d92dee22586710cf218b43268e2e96f30f0c1208b77892615a45c54b7586da2dce18282f709792dc62d3857f11f919b60c38179097d041611f866d1b05025e09f809702092dbe0c584c096d71634262c6710be618b42624b699d560f925afcdc90b1d2d7627884bc96b73b9c1b6475d8eba0f925a1c4fd0b712cfe3bf86708f0f0f642ae47779cda0b62111c2d90446162a371c3c10dc51db62878a4a8ed7143c53247538a92166a3a1c50f12c11a7e1e0869e8e63386c0c18dc68e23090424985b28dcb0c446b146e381521a7a36ec4f1097d1b1e31986791b511a7e2b58db08d331dac69d4695864606bc260468f827201c2332c23b0a71197e2748b0e8c3b0a3413c461780261b322dcc1a3098516de0d184be8b5b02a42d645b580261a322d6c75d07d1164600987148b03054408b45218a1e293a28ec4fb097d140609c816689ef2b642878ada89c32584287896489bf13ec26144c59b220f9225dc96d0a1e25ca25bc50f124110262228ede8603102418044a1989a310a106c56b041908261d78208884b0d3436e4405843e3a0a1f0c2b71ccd0e462258ef8871f0abc731413d827a378a1c5c2b51d910e1628c8ebe870702f473943598752100c70442f18b7234f2177c1631da50b8627b8efe85bf0b1477442db8afa169214ec4611cbd09be01980cc841b0f04200420986960d42103c92f150e02a44034205879e10c20e7c55d0cae06e6250802082ef0bd42e8412b9bea0b3a092c29d0b2503ae0bb81c0804f00c402b40138026009c095803b01e203ac1a38345171e2e6c0e98081172103ae01380f10076004c09580eb171e2e540418b99039e01d45ad40eb81e200ec1a580eb069a00ec07881b9039e01ec09241b9807632dc0e9807d196104960398c2481d701ec6574069888e0fda032c3c307c500ae1e18e54802704ac0758027024a00ac009806501e2020c03441758b6e163a034cf0b03a60822032c0f100ca0b6c03280f1040a0dbc03481d30a6205d403a8bb1176a2edc17984c70a0105d601e8075174901a6025807506b101960788065039e2dbc5af820705e608141b7803d039e2d8c033801103a62dcc29884c716ea147428581f116c901960788bb316e202045f48391007a2f4426f806700ca00442cd82e1041a0a3c0f582cf17ba36cc5ff401380d2004c1b4802b02ea049401380f1071206e4137807905b701d45d9426f824a009c0958b710692074c5b941b9805605d4092802701e206e45d98209810a2e9a0dcc02b071205d4092807501062dc20bac381040900ae0928027037208240ba802a840f02045b3417581e2) (ReplayFast.packedGroup 6 0x30e260fcc2b022a32f2379cc37183d1b2e37980a90d9530de63b811118cd30a661b810f18513f060898cba81a3022c0684fbf856604ca626c39b18993ef612282a89f77050c0814fb9803e007412a86568747126427784be85fb0e8c17e83409e670ac411b82108b9317242d783c71e653ede158829f1b853ed621c8455086109a6062826885e30bc46b14fb38a46135a7d8c15f05663b7a6f3cdc710f91abe15186af11750a8e15184e31dfd354614d81a71bce12fa358c559097d1abe3578d5085f70a6417d46af89c61abc3588d729f5f3ca401080b504c5354645b84e911390bee0d38cef1aa212fc13282fb006a02d40104fad8c920b647d5c8b908f519f60f0867c8587056416182ea9f5308f427d8536850b0a146cb4e1d856238727d3c4611e4d04e609c810285bb0b742cd4f9b9f36183a102c43b04093e966d784749f470acc2b18df69d633ac46e74fa1857a36ba7cfc44d08e937466e88d3c9f3b15ac63744798cf6185433c864d02a611e404282d89f3718047c94f9981f2374a7cbc0a91b053e5621f8d6c9f27090415443ff87820ffa695c3471a553e4611b81d49f1f0f547c7471d80261c727c7c46108193e360c58d269f1700f401d827f8ab2154413f4f89848216ca7c3c43b0b3509c612282bf04e13e1611d853680b3016410c4f838b6213027c0ce9103e13c6e02a8f1a9c970adc7254f03855e3c0a787c43f1e1d1dde3bb8dce9edb10e47b64e65856a39927bfc18b03c2084a7bec5310b511ba620f86e913a93de676d85230bfa13b434185369ae73aac2fe46e98dd211fc20d8415135626444db8d730ce218b471c83bb133d3dd60548dce9b3f0ad42cd46e98dd23dd42ef89b71efa122c22a841b083e27044d589d513220f142b58f791b3d3df67ba85df136e10e44e083c5088226ac4c88f790ce2107c23e8d7313a93dee01a83289eeb3dd420f89d49eeb3dd46db89b7083626ac4c883c11ef219c42918da913a13de6374862d0c7a3de4245844d08aa27040328427060e0c341ad8393133d3de622183e3061a267a7bbc45d09153dd637485a1091611042218991083e10544d5899f13aa26dc1868d630c6619e46b9cda91db62742375cd731b9d1ba62408f750dd61ba42d185a71bd63a0e1168e829eeb3dd42ba89d502ca26242b3814b170a08bc7bb85a9090614e27bbc6eb0dd2056c7134f758aea27540b289890af627440a582bd1ee93896712858a9eeb38946d489909ee714a42d44f7186c610ba110c2211d013dbe16482c700e13db622a848a8d6f126435b4f6b857201540d18b7e9ed3010c02483969ecf011402484349cb339646f783929ecb09f40e282828f0f3c8c3c34f63863e12f27b0c3231bf53d7e2c181bf1a893d7624d831d09793d6e0f1867c9eb3130c25f849b06513d5e1928dfa9eab04b473a80f29e7f339c79f4f5384f2070c25f8f518ab2154413e4f4f81e2076a701c2b302c6380a015c671005622b27a6c58309b93d2e5d686e09e9312740cd84be8a4b05fc29284d88cdb19b40f845258a4a07c27a3c1391b093d1609d812c9833127460c4f4381ae027a1ebc58507ad3d0610b8219046207c279fc89b111f14444474f3d875e34ba79dc1f505a53ce618e83d107ed33ce28c851313f9339e28c8513148512862508cf3188e07fc6734f0f82023c3a76bc3d51dad3cde01b84bc9e6b05046c24c198012007c60c4f33810e03422fac5f504b13cc61e182029e5f0eec02d4f1984963b5a0bec43f07ba04040be8ef39c8e10d20bec43f1e3210c41b4810102f92bc67798af115ad3cb607f84309e4b14ec79285369e570d241aa8bf08f0f16143c34f29849a093c0104f2384a23c8a32dc0310cb53c9e1ea8f189e4b0e841de4f2384a60082790c39f07793c7e1d8847a82ab3b34133824d004103f607f8155026102ce07e80b302aa04b21ecc58507b2094c2ae4f1d888a166a6d5c5851b5531c602a8c709c9702f413440e19c96108204ac0e11c91024e04980950ab93c6e22583969e3310fc2174f15848208fc4bd4f0f87ba10c2786c3db06d13c2e17a833c9e070a546da4491892212a2540cee104c10c4e189831115013bf622d85a89df3389c2d14ef387860f1456641b9893e06e2254c56d09513b9e18c83f69dc3065c0d280209dbf0a7c6da46198b0a1862764c3c30926334a75fc51314dd3ab6470851316353aae2918edb0a6e1a0c29a4e8d8a2e143c47344a9847e16cc10184a90cde0964258858899a715b46694e639cc617c2742c23f0ae6193a739c31100c939be14d8efe9cdb113c23a4e6785b611b42d443d787ae1572429c8530a2624ca731cd7b0851395618384c29c8f0e941b44e39861a358a71ac3af089a11ca30cc28f1b550c5e2d58619062d38be2148daf889a169a6b3c51b0a71308e2b68c229a13113476d4c3d8a2621a2611cdaf00c92ade6b3858c915b22b428c8511118522b65558513115922c661e8c22805700ac55b85110a2622c2459c8b31a1137ee27d81a9098537d618d84c09bc715b42b489a89baf112c005805106462e62668ccd11619370611f856d04e133866708ae89b672c1c1e18adc9b631ca400985130d55368605f83f69b3b011402181349b2b15b42b5898297332e641cb4d9187360db26b2c21b03d5355e18f8c4d85ee0da2612cc4d1849354e2c181bf0932)))) (q (q (ReplayFast.packedGroup 6 0x29443fe80a9124d1a1e470851511751a1621f8f2c8cbb112c1c945e18d3a1d2c05486da8b8b17142f0435986b2085a32cc0310cb1135e17b832c89430d2c1a18c04870f146c1d78c4083b705446d341158932148c2bd81db09ad018608a86f900c2138c1c384e91d3e0a6e24c85231db615ec14d84d6870f1ab4289872a870b143c28b86c483eb03240fa411580c20454275850f0e55045608a8043008e0e1c36b838504723a7410982b903161a5c37b80f90cba0af42fe84a0870f1b3c1c2c6bd0a261df20fac2b70892367208ac1150d9e0e1403081f50d6e07d408a80610e3613a43548764822b045434386850dde01140028015019a10fc021813305720e1a250c06109421c8c27487788ddf001400a81150d0a033405080610da61bbc0c5825d0bee18cc38584c716ba1d94274871a898f001400b81b306b2131a385c73d01420c1c1f446ef800a005408a8685019a137475346859d361bbc342468781da04521c3c1f50709045608a868703ea1c2c1c2805f18c2059c15c83868e1707d4024804509c610e4219848317920e121c3c043008a39ea0fac045009210f4219844d1c160f541df8e9b00c2010c00c84e30d660e1c2e8870f0e1613a438b81f50e3d1c3e2ab85531f651c2e3a481f50edd1a1e03084e30d0e1d843b3871b09d21d9424c85b71d491a1e34380608ddf01842de86b78ec21a1e275871a8d0b1ccc2888766822b04543b38043008a04b43778692822b010c022812d0d6e045434386ef0db504560218045025a045475486850df308e45eb41159d36309c08a86f90a121d2a37ccc0300c11ade0218045025a1adc08a8c270df2142436d46f98dde1be474d806118061d1237cc06109d61caa377cc270a120452373cd3b1af234da36fc2851d8d1b3e021804719711b0636986870d9e1b6c1ae81148d53069c36e41158092010c0228c210d52330408a8c2e8d6f1a5c287869c8d5301240218045184231a22dec447063e3da226ec043008e35721acc005002e0d62263c2b91d390e1635183850d5d128603084eb09ca1c9a1acc23903650d460248043072901861a8806100c6006476d833a86a30d440308019000a005c00a8eec86a301847ed829b86b22d720fac04900860e547b483af060e36220edc0630032148c2ef8338827b1ce4288878a80c304f40308c87050e092c7328e9680c304f414d829900c204f40fa80170382138c0ed81a7033e128214dc4e31cdd07d609e84e303ea0a6c76541f5827a07d4021804709c61bf41a886ef0a46136c26384dd001a1b245ea870f057e1e2c0f18073188d13760218047033e39940e48212898f15542ac84d686a30a1c1258e650d6e128209ec13d0546138c1a8823917ae1e04263878909ce1cba263c1bf051e07721a8c2a306a21b22250cd930d910d461518e0e827b0a8c7e8870f027a1bf437782390d923ae411785bc827b0a8c7e884e306a214ec2cc86df0dde1c3c030805f0092010c00a8005008e011437e82cf057e128410982b903161a8432e80f90ed23a6c219874d019a04f40548c1d18e5128615f86df0d9212840c583030f1617c40f185e71a6d0d461518fd10e1e1bbc36f806100be3a7436486fd059e0afc250818b060617c43c585e71eb507ee271834d06a107d60fd8c871fb61b045eb86a903f6011c3c587890d9207d437e81e3051e131a0facfdb0d822f5c364878b0dfa078c0fa81c509b91b060fd8c8704723a5a263cced098e33d2354c1fb1fb6138c5ff41fb9fb6138c5e681fb0dba070c5b041fb979a01840218047002e07045b28fd117aa2d9c0e686c116c61b9c37c81fb0d4a1a9c5d086a88df32f0c2638bb88dcf2f6c2638bc68d832f5402386f90dce1c2c3c286c103c60afc5ec4b6780c2005c0e084e31dfe1e245e584c717e12d9611c8bcc8de730b43794b6396da131c5b14b618af63bc20fac043008e2d945de8b6103ea2d9a5dec1f703f62ef25e6ceb51fb52e865d082bf098e2f325d0c047008a2f6c5fe8ba09d7b076464681c09d6b138c7848eb48943010c02384a09d6b1e2c75a8bd78086011c75e4bd580c2017c00682ce97770fcc19644dd808e2f5a13dc583037e13742ac827a96cb2d945dd81ff17a92ff61528bfc9fb70a8c3c5850f0f0110de1ea843684ab007c00e82549fb306fc11c84f5051e075a7ebc19f1c953f5622482b31c5516c6223831f0b6239027ddc01d07b6382c7dd842e9fa70d8c229842e833712740cd8e4096af0ad40cf82108cd311843344653966a194c5ab4fd198c200327e7c55f0ac63c4e0b284208ca70d2c5aa41738ca63c4c2a184b482d705ac0b982589b7715b46dd8302950b2a1405488048b7f16fc0204fcd871a381a76fc1651dbd3f2e71385de9c4b15b47124fc988d237aa32cc5610ac619627e3c5290a6d3f16288884a9f8708cc0de81dc9aef09040f182ac989713e46258d770a6d302615f8d3705a607846044df78ac60ae46fb4fc181423b127bcc2b1058a38623c3c787004115e629184ed1ef214d2110c3ad04410a462bc82909f0f15f423585a6839f3c8c0e74de585860b147138ee89aff158c7c34d7799021a0c6bf4d698ad6113c6b44c379ac60f046bb4c29986e3f046144cbd88920fda633c2871bc930de08a8c28873b089c0f8433f873a0cfa2decd37057e16f2615cf6f0b4d307e60f8113021e) (q (ReplayFast.packedGroup 6 0x13b414d411589da0452250c34909411ef61b28fba82fb006c0be453d8a7a17f20dcc54b037106ae15a81aa8f07111c773476788723f4a36dc2991fad1b661458f7885870a34161413f8afa3f22085c13f02151ab627e8d508c8f15ac663417d800e05f229ec7831d5512d62b28f1881fb10fc07e446b98f205dc1ca43898d5a0772019c0331b1d0cf60ac82ea85c700c417b838906550b5e7888d14837315442ac833c824f031c05c81b881bb049c27180dd1dea25cc171896508d6249416b89530ad634f433c864d1f562e1216bcef512e60b8c4b2812709c6037436c86db05ae113423a864b0ce616342b48c1c85af0b8c4b2857d08d6249477a8973024e138c06e8edb0b4e25bc15e85690b1a19e433d864d0c2a11ec45c82d6824f3bd44b9812712a615ac171896501ba11ac4928b97089a2444771846b124a0af415f8b70824f3bd44b98127057a03742358c14824f15f406e8ef512e60b8c4b285fd0b4e25bc2268569172d037649982e312ca049c4a580dd12d611ac49281510f7a3bd44b9853d096a2eda29ec0dd191d12d618884eb02960ae47358055014208e41f482190c6218cc0c586470cf214f425a412781ba25ac235892505c625940a887bd1bee32fa06ec2e312ca11ac4928127129605443de80bf126603744a98ef512e61b6436d857912de23f433b866f0c4618dc6108767197a0c1c18f8d3112811d9e1718965077e0f3c6cc844f12b9049e06e82e31dea049a06ecb610c7a18b4235892505c625940a887bd0db21b6c209894b16c625bc47e86790c9a15f4499876712ba0f0c0328307061a25046eb865d089a168c27d80dc8cbb11cc21383af06b619725b1c6d90db615e25b0c6d90db619c447e857912dd23f677a89730ad21632094c3c116f503762258e2b097a155c2ac812916c638cc091809f01ba389a094c44b0252048414e8b6290bf0c7c7ae84bd0aae127465e8b9317451cd627c8f088b3f19c43008fbc88d711ac4b58fa90db61b64235896b0af225bc620895312661cd4199877312e613a427d829f1a2d11ae3b989730b3e3b6c4b78c070ce2123c76888fd08d6254c2b58cbf16c22ee4488459f8db21b6c28b885f047630bc0a58e1d058e0b242cf86ee985f113417189650ee625cc2358dd112a511ae65f857d1f921b6436d8c4708d608d41588c2f02963dbc1744c478afa3f2436c86db185530be3b98973185e23f42b6857d05c625946208f850b46138c2268b96988315f47e486d90db62dfa617c2e312ca1dcc4b98ed105be1134291847512de192c3398c0697873e145e188ce96c30f044a583c516c22572616c4651bd5309e2bb8c8d038a3bc2610c6d90db6138c2748c1d9ae625ba30ec1bf0c39306e0b08ed2982b3b8c4924c05857a2f7a5ecc2bf1f7a043c73f46c787423a0a171cbd91db625bc17189411266107c20a841b12e6254c4a586c71c710b8e20f897305c62f6436c86db17ff2fc41dd815b1c4e168c2d485390afe39f2171cbd90db21b6c5ff82e305660bbc2cd83b90a9230aa5ffc6db0db22f645ff894112663b6c4b784e90ad2110421c894b12ba0c343a3806485c71b6c36c8bd917fe24cc76d896f09d20b8c3de894117b23b6c4b789330db21b6c24583b91ede36dc2d48e1d12a60cfc296885f00ba0ccc0268c5c85c712241714bff88860eec5f882e382ba3f2c7138fcf05c614e25fec5631cc12fc62218c9697b311fc5ec85350a7213ec11c8c8e97b70c7c5ae4bd98db21b6c22e8e2697af123c27384ca979b0ac470c4bcb8152045a5e4c50f1a011a1604e843288c7118c3424bc7873a084a5e1c3a10562370c7418db48b6f13ec2db4bbb806a2eea5dec50f11510b9617285a6977309143334ba188c210f476a4b7f9ede3e1c713452b8af6116c29585a285cb0b9c17282210b4922ee1d288ba96db040c0848143085d07fe17f833883ef07fc0fb8ce88cd719ac2d34133826600b40984b6780be059a5b2c1bb1b552d8e25e849b17312d861588d7e96b338cc0d684c0867b0bfc19e4155835a16640aa8b039cae099a575c4570d090dae14c8e4a829305242fe4305860a0daa4ddc1a116fd26be1e683d11ebd08ce1198fc6919f08ec29d4763856a3ca4133475f864201a23a8c2af1c9d0a261258289018209923a7c74f0ad22c0c2fe874f0ad22c0c3b1856d1376354c580856d0e9e26ec16682cb0ebe15ac575871d0ace145c4678fc91c521bba3a7c7630bbe15ac2b689af0ace16942d1845d0ea21d3c22d82cb00e12d5e15c813095df092c1448daa854b341c67c82a5199126fe15a8e5091c30ad40cf8c668ec7148c3b148bb85ee0db23b2c2c51b6d1d8e2b48b030ad215b44df856b15de11646db82cd0ec61d942b38ef8812b11ac04a478580920e94740477d8b320b9a3b7c4fb05f51d9e21f857d053a118433485a701fe3b5433043f5815236941f44155863a0c941fa81548ec310f43a6c5651b3d1d2615b8e228e67143c50e472b88923682393c18b1c8106ae0d580cb04cd1c8e0d186dc8e3f0acc174471782823d12142c2af05091c3e01f807100320cea0a2c14516b11c2e14782ea828b01ec60a80f11835038e0a280e28caf195c73b427d844e0e9c1b4801f03e1036606c827c87030e0462646f79c7e3e4a377c0711c4e376c6f546cf84722d5a35bcc2918c51ab607581de8d53) (ReplayFast.packedGroup 6 0x38d4070430985721a4c41b850f0af220ca0b7c2b906fe02a42da80ab014a028420986890482167c1e185b70b1e2d7c338818b0c0218b431e8065060e12cc3ec8309061a05bc34d842709321302213c2b9108a17f476d82bd089a0a9c284842682df163c33881f30ad2199c0b785ab103f17740c9469b92d60ae42cc87d30d36210c40b84c10aae126c24e8e5917320254029810701be00823ecc2b9056a081c260880b09322ddc40445b7857216d4209859f056a138c03086270a7a20242b484e50b1a081c33885b7091a199a313c4eb09d2018427182b90a7a1f4c42180db0b6e0a3c11c8f510a6e0b34713437f88260ae42c8837f0d22200431384eb09d220842bc88228c4f089c15c84130b3e0dfc3e4858502a61cf21bfc22712d6104c2cf815106fe268c54185850c4e1cf62c78ee30cf20af43268fa48c4f1cf427184e90a7a2b4a1bfc689044e054405180a70826167c0f980f919820af431387d9131616142d3844d19d229dc16c837f1c2d1f66271815101f213ac3ec8dc70bee17cc2ec860f0c7d1f660a880f904821f642c6853f103e183c7d6481f8c0218f415688bb08591f660a886710cf6175430a863f9c2e01dc16c462782a209042c78b5f0ce219ec0c585d50c02185470b82ad05b2012c5db422788261a2420a896b0572089c3138acf01f2207a313c41508260ae4542896b0d12090405488310786189c2c786710c5a01945af8307031612cc41d84c1107e12645bb883c8c4f13ac274883b0e4620f2113c41508260ae4542896b0d12167c31382bd044e02a43e788310b0a0f0c2d3844d085218fc6b886731b8e163c6d4818b09c61f6464b42278d12105405084130572189c15e859f103e269405380a30b0a3ba4113814b01b60a3c07946279f263304300860f191d089e0f9896b082a0ae4567881f01f2169c2268a7704820464025822705b2183c2f986010c7a189a113c22f0b4e113415c8415103e25ac56780f90b2e33b470d87310c0a062c32082130852089c1df8f8099db08bc0f082130316371c2f88d7b0856142456d4a778482175c2e98d711af6179c313cdc7085210ac15683c90a1205b431348bb8a120a021bfc22f089a0ae4400896b150603e4120804b06fe11dc32485f30c02371c7bf82ac86ff012c2cc83af06fe29dc1cc88bb072933a60a8860f0c2617543268e1700f211da660cf9b05a9325e64b84eb0bfa202264bc5fd108530767d08ee28fb716142d347d9991a20f2344c41305620ad415c87d912d610542cf87c10b0a1a2448587a9121224140a883c30fb60c1c1f186350c5a18544b7c6490c1a1134480ce1f0b4d1f6e15a82b90b0e307415a82b90d1224144b5890907861ea420a890b05621f644808cd70c6618b433c86491b521834684890e8d1325bc4b582b901521f841e1868b0d120ad42c387db192e18cc33c858f1b5213ac3f385791265325e15c82b507c6335c1838c1d8b7224ca4b7c2b90fbe0ac415a87d9082a280c0a8859f0f82036c2c389e712de13a42758a070e4624ca4b7c2b9051e161c15a8ee3057a25bc7a8850f0b6e24ca2cfcc9705620ad415c859f0fb2105466080a9183a242a660c3df12d60ae42c382b50fc21ea461183c3175a0c1c2598cd3031624cc65fc48d0981325e15c859f192e104c3ef4c9785620ad415c859f0fb210542098a03183b05441358d3b1cfe19e415e864d1f0e15f4306844d0cd51f663ec88ff0152104c4eb459f92d60ac415c8c970ada0ad42cf8c1d0fe61eac1e18bad19a616340c584ad091a19c43fb862d1cb6130260ec0a9123a03e41e182450ada1634338860117720ab428380dc8b3f10544b582b10572325c2b685990b1a19c431e859f1772104c52387ef01f210b42828a4e8b3f0efc2cf8413149d167e050856d0b1a19e432686710c02143c2888cc10b3e307407c8a4714763c5c52f4c1d9f7a0af42098a49183a11d22cfc0a10ada143c2888cc10b1a19c431e8601048a167c08782bd197d33063f787f71c9a1fb265fc2ad0a12104c523857d1973169c226842a8b3f15b465c858d021e167a65cc4130fdd325e15f8d3b1cfe19ec30a8c8f81020b4a639c1a30472130c29b8bc79e9232bc7e68bc698d30afc7124bb783c22eda631c01d0016033262ec18b1919037e2ac855701be027a626ca330a1e28d2623ce290a7525e628780dc8dd703e405486ea91d303e47318dce8f8323a43e080a912f130860548c20988306540d08020985f3acc07c862b0c66179c33c8e31055130866d28eb2983b113474a4c1596d6275a5dbc22f04252e8e30082ac947b0afc7de4a31947a0c345184b819bfa35d40814b7b8a1e2a2a5b8c31107e92db628789fc96c725843dc815112412d861dd853a92d725ac15c83d50b32165c2308669053a254c21783a71bfe0c04724496b85621664230896b05391bae3758bca8ed71dac5344b05860e16e24b9c0dd12df1fa40548a0892d715f42d381410cd5259611c81d48b7313ec2dc495d860e0fd24a9c3d508c20a742be85a7175605046fe4407880e3b3a4a5c7f70152292a203c4071bfe397a4a0c0f51c7524ce4868a050fca300c51244d58aaa153c2ad8f8088d311a426a40998132038a292c5590aaa156c7488524924b2db421a409b81360422488cb81161923f605b80c3004113b6580850f1609073e06a81ce8537))) (q (ReplayFast.packedGroup 6 0x26e11380830152053c0a8802312d6105c5e585d71ae218bc7598f75142d020e0a78151004625ac20b841315ae282c07c82b912d6008c20b82b1029e282c184828f0136105465d808302cd0c2608b89ac829f089c011841512d60ae41588599029e277452e87f514d603e42088a491eea02a41e185f10bee35ec2ec86331c2238841f3835b00960c1c1cb8a30829f25ac15882b9044e008c0a78a630fe6276c2088a470612297c5b88a2e8613053c4b582b10572008c5318411148e276c3f9822712ba2d0a154c23909f60aa429b414f882e008c158814f082629420a7c22700460ae415a82b1029e105c4f180f90ff9053e20b83df0ffa1aa475986350bb6053c5e542ab81f228f2113c41712d60ad415c80230f7e257c48980f9044e0aac31e8d8d08262532155c023056a0ac415c8415044e249c3df89670c921832113c2b505621054226802312d6257c4b3857d0b4e0af415c87bf124e05441138e7885530ae40d184fb178e16e2113c2b512260ae43df80f90c0218f415482ab0a8a089c21641839b06060c51e414d9f26160415e8b071b6638ba08dc41315b9045e15f85ff14790256423850f1095008e011809481c30184271853c80ef15f417a84690675008e4b5802301c201dc08b811b1b9e17c42f38d7b048231bc29f85670e9e03e41bf82a88237373c2fc867b0bee19340a8858f0eee11ec27188b8822f038401180771b9e17e433d85f10bce35ec08b824112d60ae42098b6b18de163c6d4881d0a7e13ac4118723084d045e20980e1004601dc04a8dcf0bee176408b896b16d6046c0ed8a828237008c07082b916d6200204ac96b05620ae407080770046104c5b58dcf0be2179c6bd8241148e1fbc08d80f90b0a025208dcdcf0bee18cc1208eb31b8a260208bc0e100ee0904011896b022e053407c811a829b105415c8804822f045c070802300ee09044b5811b8e9e3b0208bc0e1004601dc6e785f10bce090415482bd1c3635ec20a857d0b4e11342158509153901de20984150046038403b8b6b140501de07080230826045c15c8b6b00ee1f7a08bc41301c2008c1588c1480ef054403b82d9170a183c2a08efa80ef054408b858d0a82096c2fb85d900ed045e33885d500ef01dc08e40e1804610544b582b50562038408b890b11fe242408d84131209046e0a88eb31c6e183431a844d0c2a15f44804117882a25ac15a80230612255c2098947022e18ac75941178b320ad44b5841500460ac40708309123e104c08b8957128e0f0c07c8d7b1c2210a41ad844d029a19c42ea811b00960de41cb893a829b24b46d48edb12c5045e4ab8947078603e418383e70c6a176c0a681168613104c070896b056a0ac4184891d02a21b4c3688023128a38dc23d84750afa1cf41d7844d09c6169c15e813f188e39fc16688f48613038415a82b1004603e418481510646104c48c8eb31afa3632191c151089a15f42d382bd185e0c8a184cda70bae174c2ed85d90ce618bc6bd86510c263acc184832388262462184c0f905aa0b6415e82bf06461134184432388261f6c4784309845e10a423b853f075e162c271853a8583113430642278a1203720f2c2f71d0d038615c82b5082a1edc3d482b10f5603843d38153857e054c73f40e185720ad420a87b705621eac2c280e10f5a1cf415c82b509d613a43dc87230f75038615a82b90f5a0ae415a80e108261ec2070c2b9056a1054158896b0f6a008c75986330cf236a43dd872312f22d8a069c4f50a7902c65ca8d8c810704ec7c3404182a21cf2011c0e101b6105415a80830b0a25ac15c86890b3e0fe4158828f013607940a5822706120c8c07c8cab173e0b0404380d30046175c2e384d30c5e170c2e080b100820d4c0324323925613ac27489590e46256a184c58f0ce2175416080f9123a1cf44ab42c1973e01cc08c422781060ad430b841501c2161415c859f05621eac3d687b70c4e1cf20f2c0e1051e036c05080f28137026c08381411c790386041859f056a23b42cf82b5010625ac47a82b1082a0ae43d388eb11ee054420988f10afa038447c873d09d21c8c47d40e187860382053c5111279020e2098082812b3e4c15682bd09a232e2041c2b1012a0c245278689012a25ac15882b90612291c3f78083079214fc2cf8e1501f2028c05382411f260ab40f285af0c120b02041c2b1012a0ae4184859f13021614344896b148e1fbc07c84151492089c12084510c92020c30186050c8210b452787050e0614143278579064513462848a4e810703e47c982bd1b5e11cc041847488a3180431e8f9306ff3e8421443238ad22932184c2b112d60ae404a80a90fe60f0c113868904820c240c5832309c6163c338862d00ca0c1c26084990ff62ddc3fc43238986323425f83070ff212342b4820286130ac44b582b9012a02a43f983c30d1209046e385f90cf616dc2c74227812a25ac15c82b1044e0f7c054894b0fe60f0c07087ea844f104c158809502df148452540e189d6114466b409585720dfc05485b5044e25ac05086890482167c0b787cd1006189c5af818b0612025441980df8a1e20da04ac96b0572104c41b896b057220d42c786790c9a1a4c2be85b50b0e165c5bb8511077e204409f80e106360c8c19d8f23012a157408380df1c6503864b584150b32165c26184c10ab2126c5be84d10726) (q (ReplayFast.packedGroup 6 0x310234dc00311f9073e00181ce824f000c093468f80061b1a346c00317fd1a26001885e8d07000c5e14673800637620aac00302a9195e00187628c9f000c5ac464980061dba320c0030f0918ce0018edc86ff000c1bf462f8006195a313c0031d05186e00186ee8c2f000c719461180063792304c003185515e600185788c0b000c62545ff80063dba2f4c0031b790bee00182fa8baf000c7d745d38006389a2e1c0031df117060018f288b7f000c79145b780063b822dac0031965101600184048b5f000c71441578006055a2cfc0030bd1165e0018e048b23000c3414235800608d22a0c0031ab114fe0018d4c80e3000c038402180060082290c0031a71142615e82da88ef39b4325856b1c2502c677a80b0844b050408183dd1701081e22a8fb51e1a10ca058c2250162033421e8509040e118476d8406840f02c40668509040e109c3b08476840f02c40668509040e1d841f74509819a05e425044af856610fc257859a831f14540c7420795422a3c103869e880f15f420344d59c5a00ea269c0030afe169c1668ef8895f000c61984550a9a15245758ef880cf019c53e44a78ad60f0412284d3094e12bc10144d38ad60f042c486710c5a2ee42558d6289a305947b64491817a39aa201c0030d660eec22e8e291c4e14e21b1c4ff1cdd02c677a80b084f322ac2898aa48163128411280cd016205e4201836304f22a4a1b1c491101a0d8c6108934892313441e183630922143c60180dc89231b642484363852e0d8a248c80b0f5a12443e244d19542201c1b18297180624ba1b1c00318c208ec5e682c91ede389c1db8538816302c4112cb7b150d02c625083630806033426880b108ee05e66a5854904720cbc68c817903e307c41ce82250b4902c626880b104f3143c54b40b1990a143c54e880b154a28d40a880f9016211342278edb15222a8c2be8279180d13465498aa114662a6c268892f18062dac40380a108960ae402a800f047204d410a818b01ea078439844d1990a201c07c8151016211342278a8f0afa169c15e8e7f11c2263a1b1c36309430fbc213c51717790d8e06684430e9a109c1b184778a1e03744058c0315490d8e1dd8362884f0334221874d07762a8449783630813081c5b5440393d6143c4f6436380aa058460d845d08110c4e5dc84ab00c9085e02a821685db100c26d40cd819a29f40c7c50f14fd057e2878aa4819b1454033c511153d00fe001857f1dd21a0c2d1403d951a0c4c550403b88aa168a009c0031501004614f82ea801f000c02a832f0462112c735813506b60edc63883631e82006c7a3400380ce000c1508067000600ec20b800f0026107430b85910e321bc475880a11e0a057c079400f884e1ab4001c067047a019c14f872d0022000c033803d0026075401f818b001d00fe0338751034e063a008c72d0006019c01e801303aa062c062800f8d9a3bbc7a54003802200fc001806701da0abc17640038022019c0078003019a0acc228c15f05d900fe3968067007a00ec228871d01e610840a5815f00261c5434681dd09c611dc370856d0b122e5c338844d0be600fc7218f970d9911de777806688a31cb4033803d08a2004c38a868d03aa11dc0c58beb0d9911de03382af0a8d11461598db8885b03243a4855b197900fe01f803b0ee910ae21d8e5280ff0afc79d8d3680cf01fc008c28f00ce004421384fb1b62068c11c8ebc8853062c5d6442780261c842878728865f0ae419744119f4239fa207c2bf05a909e633d8615120101fe67b86ff04f21bb420780c50dda0284396859108221c7471b80bd0b6a05445d4807f08f510462c8872d0dda028400984150d3e1c62207c2790dda028467b872d0c2e103c5b58590881f1bfc30b827919ee1cb4207871d0dda004c01f803b017e104c2da871902a2374465683fd19a9103e37680a10026103c38c8f9d0de109e667b872d0dfe052c0098411007a00ec13c8f8b057a004c01f803d05aa3b8c30884e30ce63d342c685690e4910463708013171e1bc20c7c38f053e00f420e8eef0026185c39686e10e422eb40c7818b1f221aaa1c7c29f071e1d442088227049e109c77084290d76144c3bd44298a1e145c3614427853e089c1c7855b0f0622d2172cf6f05c908261048c111a5634b2208c2af018a1b7a1f7ca9f0a2622921f3c22509a9082610484a118190f5e4fb85191105024e18f84470c3500ce2b1809307de00ca1e4c2cd1f0d0dfe5bf8f6f05b50de612085f31b8e3294333411386f2044c0888c7a86f305140878c3e86b70114347433b9a720fda19ac3d70f0d0c8e0b0844516ad0c2627e829082e305c40f34227856a3aea110c3a706d1079667585888307158c6f041678b4a08842d34137825a04dc21f8f34804b0d1c19a80250b7d009e22183bb004d053e2aa855909b1009e1ca8027072505367468eac812b0ae404a411d8afe11542d3411b878a113c31c409b84a63772041cfc51035008e20b82b90046020c04ac2a90129020e20a802312d6105c0a782270106287c08d8b0701f20f7c0548f75030617c42fb89c91af6179c2ec85850299020e0418023082e25ac586850f05522c2a041c09b01ea089c04180a9029e054401184170b3203e40b386350c5a176c324811d009627bc23a8f1f08f611344ff83af072a0e6409f81e482cf020c11380a91d65) (ReplayFast.packedGroup 6 0x38427185b505721e54319873112d11e5615c84e909d6138c56f87318472068c1978219009e3d62319c4e30c661c962b08d4b04723c92319c2b909d213ac070803f13962c5c2b6858d0ce217cc5b583030a2202840c5800f157d053e0a787308b6b055c0708525807e138c40582a90472063e0d18bb1025e07620abc15710a616d40c7815709c608cc3198806831f14940abc15709d203843f341578b6a1f6c3ca818f02ae2072319c06109c632241dd8b610a4e18cc22e867282af138c119803f00c21a645d680a10316130c25f85511bda055c392845d1da6196c35d481d89d213ac07088dd162e28841f787308f2b13a407086f1807e20c22dac81d10a620743ca8823175a062c01f806701c2138c26184bf19de08cc183848d0382334c37885b5113e279c54583ef145916d62b6858d0ce218b45d6818b00ce01941e088070b6a217c45188a108c23c3a42fc51303fa27b43738a34904700fc3e2c9910a26219a3cac81d0a4b1f1434c8795015214923e2c03f1316300c3e2481d89d2038440e88230fce138c677803f01c208cc0e084e910622eb40c586f10ada163433d86150ce2180441e885f110e054c46c485f8a2601fc513483d94e6144c44c46f1897e130c11e8d470de23d62418c9d10a2621d2411c4e909d61ca240ec4e901c21f6c3f3c0dd0a2621723edc0e1101613a401f84e3103a208c3ed856d0d322eb42c680a90ce219ec3d087e70ff2180430a807e8fb703845728a4d0fb60fbc503482399de08f45d6818b053e075c11981c0903b26a460187d2901713a427584d690130674290453f87a614fa403c807113a144445448078a26146453f436b834e0daa134c1a704d1201669d86790c9a20060a88425876611ea0fdc1fb084a30041a78c0a8ffb3cac5fa834d1a291c960308070831f138c11e856d0b1a19bc2fd818f057a37040da8bad0316076236fc6df01fe1154335462f8a260372292ca8b0a26227a1f7c1e30dcd09862b2819f05321b3c2928260829f018427183ee807f053c392857f0ac201842718f57007e3d7467785bf0c5e148434d80d50aba3d9404f84b9059a10ac39581068feb0ae471545978b2e0baa3efc2a917611f6e44f84e911811c9639285e90afe018416587d99bda01c2141c587084100fe01f852705960a3c2bf806109c612fc2ac807101b30b3406c403f80c2138c29a803f0a6d051e0a382828f7f0f2409f807105970b2c2948ee88f6f118470047b1967e130a3d5c4451ad91e1e0d38c668f0b06a40cc80208ef7126c24e80ba8eef115c24546af8d5e1dd6562851911c51dbe5518513114d1abe28885130d5d1d8e080809e8ea320245448c0312610fae1f5855c8e9f0184271874e8c5f158403084e30c2e18bc25e474f8042185c3a4c31b097916d603084e309860c6c2da468f9f0a233c3478bcc8da73d7418f8093097a127434d43b7876e01c22f4c57f059a1b4a0a7c5e90afe37b40a7806109c6019c27584e9162e134c22e86730e7b2d84390465f89d6197a396c3c11f1117a62f4814f00ce13ac2748b170e4a37dc28988dc8e4b161c39284208e43144455f45e98e42053c2f4872d161d17a6390814f0bd21cb442145e98e4217a4033857f029e13a43928af71a7a19e433d864d0c2a1c622f4c5e90e42053c398ca6d0e5b13a4033472991ba144c58b472589c608cc03083c9027e01c2390c4eb00cd1c7e28a850f15890f666b783d88e3b145c28788e28e3318347d08d868e2f22142898a228e2b001c02d4285850a1c160768f028bd331fc11e82c3051a138c7e1806109c617a429d43a5840a0e9438141338266016c7df446387aa118a381c3cf08761bfe4928091086910de7938dff086d1bb62b183cf0ab9164616580708197164429a40bb819602ea0a7c14f0dd91bc601b81d8829f06fc27186190a46053a377c50f10491bb60df858309c619fe2918edb09b7136426d849f0cfd1a0e52a850f14b11996120818b1b910a265e4828886cf3b441d682de817702ec01042ef88a610bc3b382ef06ce2f822a3c0b906750a2675f8896834b069414444d795be25a4601884288b70eec1978c71072200dc26b4427853e151a203cd8301b9100e158818286270f0c189401182ca0042068cd8b01a108961d78664831f058c38f40b1815217b2033cef500ce109c112806701620ac40c1818e87df0a7c341406787de02c411282b10306019a1d4c57f1da20a346168467046a1842112c22502bf057c55041ff875207fa112cc4d0162089420384270a1e27b4201818f0306008c5488a9d1a7a054433d8b8f1ba218544c8844d180a361a201cdf70a1e202a1c7c45b080508961f780b11bee101c1128413016108964038a9b02a227ac0588563151e0e3c23b8b8f089a2a4c4c78edb044a0812203c41b01610e3e54d8dd1151d08962bf82250b4d0df62be84610b4d0dde062838e86eb1184203437186ee0df41ba8371189d0df6685837d18a50dde62a8d1b06ee3432370c2c517aa17fa36fcf351b0a1b4e22e85a68da336147df46c383161b0a366c3031b06062c363c0a10d8739ac645832e842f0ae410b46bb8cd61c5c2d346ad8aae26ba1bfc13f06fd1aae11a85d31df91026204892e8d53062c019c239065d000e00180328677000c19d435b80060d6a172c00305c90cd6001833482cf000c0b3469f8006))))) (q (q (q (ReplayFast.packedGroup 6 0x16c436e8d830052144c2888a2b147229043f6849306663314051816b899e0f1c744816b103d0aa6154809317da111c287876b14aa28cc32e84b686af19e432686770c4611cc1fd83568cbb1c2406944b78ada162433b862314da1ccc199830707660d5a154c4b70a1e337452540c98192058415484451c560ae43bd864f8d662fc41dd845d09f61502154c2a9012603240b0864f0ada1624338862d0cba39ac39883c10cde18dc5f886b3089a019c2878d9901a629b232ec3df0a1e20c2327c0a1017a15b4049858b0ce217cc40442a9819211140b0856d01260aa432e82b7026203d4327841b0b12275c3ba8671048a2e8a32ec093019215b4154864f0b1219c42f9841b0e9d193e0b08e6b0836207452542a98ada028405f80bd0d7e2462064c0c90ada024c2c486710be619741548a4914a60f044ee8bb90926299c3bb836b123d0aa632e80930ada03242c4866f0c6e19dc32a82a90a26193c380817911251c0622585130ada162433786370cee1954338862d0782358c1838f69171222342bc820d1131193e288864f14721c04106857914810aa6049856d0b1219c431682a90be6304c429836b1231214e181818b001e32da32ec65d0ed520c65258a55146638e451f481d8a2a28da32ec0930ada03242c4867117da197440e82b70a1e292c52a83c1193e01545c3481d812615b42c486710be6143c4908303193e062c007465d8c5a0aa605080bd0d3224646cd891a8193207405f865d10620c7c2d880c903160aa21c3c307070d1976049856d0b1219e432686710c7a02fc418831f0b621cac064842b03160efc5d6891d1236113c32e48318f621dea411c3cf1de6081240ecdf7193d202e287899a9013143c6c189208edf08fc3b747e788721d323edcbd115c11ef62258e2a8a5f062c05085b0818f031c05c86168a1308bc297850905a51ec615c8795889238aa108c5af04211e0e05d818f034e16dc3bdc513111d1dde62183028eeb275c0f188908edf091447f47518a2227e23a7ca4b1122314448c43d387a621523a4c34717f11cf66048a10831f13ec0c7420d878215b4106426d834e137a106c49316ee0ccc267826d04190e1e1998d2f070e132a399c92114da124c344447188e2237a398c51311251c962878a548e070c7c26f46898ce217cc3378d29198919fe2888c3c8c9f14445154611866633ea2dbce410b7a16da2ebc6170a39172667988888b6f1dec2d841ab856a3b3424a84c10ab206aa234c3331a2d0a361468610860311a418040918ab602420ebc43903ad003e15c800e80ef01dc7854269855e09a2064c1f5019116361dd8d5488d315f42344115822a15e22c1c43d0f7905f600e817c84eb126c3a4409984ea0262278c3d10f05023604685c8895313bc61344978b7a1a220aac38b02a912561c5864e88e301fc511442d939a145c43b43d388e2240a1bbc4f118ba2eb214ac2bb1c5509a614a826906ed098602989ba817702ec15a84f504c10e96381836900da39741d240bb8176092c2c18287037e13d46d5867e84cb156c1e983d10b6e099205dc5fd09ea2f5429e4091849a02ec3af85c080270a642e080128037058c2228e0301223efa009c5d70036004a064c0c9085a32f40d888088417082c02d4317803a0da210cc58d170a19c411785d519360862055c3c1095102962b6858d0ce218b4410882b0e4a0f046b180ab014a334c24b8495062d046607a811885d33df41744729856208dc21347259042366c4154721873e0e842d146f1934e23e460187d08d5f15ac2b689b28cbf15b42b489ca83b3284c2278a0e825f07640978210809f0ae402789ba8b6b2fdc58844e58012065402c42db9f0e174c16d440988c6118433542fb95c2300c422422b8f3e324c45f41578ad2055a0efc7c70a221f520eec29f01d708f40ef81dd01d608ac29b42a9975a247a127c7331431075e0ae8776829f18b46b188ac81c30384439850f10ed038628985171399024e04980e100c2138c0d384bf0ab20bea070c06701c2024c0a7803f09c6063e367819f047204bc14c81d682af15ac2b689b4829f03840a784e90d5d053e0c7809300c2138c7b08cef0e9e093c17d4093829e055c07084e3012624c4272892f08120aa45fe872518e510260a788530127053c0ab84090892024c15c85b48813138c0498c73029e019a049c14f100e197c20485690125197e0a784a08813053c070876e829f055c070803f09d613a40a780dd11f625a420484491c563f54154892310ba0fbc487440989d613a44b484e318e613a43f3414f89d213ac0ab80e1029e112420482b91c562c5c27484eb007e112415c8e2b139615b42c686710be61c8427484eb007e272c11c8be9065d149641887750a2222dc52083ef13f5053e271840918e61cc4070814f09c631ca0a7c4e909d600fc4e588430cbe20140a74409831e038427484090ada1abc049c15709c60c7c04980a10f61102627486f0831f13a427580e10e51055e2928157031e1cf4204472589c624c42728725125d1cf615c84450b6b38ac033440989c61c94033418f82ae149407084e3031e2a242728c73150d063e0ab852501c200fc271875109ca08e420482a9031d14960ab80e10b6a149415c84451c561cc627484eb01c2138c58b82390e7918ce15482390b72068c6578fcd043116d60ab84e909d6) (q (ReplayFast.packedGroup 6 0x24c2c586710c5a18042878513117e3274464888517b2366a106c0270262029402cc29900b104c601382b7014a058405e8445026239d414c80f283b3143c3a840a5814e009c0518093014a08340ec82490ada162c33c864d0ce2144c1b683e1048e144c463838711050f8628987910f360e1e1e081f486db21fc3cc8b911179089e0d6822684930e2c0c741d983b20f1a123c151170a0216042847a83b315b4049858b0cf21934338850f048e0db41e081f50fca2864306874d087a07620fac56d03e9091e50284f717222082106c027190a029605380270146029415a8246814b029c01380a3014a091c2b680930b1619ec30a866f0c6e19dc32a86710c0206b4604851113e627c436e89e5041a27ea113c2271ac5091e2b680930b1619c42898511115a22bc43e83c103eb1b9c0cec5071771029645a80a3014a143c3a88bf717222ed20b5c555073a0f9c2d2414f8492091c33a40a78836009c06280a7029e16dc2de8447063e06740d8833a829f028c01380a7029e03140aa85130a2222cc3cb8b9110f9053e22480af856e38aa053c027014605ac15483c6812307d406284f101220f840788e6a814b1b6c013c0af014a029c1f786b30c66009a057c0a707de02940b0864e814f029c0528093070e024c6dd818b015e029c052856d0b16053c33840ad8c5a15b41e08d9b0cce0924056414f8a26144426f8633060e053c45743ef814e0a0a045c08b10fd02be05380a5012602bc1c3c29b0a2215b42c5866f0c6e19dc32a8937127224a4106893e8457068c02740af814a029c0498dbb03161b74057804f89f6013c7ac40af8ada024c2c5866f0c6e19dc32a85130a2222b444e8525041a22ba053c41b014e02940518093015e05b418f8b5d04560e1c4a78151171e241a1c3c31f16ba15b42c586790c9a19c41c383ef12c6255c24983c51772242a1f7c60d02a2113c5c78908870f0c7c2de842b016e030c30b8be284eb18344a0858084571ecc3dd84930f5a191c28186e70f5105b627d8496815f029c05180af0f5e144449d8151171e240a057c0a71bee22c2053c41b0146024c6dd818b014a029c2b6858b0ce217cc6c180a10b621444057880f155e201453c40af8ada028c28880931b76062c05286dd014e162c33885f31b0602842d8823f0cde02bc0b6822b15762ad424983c5198908ae288856d0b1619e4326860d089e201453d416d8ffe204c40b88110193124c08d40af8ada028c0498dbb03160294053858b0ce217cc6c180a10b6210ec79c882301ea15b42c586710c0228f428887dd13ca20144fb40a7814e0292045cdbb0ada162c33885f31b0600a411f866f0bf618041f782bf147a1b9c139808b02da064c2e280ae814f11246fb80931b76062c36e856d0b1619c42f98d83014216c433b86550c4614942898511100e124c45783870d11029613a80a5019208ac28786d7014e0e3c641422b845614fc359838e8193029413a856d0126162c338862d0192143c4a88c83129224bc71c893d0472116a064c513014a15b405180930b1619c42f9850f04ea19ec30a866f0c6e19dc32a80c90d661b3445f84a11192083406988dc819314442b680a30126162c3388dbb0316143c33d86150c0222d415c83fa814b09d40518587019202942878b63171e24ca052c0c904ea15b405180930b1619ec30a866f0c6e19dc32a850f0a2216e460186971056029410680d309ad16e62c38ad91042361c15f89328a7f303c6018bb48193143c13a8093019225844a88949078214446418b8912790326287856d0146024c2c5867b0c2a19c430085f31b76062c28980c90a220ae436683fb981227e213ac41b04e90f1e2878513193a128440288d684eb05ac051850f04ea0db64158af3100a2a3a13ac50f0126019c13a8b63171e243213ac56d0b1619c430085f31b06143c13a883b17b2286213ac50f100a1a5c069850f10861f9424986470a061b9a0b5c0a3083637dc28785130193235c0a9888481470f1c051816b033e0322113cd9b060e02841fd84c0833f069c0c784df000a00643598328819305ac064856d0126162c33885f30c660f1c0adc513033d009e27d8275004e32245b083a70ce60db40ad845717e1067e42887931f2e224202cc565056a089c0cf82391a7e030402c416b8a1e29541e38a4b012615b42c486710c5a366c050853f02d60a2229fc3c70192024c25b438f871e1a3225bc56d0b1619c42f9850f12421fdc7cb8a4a878f106c051418f8c92069c2ac851c8147028c2b680930b1219dc33786550c6e0f1c3c1818f0e62144c448888d05e208341838b5d10790ffe05a83e9060e12520c7c3c7014606b436e818e87f715644df41ab863e10aa034c31f0b6e13c429f806882ab05541c581ad035626fc79c83250b810f1e39283c7012615b42c4866f0c6e19dc32a86710c5a143c3b58a331496358c1068a6d1a120ffc1a18ab6878f028c14482a9818a05ae14c82268147032404982a9078e15b42c4866f0c6e19dc32a86710c5a028c48d89151232358c106830716ba248a051c4a50ada162433786370cee195433885f31b060c0c0c580290a261b741fd8f97014628b45228a4d09260ccc0b58cc487f71fac3f887ef041a1fe21e3c2a9078e144448b8513063e16e442843c7894a024c2b685890cee195433885f30cde360c18180a10316) (ReplayFast.packedGroup 6 0x334c1ab83af01a614e4539851b198d029e009856d0126029c2c586710cf6180430a80ab056a03340d68c0913fa004c047856d014e024c2c586710c5a02ac15480cd0c020ad433d8615035a30243f480fb14121f9c1158a1481f7024c2c586790c9a28740a88f1f13d90336009808f014e02ac5e080fb019a016455e40fb8026023c05380ab1782145407d8059162103ee28a8151171e288a055c013011e02ac319856d0126162c33885f301ba2f047cb87da8157106c0478633015503364028a7e8157023c00980a7015615b4049858b0cf2193440c8abd015b054404282228157004c04780a70ada024c2c586790c9a14544228b1102a23c7c06640a7811e18cc053408f82f2004c07d80ab011e15b4049858b0ce217cc05683230c0203d451e89fc81f7023c2b680930b1619c430080ab002617cc056832301ea28f415c82150a2a288a055c0ab0026024c15c86db01ba36ec0c586dd025d02ae05583f90026023c2b680930b1619c433785fb0c0207cc07e80fb13f903f605583f90ada023c049858b0cde17ec338860103e6004c28a8a2301f7091415f8a3d1a6e09c42dd80d181a205c2055c0ab01f6023c009856d0126162c338867b0c2a18b430082b901fa03746dd818b18122844013c3c1004e358a07ec56d0126162c33d86150ce218b430081ad044e1cf2056c0a1017a101a055c0fb0ada024c2c586710c5a043400980fd15822acc1e08d63062a0c2c25580ab015a053c33340fd8ada024c2c586710c5a03ec00981290a2a2be46cd80a11ac619e432682b906f635a42398cd9089a10fc07e859b0a9219aa094caf5177e2c4207dc56d0126162c338863d002603ec3d88adb15562b2c15c80931c5610fc56a8d3306e635a207dc0131bee1f6a053c013179d02460d7833a811f004c04781791485023e2b680130126023c2098a4f0b1219c431682b90a2a29bc51a8e2b061a10fc0328a60811f0ae40098a59011e058410a8a6f0a2a290c02a83bb0b1a39ac63882f71775023e15c80130ada024c5348589011e290c02a80910252293a048c0bf0122003c21480dc811f15b400980930b1219c43168df7149e14546b18b0514dd022e1e18c23004f334c1838cbe802715b400980930b1619ec30a802702b6104c07d808b082a144c0ec80a707f215f404786b9031d023e2b6858b0cf2193433785fb0ce20db40478790814f004c2b680930b1619ec30a8027014e056c20980fb0116105428981d90cf2193433885f3057615f414d8e2b087a06720ecc799117a21fc0a8840e811703ec013815b0026024c1fc810d06d6022c1ac829b0ada162c33785fb0ce2144c047884f047e0762047c2bf011d07664438baf1101022e07d802702b6104c0098093021a1294289808b10ad03ee053815b048e009a047c6010ada091451e81f504e6023c1e180fa833b06747cb836d10b106763d0878d1d921e720adc013004e056c0ce8415078d06760538c85004e104c009815b0ada024c2c5866f0bf619c430085f307f2143c2898c91117e221411f8d83057e28f45c781f503b209ca0adc027082a024c01380a7002605e40ad84130ada162c33c864d0ce218042be8761033a143c18d836d14320aac580436d82a21044306431b8a1e20cc3f283c303e906762b6858b0ce218042878821140a0aac568415b804615b42c5867b0c2a19c430085870826143c49982bf181238940c58dbb16c5004e01380a70826004c0ad8cb7033a144c43d824505360db421e837482b706741b5815a833b0a24009c027014e056c011819d07160adc06080b5092a0c6c00942b7835a099c15b85591be90e1e05080c107fd0ade0d6838b04ce195c2ac869484573acc03280a1060e2c0a0cec027014e056c36d822b0ada024c2c586710c021d8428787f714be0f0c4ef824501f20674156422b88261db20adc027012608ac20982b70ada162433885f302b50ade01382b7082608ac14d83590ede0e1a1e9c4fb07860de21c3ccb706db024c289883d175e22521acc57d08110ade144822b8456009c12380a6849310f4715424780461ef4319422b848e024c01380a7045612da123c413004d08ae20984150456143c5328a5f1716292a115c02302aa15b4231845f0b5e0cbc0c5858b0ce217cc28783031241029e0538415004d0556023804302a908562b08f1c82ab0d6410a40a7804e024c0538d3b0cf219340aa82470a22144c459822b0f2d091e0aa824706d622d2123c027082605540538d3b0ce218042f983f90a220f4c11f8d831a7619c43008513115a21f415f8a3d171e07d42dd81d987863b920aac0a71a7619ec30a86710c02009c049802303b2055412381ad181214443ee89f702a20e2c77182bd05b5091e0ec8027014e34ec33c864d01262fdc5da822b82a21834771844d045505560ec863302a908ae15e8e9483b31b6c01381d902a908361e18cc483b3104c115412f834608e427d812e82ab009c01180a71a7619ec30a86710c02024c288850f127a36ec0c58c0903b1029e3bd80a70c662fb2053c02700462fb42b680930826029c0d680bd04ce15642c484c10ce20c1c098862d0a2228dc0328a3a8263008c21f8e2a814f009c209802317da024c3b78c130a2238ac21f829b14762ebc52040a582c21242051c0c502a9009e05180a5014e067c01340a3841a04c4053856d0146))) (q (ReplayFast.packedGroup 6 0x67c00980690116144c046878f10d62134371886c811b022c31980588117009c045806900b2004c046829b02ad02360b080930b1619bc28986371ed621ac4368bf107821f14226829b1b3221d2045c059004e004c0458069002614440ef88ef132e1b8c4ca408b8cfe0ae410a40598116009c009880b01c2029402c408b802601a4045850f0de1022e009802700d2202c0b0850f11f2269c5b580a11cd60382034c41b004f004c04980270116023403485130d4a063a034c069056a0adc0d680a1017a02d40608495060e163c338862d07d226044d287c902a2086436e8de2811b022c01380130126163c33c867b0a1e193430a8985138a321406887d08117023404580270026023c04880a30a2621c2051c8f7134a008c60187bd0f9d0246047808b011a024400980930a2621ac4268c030f1e218c120829b06b221d45d7886e8123023c011808b011a009c00980930b1e19e432680910f7a028c3d3815108f60ecc47640a38126004c013808b011a023c01187bd0b1e19bc338862d0146300c5b580a707c60c1c5ae87d309261f042b48f88814f0f0c12487cc8147008c04887bd0b1e19e432687c902a210944c5409191d6260460187bd0f85023e045808d004e004c049858f0ce219bc3168091011e269447b89b10dc63dac3e740918a26004c045808d10d6213443683c11ac615ac1838b5d10c61c4443a408f8b1e19ec30a86790c9a023c7b5809101a21e9a048cf6b0122268460187ca81233dac047858f0cf21934338862d01222c146b140918ad602b43e4408f91d626044c18c0307822e243e1408d8116009c00980930b1e19c433d85f30c2a143c0708985138a23e437889a717122dac2a280a10d860962045c013004e022c2de831f088e024c289808d11ee21c40cd8091014202dc0618d270c2e1c9a046c0930026163c33c864d004e022c289808d10ca05b43c788010f89023604980130b1e19e432686710be6175433780270b7a0c7c2098447033602340478091014202dc06180a30c2e23cc7c68e40812302447c140a38ad616f422380a1016e030c1f686171c82062c5d287a702a209d423b88f4811f004c4758d951a522d744c384931f1225d2046c31f088e02fc78d83911e7210ac6c8408b8026024c28780e1130a271404584131365022e2c786790c9a15ac6fb80ad0fa1009e0498013004e022c046858f0a2219fc3388995056a06b4316838704ce306411582270ab23d044cc8997098204c4703408d8a2219fc4ca88ef18061f1c15c8e2b053610fc4bb899d16f22662045c0130cfe004c01386330a2614443d88868804f202c009c08d004e004c04586b3031d004e046802700261a8c0c74013811a004c04780270d8a063a045c08f0026022c013808d0ada024c051858b0ce219ec30086150156287405388da815702ac0a88b8f0df6063a055c69d031d01a62de80688147023400980270e1a063a034c0c500d1022e013836b0119009e009808d094a023c2b6809301ba162c11f85ed0ce202842f983030316009c05180b112e616c42e440278026023c06e856d0126162c33885f30606062c3168601047e17b4050808d094a02ac05886fb0b9216c45048f610a3a022c01385570ab2185c50a8a1101ae1d8a058c56d0b1619c42f983030cf61854300807f01f502ae181818b047e1c3444d89e119ce07f42d882ad149e03d47b0851d004e185c2ab85591e862962051c89b0ff6300c52785b119cd023604780130ada024c051858b0ce219ec30086150156023c009808d0162028c2b680930b1619ec30a86710c02145c45a879f11120eec15f8a3d05aa03e40a58f6d11a502c62b680a30126162c33d8615011e004c04680b1108a2c440a882d5057e288a058c0930a2e1e7c46d888902a231a2055ca2311be029e15f8d3703f20b4a046c08f011a321445a408d8026023c05180dd012636ec2b6858b0cf61854338860108e215b4049858b0ce2180433785fb047e17b46dd80290a2e063444482bf1a6e09c413981e70bca17bc247808d1f11028e144808f802615b404980a701560ad404781ad01460adc05080b50182125418380b10b1619c433d86010c5a185460483e9141102c60518093149e1d1c1c3408f811e02ac02c80ab011e07cc00980b1055203342b680930b1619ec30a866f0bf619c4316860101fa2b6c50e8245057e28f469b827104e60b5407b8171021e17bc6cd873e81fb15b4049858b0cf6185433c864d01a30544042c08505b103362b680930b1619bc2fd86710c02211441287e9048a0afc51e8d3704e2129c06882728163004c05580a70ada024c53789e10162293c2c48671019a1d8453040cd8c5a0c4a058c4470e9902ae053808f03e6004c2b6809301ba08fc05584a5019a02c42f6897301f715b42c586710c0236ec11f85ed00520a0469b40b18026029c06e808f0156033411f856d012602c43fd40cd847e15b404985ed0a5e2eb2055c01301ba08fc04780a70ada024c05585ed01f617841c780dd047e15b404980ab0b1619ec30a85ed019a02a456d8d87057e2822066c0cd015503ee07d841b01ba08fc2b680930b1619c430085ed00ce2f644028a1c81f7106c066c83f02a61fa2055c0dd047e15b404987fb14de02ac058c0b1149d02ae20d870d0ada024c534858b0ce217cc2098303146a296425984ad0472) (q (ReplayFast.packedGroup 6 0xd40158249042209cc136803f05021444537884515f216d42bf8151183a3742141c2bd0cf90a0601582110a2209cc5ee8af9108a1b8c20d8ae084e700d4097c413042200ac0978bdc84c7008c15d4211850209cc2b1851504da0924015850f116a1cdc2bf826315660f3401183c9027e0842131c2631a790a0620d8273806a145413989790a1e300c55542738a1e2062138c0a904ba12cc5e9426d8492004a026c04d06ba317a134cc6101a5099e11e82658a46377a124c02b047a22d479982b104923eda12ac03512f109262728d34843b145c28a8854830b14e41dc86e082d706140b5420b808a01c20e0c6b30d1902460488be0833f30d42d1417d9d6e1114177819e825f14fc17d411f84aa0872063c045009210ca05cc0af025d02ae21f8248809f0c741928e9b0b7e05f430b86ec8057082c0158df7009d00ae105802b015613040b680c6815700ac105851d0ab2155c19281c10f2a05b42eb80b9051e03546ee811f01e500ae26f80ab01260c1c015858e815707042bf80ab0416161c6168be71f4e1082055c20b03820b2c22287f50bd215fc0b68ded0b86167c055422b845e05d2113c56b0ad21d5a105c22b0382024c2c7867b0c2a19e4326857f044e09941318513041509960e0822b0126163c33d86150cf219342bf82270a32082e3198f3f04ca082a115c22b044e00d42b0824d1cc1099638c88b284c719ec30a86790c9a2af452187191031093631982ba84970f147c4421183b20842115c633045509262308ed4848f0014339422b806a024c45688b1042a082c2898c3a818f155c0638cbc80371c5400d413382c611141598132844f08f40e0822704463b4416282eb090632ba113c28b0381088e27d8f2484371184768401b82c6111400d86d084330594385421581523abc2628588841731f43d14209860e3cf2103c6ab1eee11747be41ff97363e5a0e0c01309f61b7411e823319de07045d341fb955a013446240ad815a236a0fcc5231db607fc3b841f3859a1642060c3a1073e16a205ac0b5018200820bdc17b1bf100be017820a83b33a440f841c78142029208bc151022d06ae0d589b90ade274a0d5c5710ae62bf2052c1ab01490716589884702a229c20dec2c10409069e1648102834b118476d419780623d0201ac3630069063e1ea8baa806b0a6401a8e650d9e155412681f0806b00d40a680351d2e063a06cc57f01b1055e5668ae706662a3201ec1570079051658e8511158d050e1d385a282531ac41334107862e04e207bc35f091503166a181ed0b4902ee09d85a680ef041c0a081430b4d00d601a88e1028900d605d80f704da051407b81a7050e092c2bf80c50b6e391405087870b3237cc01f8307006a01dc28e818f0aae015c02486b3072a0ebc1418129089a06f433886790c5a19341f484730e81031607b826d01ee069c0a282871c8a031401a819c81ef02ec0cb8413028a0e0c07b419b800a076207bc565028a092c45a819715de06ec0e281a50b0a00fc14c813f07920f645ad868100ce066c00c81d90946166425a8d97077e028407b8671037b3b6474f419b837a06ec0d2824b0aca00841db82ff01ae38340e38c66832f07cc45a80c509e2051414c8e45032e128c223819b049615942bf83ea83eb17a42e941f3916a051414186b303cf15fc16581e38bd21f620efc3a70d09076600c832d1ed107162c184a31dad06be2b5856915ed01a67518068835b06b45f98bc4835b2fcc58d419f95d601c20cec4fb1eb1066e7b4826507ed05c60098c24826304c447240b795d202dc505415b8a1e2c320abc15702b62b8a0b6c6a31d85056e18683111585055e18783111559054e36481e30df9053e009814c828b026400940f78c5a03dc1f2874a8263144c58e412f8092010c1b8871281330a1404c412981ca103204cc0991fa20dfa092c4931e6104463798b9d068e307c0a2812502223192092cc75068e31da080c5ff05d10266134809881fb03f473440fb888e0e5a04cc0fb0e0a0a5c15782630aaa04947898297055e026417340fd98c21a3a07dc2af1dbe13fc21040f78c5a143c1f287448133098c04c80f281af07ec10440d1838a3512066c7fd019902be16b80af1a462fd2066cbf91a3e0d2c68b40bd8872081a05bc1e3118902c62878b18815f3c041a18bee815b143c46b40ab8ce632ba053c6450b1502962d885bd063e111c79c8b99005e0cec0cd8056814717a42bf843908aa00ec34283a706d2081c048c01d0205023e2bf803a811b160c2df408b865e085c10d8f80810b15a42b58a5680d31edc14e83650202008202cc56b19c9009e2bf81bf1db6148c27a84da8027004c02c80270dd101660098027138e01643ea898902a2024c2c786790cf6193430a808480b3004c01386e90026009c0498059082626ac034899f0896022c057897f01ba0a6c2c7835913a219c44e0856907a5022e009802702f210b2034c013004e016420989ab0a2a27344c8830d053627446d486710c5a01941ac89c080b3009c00989b70ad6024c2c486710c5a19bc4c8805913561b941e08e391ac627344cf8307190a03744bf8f8903ca12345b74059804e004c4db8991138e02fc02c899f1bee21dc28b816d139901662b580930b1219e432686770c460ec467f8d69089a27042158edb060e34c44e84027804e1054013805900d2) (ReplayFast.packedGroup 6 0xccc57f402598b2316c2648c44800f001c21c81ef00620094217845308ae3d9c339847f195d00965b9802480630f3c17c4025800e10e40f781eb1c8e2f84245400789f6001a004c84b10720d7440d4007800e07bc2a88025053e0022012c0070afe105420d81ef05f2001c2a884bf097a35840128013083e068c612402583d6158404c87ab04de03cc11e80110432038a004c4bf083e00c2003c1ef0836001c25e8035016a0ca400c80630ac2134c7dc400780c607bc0f585610932001c004844518361fd43d5805b0b4614a429880250712134c0308bf900f6336a012c0ef051e1aea004c41b03de001c7ac841f03d60094004809701e600de14f803183460a3c0b8402581de03940f785610ab2106c0038df1093210540dc830500c600c40498bf91a42345c6878cb507fa0092018c0ef0142106c0f78f590316105420f8af100621d7456b8ae9155a055c1ae8d128063106c0f7841f01623d6402b841b082a107c0f7856101ae12142cd825f01ba257c4a1894d12aa0d7418683331a49002620d81ef000e3d640c585610ab237c424c841503720c1424e849b091a0be420f81eb001200c4010809b002602c40d5803700ae305c0888313109620e440d81b306ba0c346924057806a24d201bc037151a2a644068131132500de60b81110626206c3eb882f061a08fc1014031893206e40308031044e163c33885f3006a1b04030825703ca0974365868a8063010c39781110d4100262ac8499093a126c17c8009004231840b64009813e026c07480ea800f37ec00380050936106c03181ef03d615847bd803100121eac09684d30dbd00260028009053e126417b80ea801307bc01b802b0062126c20d8f7b060e001c24c84150372127420f806303d604a424585990012020c319817d022a02dc08483f500ae27ba094c561090a166c01a824c816b3cdc25f40098016001400481b1016a04a208ac2a11285018e08a845900c5045627d847f0a6a0eb429d81ef08320d040e6819d08ba091a031c4fb08fe14ec11c8535075a36b423e803503de07ac2b0811508ba166c2d0813d0ce60734017804500c60aec009812d01ca3d4a0f7c4fb03dd0a565f28d5a83df07ac1dd84431eee2fc4359854083d713ec24384890a7607ac71581ef0fbe08f401a82bb0912120460d404d80c21b24350878b0e7201343b441eb883e00d40b28161090e0a54197863303d504f62e986b3005604f20f5c02b184905f618e81ea8037168c00d855302f9085e7b5833481870b2c29c80c31dd106ce4178333101904d62ab84b907ed015622582b900aa04d410b40a78ad2029c266401f803e002c0d94343868622f456d84f70a220cbc55343438a262b6a116c455007608b42d3434189f23bfa19fc5231aa504d609a81e117190cb6120858f1d8a2d7c196867a866b068c015432f9ed618ca0a2c01314ea275415f8a2882630f0c05481048163051458e80b102610516098817902890cb60c586150d8d02c631980b086472a0c49580a910050aae22a84430a9a1524218803b0b4e050411682aa85431464430427f846a075213bc2d710c109b615987bc83f715dc0fd40d1893213bc2bb80d0846f18b42f98270839f18cc11b81a304ed049e09388a104da2a3c319812711422a441368a8f0ac2352c2888a78824f144c54840cf854213fc07e4087810e033a073c0e7006a129406984c709ba22d2073c2a908920c8c2ab80e71ed2049c65e40e785520c8c2ab8b93093e06fc2b1828f04fe039c0e7432389ea0c8c18c84131ebd0c8e27a86ad0e550c766b28dcc82273bac6f7853481f731e419f8f0b0725015e5ce811306961bca016c0fb005a015a129c2531ae90c6e0158317863e130a18ac5b100550bfe14582fe80c7018c00c834100c2011c3c4875b0e5e18440a9c1530f1507ee2778592816f209c0ab80b703f63122189ca8d0222209a089c1131986044c6188c6a861f16641078396861716fc19a4277865e00aa10cc27704310bfe27d82f7859608f41628ed10b2e14ea177c70300550ba60dc8f0b09790b9e42580a915d10b5e46280a90f490b4e07c8f9285830d9c2368ed081ab0c4406a42b78a36132a06ac3330ade358c61b8631089a195406a85a284070f042b78202856b31e4235839680af015c07d41f583ea0b7a157c1bf194d043e0878dd284a309445b240d58a362f5a061c2cd076d014e06a809b0a0203ca01cc05301860c8401c42ab88863d9c3b3807085530a04009429d832a06842a3869e8533182c5fc4297879e0a1e2328f70828719040a14133846e0acc14f8450803704cc00d8d84850b143c3744283894a22d2140cfb1042308440094273891e191a108c21109d609b62528066842300d4287821104e6100c2c7867104e6037410885f30c020a041368d831b7625cc0c58fb705063cca140c62d0be631843f488251b8e12cc6b1837f105909ce13984a501ba0a0428b88db111221dc122856d1b76162c25984ad0ce2199c2098267047a019c46588e306ae191c1d78d668503106c139cca101ba145c60188c284db0ac46018183135509262878888842300d404989790a2a04bc0c5850f1b76267a097c035049200ac1088273147e20541408ab902a209b401f812f15623744771844d18090a0601a802b042209cc49e826d04e600ac108803f102a106c10a8aa884e7)))) (q (q (ReplayFast.packedGroup 6 0x3e8c0168e9b08760f3c21586ff17ca0e9404f803701de03b40528d110731029629985ff05d500de7d1802d087610ac1e786ff17ca02d41d2402d88263ea42938ce3000e01ac0958b5d00be00b416282c9014a02dc29684c30d6a00dc07540a5876e35aa016c12b1f46169c14a8137005a029209bc12b000e04c62d38f21016d04ae2a88be280d701ac03782c70a52399a094c9f1042a1f72093c4fb0a76073406641219a1e1d2468b411d89f602d2081c2e1039213cc2918edb05da040a08ac1491db503de2d080f682230b2470e41038aea3b6c29184f309b5020e08180670e362a642bc860509f22a542938a9716ea020c288851314f6228c0c18317063e0c3a041ca97092600d4495808315060a4c20b898d024e08fc5b482030646144c288830711463c6c53d410f8a5208c429b41098fbe08cc33640478516011a081c10300cd041e46885131611040e03a88a30a262a5a07ec58b0ce217cc081825d038e03f2081c58b0ce217cc6e387e11806280207ec0930b1619c42f98dc7142a14444fa40db88ca119c11a403b80760092060c0db067a174c73380c10a71036e0b282eb0efa081a053c007035901560508054803f001c00f40618126163a024c2bb1afd011e07e823d058a041c17b40098d6e0024406881b10820ec468d401788c210dc7c740158f7e1be427d810306de01840248019002a00140238017008a0fe41358309067e3bb406d828f196a332467c8d1d1a2e37540a9866305e6171c2e685cf0c4a18a430f83610a3e0cdc28680a6820f01840218047008a0a9468186a682071be40b64101858a0a2c13d40ff880a059a074c3cf08560b8c21a40bb88ba02ec7bb40e58ba601c42d2821f0a71038e6e3801c81a3043c73640cf807e163a05eccb1018502de27d8dac816b16f436940a3887a0a5a04fc43d050d02761478250813315ec0fc4069887a01a2047c0a9078603e44748fa10ded020e1a0806680eb068c197802a80db124c101401f89f60cbc00f403b83ca0072012c06d12ce00ec01281cf09c101b601d80cf004900ee06e87430076258c3918024807700ec036809312cd01b6151803b9dea00944b3803b1276145419a896080771b5448f8967007615a42c5866f0c6e0d0c06e8013092624b42bf82cb00da030c28d8647129e0f2430d406d8daa08bc0ba82bd05b62f7c4a7844d1e0d00ee01d84e080af0b342d7403b804a37dc31940258c5e216200ec24f003a287c4f48025143613a401a890b09f6015c09f823300761bd46dd897b079201c202bc06d0841009612786f50af1007612784f9003a009450d401d807600d4643890b12f60c0c2f88c8712f600d4485806d082e007201dc03b0316015c44185131439015e127806d1ed60ae40158c19143e13e426181971eb100ee01d806d06861f8c054818b00ea287c02b84e300da0d0c12784c3060e332c1488f1480af062c3f18075143e093c1d1806d06861f8c054818b00ea287c12784fd049e3954036834300ae332c1498f1480eb01b41a1803501260854485406d883a287c12789e9006a242c036897b0ada01d450d84e90b1219c42f98be919fa0c5203ac03506ee242a036c24f00da2f6c127872307ad01b620e8a1f007e093c4f48a1b09f6104c50682e906660a3c68b4063842a0d0a02bca1b13d2105c6878a0d1e1611a201dc035121500962bb859316ba12a417a841703f60344646401f84763c9200eca0d06860f0466284931439006e22a8edb0872006c20d803500c63db404c845517e201b407f809d0a92015a00dc01b1866174a00dc00708aa16a400d803b0aa63ed40a0808300c600740958229011e39f4787841b1ce2177c21c842f05fa320401a8f6d013e04dc15c801301622fc41c08be1007a007c34380a300ea0092051cccd03ee30e204fc03b0aa63ed421c81230ea5007603184550b5200ec2a98fb5028210e42178f6d020600745f88be08133115421c839b07421352041c06308aa2fc404180631eda026401d83a1013a02f204ccf6d08aa10e42a9842f006a02645f0409d88aa169c11681410415026620d8c62810710e404185531f6a04843a9408380c63db4116803b0742020c7da8aeb0415025e59a809196aa0d1c5a840838a9a020c0908ef68107018c7b6803b074201b622a8bf10179018e031811d011e11542f48c33087205840ef862680c7018c041806d00c5020e09d801b08aa10e401d8553085e3ed4167806f03820584083406d8276006c330406388aa169c2d485530a4e14a41ad8fb4803730cc22a801b00c605742ff8f7300e1018e00d806308aa01b437085a880db01b400d80630dc20042036c5311ed9006e0318455087201bc03680831eda0e6c1da83a100361a12041c06d00de115421c81630d0a0e9c0a185a90a920b72031c4550872018c2578083085e02441cd84d0812312bc619809108720aac6af4091887211540318083085e0ac41b4801d020604e408081d68107154c1ee81a70b4d018e158845508723ed4219819f07b63504110405f80be0b047e8405b8ae604c202bc455077202f402d81410b52166c2d38553085e2f840058e8b1db609f4298852d014630cc003832700ce122420f8057002602c401e82bb012a084c0c5806312e2139c2d68ae280c734140408cde80b7024404e4057877208f42ff8010800f13ec0034031954a) (q (ReplayFast.packedGroup 6 0x27f4247807e80b7011c01a82b902aa0b2c00b82390c35011e00280cf0ce2011c31685f3002e002445a8289117e031402d806b0a1e22243628dc709660bc403280d3119602ac469406b807e1af444288df00d617f429182bd0456030a035c241019e19bc01f88dd09262ddc03f83c3119202ac468405b819e19ec30a86710be600fc01b85870a2e144c5118dc703fa08041478cf919e214242104047806a0024648403b800a00aa01bc037003a00ec16585e9002e37b4003803505720554038403b80761acc0b64037803a00d400380470d6600da023c01d00770b2c00b81e2806f2ecc097818b019e19c42f9803f00f1005e2ba857f003a15ec05880470032005c00d857d15e200dc2b38549007601ac04f8d3f012a02a402d81050509016e4e78afb00b62c2a04fc5750afe0074023814c80d7007401a84ba8077005c2bf801d0075011e0038016807715d40534037802e001c2ba8b83005b15fc00ec0050025006624784931635005e2ba857d084100464ea8aff05ce2da2002c00500ea001400484fb006d00167d88005002e00440ee4017800a011a008c011002e07d400b80110eca14ac002801906720402008c011002f0014134800d0a79004600280171da20b1430e840b0201001627a84e3002e08f414f801100d600741b382c505be0b0c14685eb0a5a001400c870f06a20cac05c401d806a005c11e829f0502197c7e880c1057a00b401d801d142625f43f28a211db21a6410a86710cf2281431e864d01a2104c507403b806a005c11e829f0502197c7e880c1057a00b4035803b137a272c76c866f0bce0b4c3e8403b853e08f400b80c105920af42c481e50cde062c2fd812f1b820edc0da8c990a4e09fa016c8f912b21ee4486824501f236fa008c23d084e1ca40b280110b3206142ce80f6802f00b4233803b1d36174c016803b1d36036c0598461002e0b7c14086af003600d404f8025003a2bcc2c48da30cee028413380670c4610ac64c8209161d02ce2718536813f00b4230801705be0a0435785890cf2193401d8e9b01b6113423983af0a7100ee7d8802d08c2113400b801b006a027c0978093031602cc36c82810d5e00ec5cb8589029619e470e864d0b42089423940b3813e005c45a409f805a10f47d8801708ca119c04f819b006a0ea4059409f806a0ac40aa87530ba617fc2d2402d816a00b404f80171da20a0404980c70a923e5405b40c7816a00b404f8ed10502005c2d385a3018e149c63685fe818f024c05bc12f031636ec40589cc813f10f46af80c7013d02d60168ed10502005c01a86d7016a10f46af809f8a9a152404f8608816b3b441408017006a2f72016c017116a3b440168d49013e10fc159800d0ea61822016c017116a02d4016851b0b52168c2a9809f0dc102d601a8ed1002e0814059c093192203843cf81ff117d00b676d843d1da20a0400b803501ea37fc016857d1d9d00b632f80930b1219c43008c9101c236ec11f8067005a144c0fe82ad144500b646f88c900b2237200bc02d0036161c2108561043619a41be82c9002e02cc21e826d06ea12644a940178afa3e9c75080171bfa0c040c740b38afa158401a811f044100b603a802c80ff15bc39640799b8e09744b98511025101de27d810880db14dc2d280cb0b4501a6071802480bf15fc16681470b4d0176299852d0185015e77480570a71013e2bf803f008101362ec864d04e901266fb8002805f05bc0158ef514a100ae03a80090025005600480130162005443c851313a9005601a8009002633bc2b0802b002a0c1c2618be31bf6062c246802f00920c0c2f8804f198a0f0c612804d11a9013e18384c303160c0c2f88be3091a37ec0158cef0a2600d400480130ac2331428c83c315922c34026c06904c63602024c035195100be0158015060e2f8c24684c3031600d40048013195215c411f83030be200bc2898cc507822332017caff078216ca015c0030012004c67040158ae20024009802b047e0054024851314ea2bfc51483c1005e358a024c8cd00da239a00ac02b047e332c2b88009002600541ac804911ce049446a40498012004c015823f199600541ac85710a2629d45148b0d07860194017c3790c5618d430785e70bf201fc1814015800600240098014805700d4004801319510056173851305ad00261848007002a1084001c413000604740038222800713ec05a8049001200ac74d800280570124004811d000e02d402f83bd1eba0ce40178369083a201c001804d024e00aa001cf5d0d36127425e8003097d012605f80b7023a00bc024812c805f00bc74984c2809302d408e805f1eba0da405b80b300121e54024810b01e5012622483cf086a10ac091804f1ea9002601a802d0092107405b80b3023a3d7405a805f06d2001c1de805d00f201dc00440798126347c03c8c56816f047405a805f02da03fa059c0b3039a07247a740b39eba047414d8113000e02d402f83bd0166035c40340b3823a107405a805f064a0fc471581cd097e00ac7498d5701663a6c05b405f8a4e017a059c617005a00d433980b3057502de022812d009902d627d8575005a15fc00985511ec63092016c4fb005a15fc2bd81dc805b13ec0168015006f00342bc81dc805b00b41628007006e02962bc84fb03b9017e3908534805b00b4003831f026100de74d805e805b) (ReplayFast.packedGroup 6 0x289403d8847038a1bac571841315f63a3c7cc407b963605e464a4073802e023a037c14d16361b644e78067006a25b4512824100e62bec02c808100de3ccc0f0817f03e201ec0b58187077e01f405884931d0a18e4301844d1d320a9a040c0170af610ec22080b100260324589406f85621e04040806f021e074417240818f0208ec30d8159022101ce3c0837e80d701cc15c814c8097211c0548ae30096106c589404b908e054402585f70c9a11ec1d980588097211c04080a915c602840a88a251b8e062c025865108ea113410280f5022e330460289ce809728941e786150bb60b5416c82bd057e08bc4e7857f0096084c035839d1dd1012e21d804b023203a2040c84701522b8c0a88013144a03e46e3818b08262bec7cc844f078a190c31d86150c0e012c16c8bb71c350186221806680b71a0c39a8a5b006a246c02d801d019e19c42f98061025e062c040406180c21a0a040cdc713b101860428a5b003a033c33885f3006a246c02d82ef0316071c12e405b8102018433886010be600d448d8a5b0e0e016c52a85170106224a02dc037017e13c422582ef026a016a040ca3914b6145428c808114a901860308a5a810b00dc52d408393b201566e38dcf03160152040c2171125002e005830a80ff002c129407d8016026203dc00b03b101e6005817a80e7002c77b40718016022a036c00b030101ae0058e9080cf002c6af40478016157201ec00b0b3500be6fb888480273bd40338013008e01240178df7020d00be0338013008e37dc024851711a6143c46840018796000200fc0bb01c9004e017803d0026007c017815a807b107c009402f806e106c009401f800e2c2a009cef5003e004c531801f006a24743f98c03005e298404985110a1e28ec52f84fb08262f6c18d8085031603f2009c013160e007c01584ec8027004c01e8a150a2618cc440403d802628542878a12802700d401e87b512be007c0278012807b090401e818b1b8e17dc326806b107205442fa82bd057e270c7cf8bde80d7371c2fc867b003e033c009403d807a019e4888b0d0a2601dc46a40638c66000a01ec12f007a018c01b403d807a013c01b803d0d2620cc28b879d082608e44148083004e030c41a80658a3609ca01ec01f007a08444de406381263f042d8401f800a007c77a8910803f001477a801f19a100f61358012801700f403180f100ca002c03e8b4080cb01ec01e4063807a002c03e8b44807b2cac0058b2901e20204590400b80c60164005803d00ca019c1d58e09165a14c4038406780162cbc01e80650a62002c02c834916650196005806a807b002c01e81c9165500f601e800b012601aa01ec0670016018c2ca855f016200f407d806480cf002c033854b0a9213640368cce807b002c2b0855f0ac600f2036c063001616542b0855f0ac6070c59b8b351646024c03682b5007b0c9c01e8b2c80db024c005806318f22cc42b0855f0cb207a45968b270962142c58d400b80da16540318073056a196463c8393009608e400540738ac208e445a406d80da074c5a4806d03a601641a58b4b0a6601b602c85610ac601b419380790ca60e340398b3c80f315842b1832700b20d541a68b53071a01cc59d406d80da0242005c06300f21744005817700b2157c2b18533084201fc1a98f2f167901fe2b180630abe10847978b3880f3016429980790cb6025c036c06d068a0d345964079967a2cec1a68b1e80e30d4c1a78b3280db2d3c1a98b2e80d72cd4033c1d31655018e11e85610abe018c11c814e80c7018c2a781bf0c31018e11e80630472157c2b0814c80cb2c9459784c9166d018e00980630a9e1862031c1c9039601645958b4d06a60d541a68b471696353c5a4405980b21cd4033405980c6019c004801d00b1018e03b806680b7112c720831f035206642a3878480b309e403b815e8033004400c8773094a019c188803501ba00dc42583f51451006600880370ee62ba2008c011006e3bd457440119dea016401a80dd094a00dc58a8a75109627540a88f97002208dc2f8860f05aa0af42fe837d01622c3400c820c80b300d406e8037002e321c58a8a751096054411b860f12dd00de01a801d019e19c42f9862d00b200dc02d806304e20372031c50f00b1016e023803700b2129400e80cf0ce218b402d80170a1e1454424881900ce39cc06a80df174220b201bc059008e1bbc0028037005e0d0c0498017008101660498047006a00ec02c882100c6252202cc03b006a011c00e80cf00d619bc02d806d0d2e210c64e8bb50ad2124c11c80c300ce019428d8059174220aa036c037008e00ec00b8c03004901ae17d80dc80cb00d43dc883307863e243f2405b80b60cfc00e405b808e00dc0028017003a024c067867b0c2a016c01280630fee211434b8bb50bfa148c05e4063800a00dc00b8063180601040174025800a00d404980250f720104490405b806a25e40498037000a005c02d8343005e010402380170d22148c27a806c80b7007406786710c5a024c03380471ce61b9410a850f106e06944164047803a016c10b804680b7011c15c80cf0cf21934338863d006e00d40aa81790f7e016c166811517be11342338bfb08e601945ee807113f20904035407186e614445708de9161101ae01f8aa9157e2b045768b7680cb033c33785150a1e1c7c55580dd1566))) (q (q (ReplayFast.packedGroup 6 0x4002884b003e0b44237801102a228a44ea8145022e0b5407a80f90c26004c32681bc8017000401a80dd000a212c00f82d108de0044209815114521e2c165800b057a0b3466081ad01ea03e41db8013014608142d08056801700042bf85fd17be1694058844d0a36000457f856f003e11d4325862100b200c45eb4005800200143c5800b00ee15e4007c4fb0029002e000801f0a2e239c0bc81ac800b04cc0008c25000209b40bc814c800300dc007800b025e111c0008005006a0aec01e400b803a00ec00080cf0ce217cc0264001806e106c007800b025e068c00e80cf0ce200042bf85f3031600946e380228017009c01b841b001e007420980210346065414781a10316033c33885f300b200d40008069005613c401485bf01ea37fc157800b0f72371c3f2400b800206bc01a80cf0ce217cc034867b0c2a1754016802f1b8e09645078a210a861514121800a805f0014000800f006a24845b1863e805b001401a800104ba1604490402b806e007406786710be617540078005006a0004050869b04ba160c49087b9121a076c0094029804206840ca8037004e148400e84f101361a7a013c0370836007414780210346062c06786710be6003c00280350002011402186970dae09745b38c28804300dc2238075003a033c33b8623007e104c02c80010052009c01c8020804f3da43aa835104121de2010c037088e0074209802901f600ac0dd802d00d600840e58026805b00dc00e828f007e01641f980af00ba0482010c0370056106c01b84f1003a06ec290802080570074147896480533f6400e4027803a00fc02c800f051e03347e6829880430a3c007800503aa06ec0298020801f01040138513005e01640138049000200b4015803700660c64190801d019e19dc32a86710be600fc1358035001e1af442d85bf1b8e0904762802901a623742b4849316ee0efc0448047094605a40c985dd0bc616ac39d8331099d00be0248001001e2212013c049000200145378b11003a033c013844d08f1009e01b8413004e001402480010056007401f803514aa254457c851311920cb45074027803a0fe401380010092012c58b8b0f006a25a42b58037003a033c338863d0cde013c0098d33078a144c2828f89005d013e01b801d005600cc1908319000201243bc85bf162e00d44b4802d019e19c430083cf040a01e451080f500e235dc46e404b80660164016802b006e0c1c00e80cf0cee188c01f84491a5e0ebc1a88deb03e62f7a019c04b006e1cac1e883cf005611245cc802b006e11247b480330ab6154c00e80510a4206ec6e581ed0311012e015803708923da4025829d07a21caa025c18b0092000400e80cf0ce217cc01a804a8093012401b402b800a00ac01b8df71169013601a80010316012e38b8dc71921010620d803680471d44511400b819e19bc31b86770caa00fc1358333099e10040db85cb010d000628a800100162db2000c2550002002c108812f0cca033a000c001001f37dc01b400b80b2095415480cf0ce218042f9803f0002003c287800b00aa284420986a914120c440b9400b8082143c007804b04aa0aa406786710be6000425285830fd21a744168dc70046062c04e82611fb2128c0054041809a0954086850f001e012c15480cf0ce217cc01f800114221d6410a8dcf159602841e7805a801f143c02082550552033c33885f30002003c3bf8dcf009d003e02082a9019e19c431680590dca012c12a85f3007e0004050800f1b8e017a007c0a100820aa4000818b001e0164000869d04723f6406180651091017e504804f08560c1c0b9404f8d521fa2020c04b055200fc252805f0a1e013c4f0857f00360104127405f8552033c33885f304aa373c0508dc7048204342b5804b087a19bc00084ad0b660efc7b3803700b71d7c046828f047203642e980c2809f10f403380008097095415480cf0ce217cc33780130096371c02784ad00bd013e12a82a9019e19c42f9804b0c02000402a862d00b2004c739803700da0aa412a80cf0ce2180407c8e1b03c20aa40008413019e19c42f982551b8e062c799805b0a1e106c0278af480db143c41284131059012e28782550552033c338803f00da02843bf818b000219dc025841300b219542f986fb1422096c2b5854304723f64513806f018501b600082a9007e033c33b804b0826016432a84f100da143c37d8a110ad608e47ec8a270186123c037c333056d01b600082a9007e033c33882550096111c0c58173060e2e64107803c80970aa406786710c5a01640098e73009501ae2238f6906750006002800080bf15ac1254001806a000415d80370a2a060c0354001870a145c12484a505520a0c0f38517006e016407383df0afe00d406786770caa19bc01f806f0be602b4287871d192215a424782411b8e373c0c8818d1f1202841df808909e22e4c03f85bf004201b402f807b0846028c33980c30a36191c2658331000101ee02c801302361efc465406f8ce2033c154406b842204bc0c580cf0ce217cc28b8de70439013620980368097143c504401f835a1e0402584430836005c1dd8ded003d012e589807b00fa0f3c0358847087a00d44b6806f14e200f415d8a250096373c02685f680fb01ac423843d00de00d44b68ae3015200f415d802315f63ac4512407b802601bc589803512da) (ReplayFast.packedGroup 3 0x23c00a84610025007606982650472040c0028513003900062878001003d00960008276804700043d240218002231200ec0010d91006e000888a8033000443c401580022332008c00110c1001e0008c24800b00040088005000e29d43c580a480230004002800714ea1e2c17f40058002007c0038a75000a05340d6801100c20062008c001029a100c0d6400b80020532003c001001600440038b1480230004514803501ba0014425815100222ba417380171eea1bac75885f300262bfc307846112010046005800500c5002e000801f19460004514800b162a106c000801b002600d406e8005109601cc574400b8016)) (q (ReplayFast.packedGroup 1 0x42001c015001e0034289800b000e006c00c80031f5209b400b852700261822007c015003a003c005401580ee0002009c021002e00d4012802316d2) (ReplayFast.packedGroup 0 0x3190e0014000800300ee0022001cef5000a00d400a80030a26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23507 : (runProg 6 (evenMask 217) (s23507,get4 s23507 0) p23507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h68 h76 h84 h93 h100 h108 h117 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23507 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4992 u100 100),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u54 Z1089 54),(R Z5543 u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z2213 u44 44),(R Z6856 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3591⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5227 u93 93),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1392,(R Z5661 u100 100),Z1392,Z1392⟩,⟨(R u108 Z2487 108),Z7096,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3875⟩,⟨⟨Z632,(R (R Z5328 u93 93) u100 100),Z632,Z632⟩,⟨(R u65 Z1701 65),Z5817,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2722 54),(R Z7692 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4428⟩,⟨⟨(R u65 Z851 65),Z5433,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,(R (R Z6738 u28 28) u68 68),Z1951,Z1951⟩,(R u121 Z3058 121),Z4688⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5015,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1165 71),(R Z5572 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6895,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3654⟩,⟨⟨Z440,(R Z5249 u100 100),Z440,Z440⟩,⟨(R u84 Z1438 84),(R Z5696 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2548 121),Z7155,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4116⟩,⟨⟨Z684,Z5346,Z684,Z684⟩,⟨Z1756,(R Z5970 u68 68),Z1756,Z1756⟩,⟨(R (R (R (R Z2850 u23 23) u39 39) u56 56) u63 63),(R Z7766 u28 28),(R (R (R (R Z2850 u23 23) u39 39) u56 56) u63 63),(R (R (R (R Z2850 u23 23) u39 39) u56 56) u63 63)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u84 Z902 84),Z5464,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2013 71),(R Z6772 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z3257 127),Z4932⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z5040,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u57 Z1242 57),Z5603,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2386 126),Z6944,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3739⟩,⟨⟨(R u76 Z480 76),Z5272,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R Z1578 u15 15) u23 23) u63 63),(R Z5739 u117 117),(R (R (R Z1578 u15 15) u23 23) u63 63),(R (R (R Z1578 u15 15) u23 23) u63 63)⟩,⟨(R Z2611 u118 118),Z7301,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4236⟩,⟨⟨(R u71 Z745 71),(R Z5369 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1817,Z6306,Z1817,Z1817⟩,(R u57 Z2941 57),Z4564⟩,⟨⟨Z969,(R Z5484 u117 117),Z969,Z969⟩,⟨(R u57 Z2086 57),(R Z6798 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5206,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1336,(R Z5628 u117 117),Z1336,Z1336⟩,⟨(R u127 Z2439 127),Z7056,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3824⟩,⟨⟨Z538,Z5301,Z538,Z538⟩,⟨Z1643,(R Z5775 u117 117),Z1643,Z1643⟩,⟨Z2665,Z7469,Z2665,Z2665⟩,(R Z4322 u100 100)⟩,⟨⟨(R u76 Z797 76),Z5397,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6717 u68 68),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u126 (R u121 Z2996 121) 126),Z4628⟩,⟨⟨Z1023,(R (R Z5517 u93 93) u117 117),Z1023,Z1023⟩,⟨Z2145,(R Z6830 u68 68),Z2145,Z2145⟩,Z3493,(R Z4971 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4997 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,(R (R Z5547 u93 93) u117 117),Z1110,Z1110⟩,⟨(R u108 Z2223 108),(R Z6863 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3609⟩,⟨⟨(R u1 Z396 1),(R (R Z5231 u93 93) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u76 Z1423 76),(R Z5667 u100 100),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 Z2498 108),Z7120,(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R Z4066 u93 93)⟩,⟨⟨(R Z650 u93 93),(R Z5332 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1714,(R Z5824 u117 117),Z1714,Z1714⟩,⟨(R u54 Z2729 54),(R Z7741 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4448⟩,⟨⟨Z859,(R Z5439 u117 117),Z859,Z859⟩,⟨Z1957,(R Z6743 u68 68),Z1957,Z1957⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4704⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5021,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),(R (R Z5582 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6922 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3703⟩,⟨⟨Z459,(R (R Z5254 u100 100) u117 117),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),Z5711,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2563,Z7170,Z2563,Z2563⟩,Z4204⟩,⟨⟨Z695,(R Z5352 u100 100),Z695,Z695⟩,⟨(R Z1760 u100 100),(R Z5986 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7801,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R u84 Z906 84),Z5468,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2021 71),(R (R Z6783 u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5047 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1251 57),Z5610,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2393 126),Z6975,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3759⟩,⟨⟨Z485,Z5279,Z485,Z485⟩,⟨(R u127 Z1589 127),(R Z5748 u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2632,(R Z7360 u28 28),Z2632,Z2632⟩,Z4248⟩,⟨⟨(R u71 Z751 71),Z5376,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1824,(R Z6542 u28 28),Z1824,Z1824⟩,(R u121 Z2949 121),Z4572⟩,⟨⟨(R u84 Z1001 84),Z5492,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2100 57),(R Z6807 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3425,Z4956⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5211,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1340,(R Z5634 u117 117),Z1340,Z1340⟩,⟨(R u127 Z2444 127),Z7062,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3837⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5313 u93 93),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1656 u128 128),(R Z5784 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2674,Z7504,Z2674,Z2674⟩,(R Z4354 u117 117)⟩,⟨⟨Z811,Z5403,Z811,Z811⟩,⟨(R Z1920 u117 117),(R (R Z6721 u28 28) u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3020 57),Z4644⟩,⟨⟨(R Z1070 u93 93),(R (R Z5525 u93 93) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6834 u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3503,(R (R Z4975 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5004,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1124 u118 118),(R (R Z5555 u93 93) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 Z2271 108),(R Z6876 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3616⟩,⟨⟨(R u65 Z418 65),Z5237,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1429 84),(R (R Z5676 u100 100) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2512 57),(R Z7130 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4084⟩,⟨⟨Z654,(R (R Z5336 u93 93) u117 117),Z654,Z654⟩,⟨Z1726,(R Z5839 u117 117),Z1726,Z1726⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7747 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4470 u100 100)⟩,⟨⟨Z884,(R (R Z5450 u100 100) u117 117),Z884,Z884⟩,⟨Z1968,(R Z6753 u68 68),Z1968,Z1968⟩,(R u108 Z3117 108),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5029,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1212 120),(R Z5591 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2344 u125 125),Z6927,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3712⟩,⟨⟨(R Z464 u12 12),Z5260,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 Z1541 126),Z5719,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2576,Z7240,Z2576,Z2576⟩,Z4212⟩,⟨⟨Z701,(R Z5358 u100 100),Z701,Z701⟩,⟨Z1768,(R Z6006 u68 68),Z1768,Z1768⟩,(R u120 Z2914 120),Z4514⟩,⟨⟨Z910,Z5474,Z910,Z910⟩,⟨Z2041,(R Z6787 u68 68),Z2041,Z2041⟩,Z3322,Z4942⟩⟩,⟨⟨⟨Z291,Z5195,Z291,Z291⟩,⟨(R u121 Z1276 121),Z5615,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),(R Z6994 u28 28),(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,Z3764⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z5286,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1606,Z5762,Z1606,Z1606⟩,⟨Z2642,Z7439,Z2642,Z2642⟩,Z4282⟩,⟨⟨Z774,Z5384,Z774,Z774⟩,⟨Z1831,Z6622,Z1831,Z1831⟩,(R u121 Z2955 121),Z4592⟩,⟨⟨(R u84 Z1011 84),(R Z5499 u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u121 Z2117 121),(R Z6813 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3445,Z4960⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),Z5215,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1363 u28 28),Z5641,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2463,(R Z7072 u28 28),Z2463,Z2463⟩,Z3859⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5317,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u1 Z1666 1),Z5794,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u84 Z2696 84),(R Z7633 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u1 Z823 1),Z5410,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z6726 u68 68),Z1925,Z1925⟩,(R u57 Z3033 57),(R Z4658 u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5532 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u108 Z2173 108),(R (R Z6841 u28 28) u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3563,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5008 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u118 118),(R Z5566 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2280 108),Z6890,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3632⟩,⟨⟨(R u65 Z427 65),Z5242,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5685 u100 100),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u121 Z2535 121),(R Z7136 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4102⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5342,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1743,Z5855,Z1743,Z1743⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7753 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4478 u100 100)⟩,⟨⟨(R u84 Z894 84),Z5456,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1976 u118 118),(R Z6759 u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3209 126),Z4927⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5034,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5599,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u126 Z2377 126),Z6938,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3722⟩,⟨⟨Z473,(R Z5264 u117 117),Z473,Z473⟩,⟨(R u126 Z1546 126),Z5732,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2596,Z7295,Z2596,Z2596⟩,Z4228⟩,⟨⟨(R u71 Z733 71),Z5364,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1813 u100 100),Z6070,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),Z4548⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5479,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u120 Z2064 120),(R Z6793 u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3337,Z4946⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5201,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5621 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2433 127),Z7009,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3787⟩,⟨⟨(R u76 Z525 76),Z5293,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5768,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2661,(R Z7450 u28 28),Z2661,Z2661⟩,(R Z4298 u117 117)⟩,⟨⟨(R u76 Z790 76),Z5391,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1843 u44 44),(R Z6713 u68 68),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u121 Z2962 121),(R Z4608 u117 117)⟩,⟨⟨(R u84 (R Z1019 u68 68) 84),(R Z5512 u93 93),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u121 Z2125 121),(R Z6820 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3456,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z5220,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1388,(R Z5654 u100 100),Z1388,Z1388⟩,⟨(R (R Z2479 u44 44) u64 64),Z7076,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3863⟩,⟨⟨Z609,Z5321,Z609,Z609⟩,⟨(R u65 Z1694 65),(R Z5803 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2703 120),(R Z7650 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,(R Z4404 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5421 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u54 Z1934 54),(R Z6732 u68 68),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u121 Z3048 121),Z4676⟩,⟨⟨(R u54 Z1080 54),(R Z5536 u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2189,(R (R Z6846 u28 28) u68 68),Z2189,Z2189⟩,Z3570,Z4986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4994 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u54 Z1095 54),(R Z5544 u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u108 Z2220 108),(R Z6858 u68 68),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3593⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R Z5228 u93 93),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1393,(R Z5664 u100 100),Z1393,Z1393⟩,⟨Z2489,(R Z7097 u28 28),Z2489,Z2489⟩,Z3881⟩,⟨⟨(R Z646 u93 93),(R Z5329 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1703 65),Z5818,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2723 54),(R Z7695 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4430⟩,⟨⟨(R u65 Z853 65),Z5434,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1952,(R Z6740 u68 68),Z1952,Z1952⟩,(R u121 Z3059 121),(R Z4694 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5016,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1167 71),(R (R Z5573 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z6899,Z2295,Z2295⟩,Z3656⟩,⟨⟨Z446,(R Z5250 u100 100),Z446,Z446⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5698 u100 100) u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2556 u117 117),Z7156,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4192⟩,⟨⟨Z686,Z5347,Z686,Z686⟩,⟨Z1757,(R Z5974 u68 68),Z1757,Z1757⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z7768 u28 28),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,(R Z4492 u100 100)⟩,⟨⟨(R u84 Z903 84),Z5465,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2016 71),(R Z6779 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5042,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1244 57),(R Z5604 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2388 126),Z6950,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3741⟩,⟨⟨(R u76 Z481 76),(R Z5273 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1585,Z5741,Z1585,Z1585⟩,⟨(R Z2612 u118 118),Z7302,(R Z2612 u118 118),(R Z2612 u118 118)⟩,(R Z4238 u117 117)⟩,⟨⟨(R u71 Z746 71),Z5371,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z6322,Z1819,Z1819⟩,(R u57 Z2946 57),Z4566⟩,⟨⟨(R u84 Z997 84),Z5486,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2089 57),(R Z6799 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3413,Z4953⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5208 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1337,Z5630,Z1337,Z1337⟩,⟨Z2440,(R Z7058 u28 28),Z2440,Z2440⟩,Z3830⟩,⟨⟨Z545,(R Z5303 u117 117),Z545,Z545⟩,⟨Z1646,Z5777,Z1646,Z1646⟩,⟨Z2666,Z7472,Z2666,Z2666⟩,Z4334⟩,⟨⟨Z800,Z5398,Z800,Z800⟩,⟨Z1899,(R Z6718 u68 68),Z1899,Z1899⟩,(R u126 (R u121 Z2997 121) 126),Z4630⟩,⟨⟨Z1032,(R Z5519 u93 93),Z1032,Z1032⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6831 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3498,(R Z4972 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4998 u100 100) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5549 u93 93),Z1114,Z1114⟩,⟨Z2233,(R Z6864 u68 68),Z2233,Z2233⟩,Z3613⟩,⟨⟨(R u1 Z398 1),(R Z5233 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1425 84),(R (R Z5668 u100 100) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2504 u128 128),Z7123,(R Z2504 u128 128),(R Z2504 u128 128)⟩,(R Z4068 u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z5333 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1720,Z5826,Z1720,Z1720⟩,⟨Z2735,(R Z7742 u28 28),Z2735,Z2735⟩,Z4452⟩,⟨⟨Z864,(R Z5444 u100 100),Z864,Z864⟩,⟨Z1961,(R Z6745 u68 68),Z1961,Z1961⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5023,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),(R Z5587 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6924,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3707⟩,⟨⟨Z460,(R Z5256 u100 100),Z460,Z460⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5713 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u54 Z2566 54),(R Z7178 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩,(R Z4206 u100 100)⟩,⟨⟨Z696,(R Z5355 u100 100),Z696,Z696⟩,⟨(R Z1761 u100 100),(R (R Z5990 u28 28) u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 Z2868 127),Z7810,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4500 u100 100) u117 117)⟩,⟨⟨Z907,(R Z5469 u117 117),Z907,Z907⟩,⟨(R u71 Z2022 71),(R Z6784 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3317,Z4939⟩⟩,⟨⟨⟨Z247,(R Z5052 u117 117),Z247,Z247⟩,⟨(R u121 Z1265 121),Z5611,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2394 126),(R Z6982 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3760⟩,⟨⟨Z486,(R Z5281 u117 117),Z486,Z486⟩,⟨(R u127 Z1597 127),(R Z5757 u117 117),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2634,(R Z7434 u28 28),Z2634,Z2634⟩,(R Z4260 u93 93)⟩,⟨⟨Z758,(R Z5378 u117 117),Z758,Z758⟩,⟨Z1825,(R Z6550 u28 28),Z1825,Z1825⟩,(R u121 Z2951 121),(R Z4576 u117 117)⟩,⟨⟨(R u84 Z1003 84),Z5494,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2105,(R (R Z6808 u28 28) u68 68),Z2105,Z2105⟩,Z3427,Z4957⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5212,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z5636,Z1341,Z1341⟩,⟨(R u127 Z2446 127),Z7063,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3840⟩,⟨⟨(R u76 Z584 76),Z5314,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1657 u128 128),Z5789,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2680,Z7513,Z2680,Z2680⟩,(R Z4356 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5404 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u117 117),(R Z6723 u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3021 57),Z4650⟩,⟨⟨(R Z1072 u117 117),(R (R Z5526 u93 93) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 Z2164 108),(R Z6837 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3505,(R Z4979 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5005,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1125 u118 118),(R Z5560 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6883 u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3618⟩,⟨⟨(R u65 Z421 65),Z5238,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1430 76),(R Z5681 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2518 57),(R Z7131 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4092⟩,⟨⟨Z657,(R Z5338 u93 93),Z657,Z657⟩,⟨Z1729,Z5841,Z1729,Z1729⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7748 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4472 u100 100)⟩,⟨⟨(R Z887 u20 20),(R Z5452 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1971 u118 118),(R (R Z6754 u28 28) u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z3119 u128 128),Z4924⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5030,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5592 u100 100),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z2345 u125 125),Z6934,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3713⟩,⟨⟨(R u76 Z467 76),Z5261,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1542 126),(R Z5721 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u54 Z2579 54),(R Z7252 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z4216⟩,⟨⟨Z702,(R (R Z5359 u100 100) u117 117),Z702,Z702⟩,⟨Z1773,(R Z6010 u68 68),Z1773,Z1773⟩,(R u120 Z2923 120),Z4524⟩,⟨⟨Z915,Z5475,Z915,Z915⟩,⟨(R u8 Z2048 8),(R Z6788 u68 68),(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3323,Z4943⟩⟩,⟨⟨⟨Z292,(R Z5196 u100 100),Z292,Z292⟩,⟨(R u121 Z1277 121),Z5618,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2429,(R Z6995 u28 28),Z2429,Z2429⟩,Z3776⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5288 u117 117),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5763,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2647,(R Z7445 u28 28),Z2647,Z2647⟩,Z4284⟩,⟨⟨(R u8 Z778 8),(R Z5386 u117 117),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1834,Z6634,Z1834,Z1834⟩,(R u121 Z2956 121),Z4594⟩,⟨⟨(R u84 Z1014 84),Z5501,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u121 Z2119 121),(R Z6816 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3451,Z4961⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z5216,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R Z1364 u28 28),(R Z5643 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7073,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3860⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5318,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u1 Z1672 1),Z5796,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2697 120),Z7634,(R u120 Z2697 120),(R u120 Z2697 120)⟩,(R Z4384 u93 93)⟩,⟨⟨(R u1 Z825 1),(R Z5413 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u54 Z1927 54),(R Z6729 u68 68),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u57 Z3034 57),(R Z4660 u117 117)⟩,⟨⟨Z1076,(R Z5533 u93 93),Z1076,Z1076⟩,⟨(R u108 Z2177 108),(R (R Z6842 u28 28) u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3564,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5010,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),(R Z5567 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6891 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3642⟩,⟨⟨(R u65 Z430 65),(R Z5243 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1435 84),(R Z5687 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2541 121),Z7145,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4104⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5343,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1744,(R Z5858 u117 117),Z1744,Z1744⟩,⟨Z2825,(R Z7754 u28 28),Z2825,Z2825⟩,(R Z4484 u100 100)⟩,⟨⟨Z897,Z5458,Z897,Z897⟩,⟨(R u71 Z2007 71),(R Z6762 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z4928⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 Z1223 120),Z5600,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2380 126),Z6939,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3733⟩,⟨⟨Z476,Z5266,Z476,Z476⟩,⟨(R Z1547 u93 93),Z5733,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2602,(R Z7297 u28 28),Z2602,Z2602⟩,Z4230⟩,⟨⟨(R u71 Z739 71),Z5366,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1814 u100 100),Z6074,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R u120 (R Z2930 u118 118) 120) u128 128),Z4558⟩,⟨⟨(R u84 Z945 84),Z5481,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u120 Z2070 120),(R Z6794 u68 68),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3339,Z4947⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5202,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5623,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2435 127),Z7015,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3789⟩,⟨⟨(R u76 Z529 76),(R Z5294 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1633,(R Z5770 u117 117),Z1633,Z1633⟩,⟨Z2662,(R Z7451 u28 28),Z2662,Z2662⟩,(R Z4300 u117 117)⟩,⟨⟨(R u76 Z791 76),Z5392,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1871,(R Z6714 u68 68),Z1871,Z1871⟩,(R u121 Z2963 121),Z4616⟩,⟨⟨(R u84 (R Z1020 u68 68) 84),(R Z5513 u93 93),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u121 Z2126 121),(R Z6822 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3458,(R (R Z4967 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5222 u93 93),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1389,(R Z5655 u100 100),Z1389,Z1389⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7077,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3864⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5322,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u65 Z1695 65),Z5805,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z7671,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5424 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u54 Z1936 54),(R Z6733 u68 68),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4678 u117 117)⟩,⟨⟨Z1082,(R Z5537 u93 93),Z1082,Z1082⟩,⟨Z2200,(R (R Z6847 u28 28) u68 68),Z2200,Z2200⟩,Z3572,(R Z4987 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4995 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R Z5545 u93 93),Z1103,Z1103⟩,⟨(R u108 Z2221 108),(R Z6861 u68 68),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3595⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5229 u93 93),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1421,(R Z5665 u100 100),Z1421,Z1421⟩,⟨(R u108 Z2491 108),(R Z7108 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z4056⟩,⟨⟨Z647,(R Z5330 u93 93),Z647,Z647⟩,⟨(R u65 Z1704 65),(R Z5819 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2725 54),Z7710,(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z4432⟩,⟨⟨(R u65 Z854 65),Z5437,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,(R Z6741 u68 68),Z1954,Z1954⟩,(R u121 Z3060 121),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5017 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),(R Z5575 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z6902,Z2310,Z2310⟩,Z3663⟩,⟨⟨Z450,(R Z5252 u100 100),Z450,Z450⟩,⟨Z1461,(R (R Z5703 u100 100) u117 117),Z1461,Z1461⟩,⟨Z2560,Z7164,Z2560,Z2560⟩,Z4196⟩,⟨⟨Z692,(R Z5348 u117 117),Z692,Z692⟩,⟨Z1758,(R Z5978 u68 68),Z1758,Z1758⟩,⟨(R u120 Z2858 120),Z7797,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4494 u100 100)⟩,⟨⟨(R u84 Z904 84),Z5466,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2018 71),(R Z6780 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4935⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5043 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),Z5608,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2390 126),Z6963,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3756⟩,⟨⟨(R u76 Z482 76),Z5275,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u127 Z1586 127),(R Z5743 u117 117),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2620,(R Z7355 u28 28),Z2620,Z2620⟩,(R Z4240 u117 117)⟩,⟨⟨(R u71 Z748 71),Z5374,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,(R Z6494 u28 28),Z1821,Z1821⟩,(R u57 Z2947 57),Z4568⟩,⟨⟨(R u84 Z998 84),Z5488,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2095 57),(R Z6804 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3417,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5209,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1338,Z5632,Z1338,Z1338⟩,⟨(R u127 Z2441 127),Z7060,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3833⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5305,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1654 u128 128),(R Z5779 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2668,Z7481,Z2668,Z2668⟩,Z4342⟩,⟨⟨(R u76 Z803 76),(R Z5399 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1902,(R Z6719 u68 68),Z1902,Z1902⟩,(R u126 (R u121 Z2998 121) 126),Z4632⟩,⟨⟨Z1041,(R (R Z5521 u93 93) u100 100),Z1041,Z1041⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6832 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3500,(R Z4973 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5000 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1116,(R Z5552 u93 93),Z1116,Z1116⟩,⟨Z2241,(R Z6867 u68 68),Z2241,Z2241⟩,Z3614⟩,⟨⟨(R u1 Z402 1),(R Z5235 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u76 Z1426 76),(R Z5670 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2507,Z7127,Z2507,Z2507⟩,(R Z4074 u100 100)⟩,⟨⟨Z652,(R Z5334 u93 93),Z652,Z652⟩,⟨Z1723,(R Z5833 u117 117),Z1723,Z1723⟩,⟨Z2738,(R Z7743 u28 28),Z2738,Z2738⟩,(R Z4456 u117 117)⟩,⟨⟨Z873,(R Z5446 u100 100),Z873,Z873⟩,⟨Z1963,(R Z6746 u68 68),Z1963,Z1963⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4921⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5025 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),(R Z5588 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6925,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R Z461 u12 12),Z5258,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5715,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u54 Z2567 54),(R Z7192 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R Z4208 u100 100)⟩,⟨⟨Z699,(R Z5356 u100 100),Z699,Z699⟩,⟨(R Z1762 u100 100),(R Z5998 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2910 120),Z7825,(R u120 Z2910 120),(R u120 Z2910 120)⟩,(R Z4506 u100 100)⟩,⟨⟨Z908,Z5471,Z908,Z908⟩,⟨(R u71 Z2023 71),(R Z6785 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319,(R Z4940 u100 100)⟩⟩,⟨⟨⟨Z267,Z5193,Z267,Z267⟩,⟨(R u121 Z1270 121),Z5612,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2401,Z6983,Z2401,Z2401⟩,Z3762⟩,⟨⟨Z491,Z5283,Z491,Z491⟩,⟨(R u127 Z1598 127),Z5759,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2635,Z7436,Z2635,Z2635⟩,(R Z4266 u100 100)⟩,⟨⟨(R u8 Z772 8),Z5380,(R u8 Z772 8),(R u8 Z772 8)⟩,⟨Z1828,(R Z6562 u28 28),Z1828,Z1828⟩,(R u121 Z2952 121),Z4584⟩,⟨⟨(R u84 Z1007 84),(R Z5495 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2112 121),(R Z6809 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3428,Z4958⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5213,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,Z5638,Z1355,Z1355⟩,⟨Z2449,Z7070,Z2449,Z2449⟩,Z3854⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5315 u100 100),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1658 u128 128),Z5790,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2693 120),(R Z7568 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z4362⟩,⟨⟨(R u1 Z817 1),Z5406,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u117 117),(R Z6724 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3022 57),Z4654⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 Z2166 108),(R (R Z6839 u28 28) u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3519,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5006,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u118 118),(R (R Z5562 u93 93) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6886,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3619⟩,⟨⟨(R u65 Z422 65),Z5239,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1431 84),(R Z5682 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2524 57),(R Z7132 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4098⟩,⟨⟨Z663,(R Z5340 u100 100),Z663,Z663⟩,⟨Z1732,(R Z5848 u117 117),Z1732,Z1732⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7749 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u84 Z891 84),Z5454,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1974 u118 118),(R Z6756 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3205 126),(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5031,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1217 120),(R (R Z5594 u100 100) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2346 u125 125),Z6935,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3715⟩,⟨⟨(R u76 Z469 76),Z5262,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u126 Z1544 126),Z5725,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2584 u58 58),(R Z7255 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4220⟩,⟨⟨Z703,(R Z5361 u100 100),Z703,Z703⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z6022 u68 68),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R (R u120 (R Z2925 u118 118) 120) u128 128),Z4530⟩,⟨⟨Z917,Z5476,Z917,Z917⟩,⟨Z2058,(R Z6791 u68 68),Z2058,Z2058⟩,Z3325,Z4944⟩⟩,⟨⟨⟨Z293,Z5197,Z293,Z293⟩,⟨(R Z1282 u93 93),Z5619,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u127 Z2430 127),(R Z6996 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3780⟩,⟨⟨(R u76 Z522 76),Z5290,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5764 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R Z7446 u28 28),Z2651,Z2651⟩,Z4288⟩,⟨⟨(R u76 Z785 76),Z5388,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1837,Z6646,Z1837,Z1837⟩,(R u121 Z2957 121),Z4600⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),(R Z5504 u117 117),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u121 Z2121 121),(R Z6818 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3452,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z5217,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1379,(R Z5648 u117 117),Z1379,Z1379⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7074,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3861⟩,⟨⟨Z599,Z5319,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5798 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z7645 u28 28),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,(R Z4396 u93 93)⟩,⟨⟨(R u1 Z827 1),(R Z5418 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1928,(R Z6730 u68 68),Z1928,Z1928⟩,(R u127 (R u121 Z3045 121) 127),Z4666⟩,⟨⟨Z1077,(R Z5534 u93 93),Z1077,Z1077⟩,⟨Z2180,(R (R Z6843 u28 28) u68 68),Z2180,Z2180⟩,Z3566,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5013,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),(R (R Z5568 u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6892,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3644⟩,⟨⟨(R u65 Z431 65),(R Z5247 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1436 76),(R (R Z5689 u100 100) u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u121 Z2542 121),Z7150,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4108 u117 117)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5344,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1746,(R Z5864 u117 117),Z1746,Z1746⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),(R Z7757 u28 28),(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,(R Z4486 u100 100)⟩,⟨⟨Z899,Z5459,Z899,Z899⟩,⟨(R u71 Z2010 71),(R Z6764 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z3255 127),Z4929⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5601,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u126 Z2382 126),Z6940,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3735⟩,⟨⟨(R u76 Z478 76),Z5270,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1553,(R Z5734 u117 117),Z1553,Z1553⟩,⟨(R Z2607 u118 118),Z7299,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z4232⟩,⟨⟨(R u71 Z740 71),Z5367,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1815 u100 100),Z6094,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z2939 57),Z4560⟩,⟨⟨(R u84 Z948 84),Z5482,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z6795 u68 68),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,Z3341,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z5203,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5625,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2437 127),Z7020,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3821⟩,⟨⟨Z532,Z5298,Z532,Z532⟩,⟨Z1635,Z5772,Z1635,Z1635⟩,⟨Z2663,Z7461,Z2663,Z2663⟩,Z4306⟩,⟨⟨Z794,(R Z5393 u117 117),Z794,Z794⟩,⟨Z1879,(R Z6715 u68 68),Z1879,Z1879⟩,(R (R u121 Z2964 121) u125 125),Z4622⟩,⟨⟨(R u84 (R Z1021 u68 68) 84),(R Z5514 u93 93),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R u121 Z2128 121),(R Z6824 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3488,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R Z5224 u93 93),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1390,(R Z5657 u100 100),Z1390,Z1390⟩,⟨(R u108 Z2481 108),Z7079,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3866⟩,⟨⟨Z626,(R Z5323 u117 117),Z626,Z626⟩,⟨(R u65 Z1698 65),Z5809,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u84 Z2707 84),(R Z7689 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5425 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,(R Z6735 u68 68),Z1937,Z1937⟩,(R u127 (R u121 Z3056 121) 127),(R Z4680 u117 117)⟩,⟨⟨(R u54 Z1083 54),(R (R Z5538 u93 93) u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2207,(R Z6849 u68 68),Z2207,Z2207⟩,Z3579,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4996 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R Z5546 u93 93),Z1105,Z1105⟩,⟨(R u108 Z2222 108),(R Z6862 u68 68),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3596⟩,⟨⟨(R u1 Z389 1),(R Z5230 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1422 84),(R Z5666 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2493 108),(R Z7118 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z4060⟩,⟨⟨(R Z649 u93 93),(R Z5331 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1712,Z5821,Z1712,Z1712⟩,⟨(R u54 Z2726 54),(R Z7739 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4436⟩,⟨⟨(R u65 Z856 65),Z5438,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1955,(R Z6742 u68 68),Z1955,Z1955⟩,Z3071,Z4702⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5019,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R (R Z5577 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6920,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3668⟩,⟨⟨Z457,(R Z5253 u100 100),Z457,Z457⟩,⟨(R (R Z1469 u30 30) u61 61),Z5710,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u54 Z2561 54),Z7165,(R u54 Z2561 54),(R u54 Z2561 54)⟩,(R Z4200 u93 93)⟩,⟨⟨Z693,Z5350,Z693,Z693⟩,⟨(R Z1759 u100 100),(R Z5982 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7798,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,(R Z4496 u100 100)⟩,⟨⟨(R u84 Z905 84),Z5467,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2019 71),(R Z6782 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4937⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5045,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1250 57),Z5609,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2391 126),Z6973,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3757⟩,⟨⟨Z484,Z5278,Z484,Z484⟩,⟨(R u127 Z1588 127),Z5745,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2623,(R Z7357 u28 28),Z2623,Z2623⟩,Z4246⟩,⟨⟨(R u71 Z749 71),Z5375,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R Z6538 u28 28),Z1822,Z1822⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4570⟩,⟨⟨(R u84 Z1000 84),(R Z5490 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u57 Z2097 57),(R Z6806 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3424,Z4955⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5210 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1339,Z5633,Z1339,Z1339⟩,⟨(R u127 Z2443 127),Z7061,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3835⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5308 u117 117),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1655 u128 128),Z5781,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2669,Z7503,Z2669,Z2669⟩,Z4352⟩,⟨⟨(R Z808 u72 72),Z5401,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1908,(R Z6720 u68 68),Z1908,Z1908⟩,Z3018,(R Z4636 u117 117)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5522 u93 93) u100 100),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6833 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3501,(R Z4974 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5003,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,(R Z5553 u93 93),Z1119,Z1119⟩,⟨(R u108 Z2269 108),(R Z6868 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3615⟩,⟨⟨(R u1 Z405 1),Z5236,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5674 u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u57 Z2509 57),(R Z7129 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4082⟩,⟨⟨Z653,(R Z5335 u93 93),Z653,Z653⟩,⟨Z1724,Z5838,Z1724,Z1724⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7746 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4464⟩,⟨⟨Z882,(R Z5448 u100 100),Z882,Z882⟩,⟨Z1965,(R Z6749 u68 68),Z1965,Z1965⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4922⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5027,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z5590 u100 100),Z1182,Z1182⟩,⟨(R Z2342 u125 125),Z6926,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3710⟩,⟨⟨(R Z462 u12 12),Z5259,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1539 126),Z5718,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2572 54),Z7197,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z4210⟩,⟨⟨Z700,(R Z5357 u100 100),Z700,Z700⟩,⟨(R Z1764 u100 100),(R Z6002 u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u120 Z2911 120),(R Z4508 u100 100)⟩,⟨⟨Z909,Z5473,Z909,Z909⟩,⟨Z2030,(R Z6786 u68 68),Z2030,Z2030⟩,Z3321,Z4941⟩⟩,⟨⟨⟨Z290,(R Z5194 u93 93),Z290,Z290⟩,⟨(R u121 Z1271 121),(R Z5613 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2402,(R Z6993 u28 28),Z2402,Z2402⟩,Z3763⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5285,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R Z1600 u93 93),Z5761,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2637,Z7437,Z2637,Z2637⟩,Z4272⟩,⟨⟨(R u8 Z773 8),Z5383,(R u8 Z773 8),(R u8 Z773 8)⟩,⟨Z1830,Z6602,Z1830,Z1830⟩,(R u121 Z2953 121),Z4590⟩,⟨⟨(R u84 Z1009 84),Z5497,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u121 Z2115 121),(R Z6811 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3430,Z4959⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5214,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z5639 u117 117),Z1358,Z1358⟩,⟨Z2454,Z7071,Z2454,Z2454⟩,Z3858⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5316,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u1 Z1663 1),Z5791,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,(R Z7595 u28 28),Z2694,Z2694⟩,Z4364⟩,⟨⟨(R u1 Z821 1),(R Z5408 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1924,(R Z6725 u68 68),Z1924,Z1924⟩,(R u57 Z3032 57),Z4656⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5530 u93 93) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2171,(R (R Z6840 u28 28) u68 68),Z2171,Z2171⟩,Z3521,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5007,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u118 118),(R Z5564 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6889,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3620⟩,⟨⟨(R u65 Z424 65),Z5241,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1432 76),(R (R Z5683 u100 100) u117 117),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u57 Z2525 57),(R Z7135 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4100⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5341,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1735,(R Z5853 u117 117),Z1735,Z1735⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7752 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4476 u100 100)⟩,⟨⟨(R u84 Z892 84),Z5455,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1975 u118 118),(R Z6757 u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3206 126),Z4926⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5032 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1219 84),Z5598,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2347 u125 125),(R Z6936 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3716⟩,⟨⟨(R u76 Z470 76),Z5263,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1545 126),(R Z5728 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2589,Z7270,Z2589,Z2589⟩,Z4224⟩,⟨⟨Z704,Z5363,Z704,Z704⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z6026 u68 68),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z4540 u117 117)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5477 u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u120 Z2059 120),(R Z6792 u68 68),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3333,Z4945⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5198,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1288,Z5620,Z1288,Z1288⟩,⟨Z2431,(R Z6999 u28 28),Z2431,Z2431⟩,Z3784⟩,⟨⟨(R u76 Z523 76),Z5292,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5766,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2660,(R Z7448 u28 28),Z2660,Z2660⟩,Z4292⟩,⟨⟨Z788,Z5390,Z788,Z788⟩,⟨(R Z1839 u44 44),Z6682,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u121 Z2961 121),Z4604⟩,⟨⟨(R u84 Z1018 84),(R Z5511 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u121 Z2123 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3454,Z4964⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5218 u117 117),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1386,(R Z5653 u100 100),Z1386,Z1386⟩,⟨(R (R Z2478 u46 46) u64 64),Z7075,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3862⟩,⟨⟨Z605,Z5320,Z605,Z605⟩,⟨(R u65 Z1692 65),Z5802,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2701 84),(R Z7646 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4400 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5420 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z6731 u68 68),Z1931,Z1931⟩,(R u121 Z3046 121),Z4674⟩,⟨⟨Z1079,(R Z5535 u93 93),Z1079,Z1079⟩,⟨Z2187,(R (R Z6845 u28 28) u68 68),Z2187,Z2187⟩,Z3569,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5014,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),(R Z5570 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6894,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3651⟩,⟨⟨Z436,(R Z5248 u100 100),Z436,Z436⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5694 u100 100) u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u121 Z2547 121),Z7153,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4114⟩,⟨⟨Z681,Z5345,Z681,Z681⟩,⟨Z1755,(R Z5954 u68 68),Z1755,Z1755⟩,⟨(R (R (R (R Z2849 u23 23) u39 39) u56 56) u63 63),(R Z7761 u28 28),(R (R (R (R Z2849 u23 23) u39 39) u56 56) u63 63),(R (R (R (R Z2849 u23 23) u39 39) u56 56) u63 63)⟩,(R Z4488 u100 100)⟩,⟨⟨(R u84 Z901 84),(R Z5460 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2012 71),(R (R Z6769 u28 28) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3256 127),Z4931⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5038 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),Z5602,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2384 126),Z6941,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3737⟩,⟨⟨(R u76 Z479 76),Z5271,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1554,Z5738,Z1554,Z1554⟩,⟨(R Z2608 u118 118),Z7300,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z4234⟩,⟨⟨(R u71 Z742 71),Z5368,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1816 u100 100),Z6138,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z2940 57),Z4562⟩,⟨⟨(R u84 Z952 84),Z5483,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2083,(R (R Z6796 u28 28) u68 68),Z2083,Z2083⟩,Z3351,Z4950⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5204 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1331,Z5626,Z1331,Z1331⟩,⟨Z2438,Z7025,Z2438,Z2438⟩,Z3823⟩,⟨⟨Z535,(R Z5299 u117 117),Z535,Z535⟩,⟨Z1640,Z5774,Z1640,Z1640⟩,⟨Z2664,Z7466,Z2664,Z2664⟩,Z4308⟩,⟨⟨(R u76 Z796 76),Z5395,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z6716 u68 68),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u126 (R u121 Z2992 121) 126),Z4624⟩,⟨⟨(R u84 (R Z1022 u68 68) 84),(R Z5515 u93 93),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z2136,(R (R Z6829 u28 28) u68 68),Z2136,Z2136⟩,Z3491,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R Z5225 u93 93),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1391,(R (R Z5659 u100 100) u117 117),Z1391,Z1391⟩,⟨(R u108 Z2485 108),Z7088,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3868⟩,⟨⟨Z629,(R Z5327 u93 93),Z629,Z629⟩,⟨(R u65 Z1700 65),(R Z5812 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z7690 u28 28),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,(R Z4422 u100 100)⟩,⟨⟨(R u65 Z849 65),(R (R Z5427 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u54 Z1940 54),(R Z6737 u68 68),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u127 (R u121 Z3057 121) 127),Z4686⟩,⟨⟨Z1088,(R Z5540 u93 93),Z1088,Z1088⟩,⟨(R Z2210 u44 44),(R Z6851 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3589,(R Z4991 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23507 ok23507)
