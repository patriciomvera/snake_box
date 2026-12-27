import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s19307 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080414772) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 1130512368188047382) (lf 24741897609229) (lf 24741897609229)) (lf 9076798002144061571270) (lf 3473749)) (node (node (lf 385055) (lf 8855491099955487916090) (lf 385055) (lf 385055)) (node (lf 4362526773) (lf 1130522265135022122) (lf 4362526773) (lf 4362526773)) (lf 65428391780391) (lf 12214255627)) (node (node (lf 85231410240267290920763402) (lf 9150666041026793046100) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 7969885227341442498568) (lf 13624713411) (lf 13624713411)) (lf 1007699) (lf 131951865233436)) (node (node (lf 55528894341157) (lf 1130485978969063432) (lf 55528894341157) (lf 55528894341157)) (lf 112713566560397) (lf 3178761) (lf 7527136367765052981292))) (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 1130517866014703642) (lf 3154468903) (lf 3154468903)) (lf 15101272279) (lf 3506533)) (node (node (lf 10134659219) (lf 1053947873035239488) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115739) (lf 1130514569895690302) (lf 34638576115739) (lf 34638576115739)) (lf 991335) (lf 1008923970718318603)) (node (node (lf 10478020867438799962132) (lf 15033172058) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 954875284410613892) (lf 7010483405318030360596) (lf 954875284410613892) (lf 954875284410613892)) (lf 1859795) (lf 9150422822457658785832)) (node (node (lf 88858040197222780681601030) (lf 1130517864806744072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1827019) (lf 3211543) (lf 11543461932))) (node (node (node (lf 13221666949) (lf 9150593966940080570422) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 1103500666699710496) (lf 12282405043) (lf 12282405043)) (lf 14832738461) (lf 3375485)) (node (node (lf 12147925125) (lf 8855392030659290234956) (lf 12147925125) (lf 12147925125)) (node (lf 4362575917) (lf 1103500669249847366) (lf 4362575917) (lf 4362575917)) (lf 13355992207350703931434) (lf 8264898035527627112476)) (node (node (lf 4228112407) (lf 9150639026026098540640) (lf 4228112407) (lf 4228112407)) (node (lf 5436399625) (lf 972865486348222496) (lf 5436399625) (lf 5436399625)) (lf 16577781943) (lf 123156577386536)) (node (node (lf 2751782921) (lf 1130517865075179532) (lf 2751782921) (lf 2751782921)) (lf 5839167571) (lf 3162411) (lf 8855256909476329340980))) (node (node (node (lf 42334217805837) (lf 9150449853951027707962) (lf 42334217805837) (lf 42334217805837)) (node (lf 134152566636692) (lf 1130534359360454692) (lf 134152566636692) (lf 134152566636692)) (lf 1013430876934635680) (lf 94564040146955)) (node (node (lf 14563860629) (lf 136353133035596) (lf 14563860629) (lf 14563860629)) (node (lf 4362592317) (lf 7674521149379438624776) (lf 4362592317) (lf 4362592317)) (lf 132507192090855) (lf 9150422815860589019164)) (node (node (lf 6644097059) (lf 9150666050922397696102) (lf 6644097059) (lf 6644097059)) (node (lf 12175328511995280900106) (lf 7305793463174249873470) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2056413) (lf 810742496966901804)) (node (node (lf 1400875) (lf 1130512368053829652) (lf 1400875) (lf 1400875)) (lf 9003002018649834406084) (lf 3244351) (lf 7896161325630509187124)))) (node (node (node (node (lf 548871) (lf 128654940913716) (lf 548871) (lf 548871)) (node (lf 11068316684945203691532) (lf 1130522263792844822) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 9076798002144061472918) (lf 3359067)) (node (node (lf 3288473613) (lf 136351925076026) (lf 3288473613) (lf 3288473613)) (node (lf 8120705079) (lf 134703328297008) (lf 8120705079) (lf 8120705079)) (lf 135805189808295) (lf 1008908577555300359)) (node (node (lf 85232590957989897410068490) (lf 1117010363385856086) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 7010456379322219577356) (lf 14161600707) (lf 14161600707)) (lf 2023669) (lf 9150359772062875484200)) (node (node (lf 99517145063587) (lf 1103472077786349576) (lf 99517145063587) (lf 99517145063587)) (lf 121509793800333) (lf 3178765) (lf 8633941012189639344172))) (node (node (node (lf 4630585349) (lf 954863183272247350) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 1103472079396962336) (lf 7449468967) (lf 7449468967)) (lf 16711950553) (lf 3539307)) (node (node (lf 12013723795) (lf 1035933474257403968) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1130522266477199422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 925797) (lf 123152013983755)) (node (node (lf 86322065875085) (lf 1053968763756265562) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 8191093041535610290198) (lf 1630279) (lf 1630279)) (lf 991349) (lf 105564391079976)) (node (node (lf 127005875314855) (lf 1130484879725854732) (lf 127005875314855) (lf 127005875314855)) (lf 1958111) (lf 3195163) (lf 1116987273641754668))) (node (node (node (lf 319495) (lf 1080963973644058678) (lf 319495) (lf 319495)) (node (lf 12550856883) (lf 1130496975964553252) (lf 12550856883) (lf 12550856883)) (lf 53332690001951) (lf 3506557)) (node (node (lf 117110136283269) (lf 13690945612) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094009373) (lf 1130525565817438282) (lf 4094009373) (lf 4094009373)) (lf 9224435015574619766954) (lf 774704904525938716)) (node (node (lf 53330676293661) (lf 136354475212896) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973352517) (lf 8191102056431446442020) (lf 5973352517) (lf 5973352517)) (lf 991321) (lf 11275108392)) (node (node (lf 3288670245) (lf 1130534357749841932) (lf 3288670245) (lf 3288670245)) (lf 6107619411) (lf 3506477) (lf 837768493448773684))) (node (node (node (lf 81000834017453136398098442) (lf 954865382295502906) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3691307031) (lf 1130512369261789222) (lf 3691307031) (lf 3691307031)) (lf 15504007363) (lf 1080958476085461003)) (node (node (lf 10805747849) (lf 1117009263874228308) (lf 10805747849) (lf 10805747849)) (node (lf 35738356162593) (lf 7969741112153366380552) (lf 35738356162593) (lf 35738356162593)) (lf 131957436268774) (lf 9150449837458353291292)) (node (node (lf 15235063971) (lf 131957099724906) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 7674737351848366751806) (lf 129206375243971) (lf 129206375243971)) (lf 137455329968348) (lf 9150395803058917769260)) (node (node (lf 90068884478223274941366282) (lf 1103500665894404116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9003002018649834291348) (lf 3506497) (lf 9150548929844295155764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084387493895012302902) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119165653132) (lf 1130493676758532122) (lf 95119165653132) (lf 95119165653132)) (lf 5973401685) (lf 3277151)) (node (node (lf 5435957257) (lf 8265096213702441074752) (lf 5435957257) (lf 5435957257)) (node (lf 8120606761) (lf 134704133701680) (lf 8120606761) (lf 8120606761)) (lf 1108012517094375590) (lf 12885426187)) (node (node (lf 12483526811) (lf 14362116182) (lf 12483526811) (lf 12483526811)) (node (lf 8338874188302428700867) (lf 7453223273088327909388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2007219) (lf 9150395800859894513704)) (node (node (lf 99517413499013) (lf 134699301601288) (lf 99517413499013) (lf 99517413499013)) (lf 8707854109071898132620) (lf 3162383) (lf 112161729380396))) (node (node (node (lf 9463472261) (lf 9150548930943806783542) (lf 9463472261) (lf 9463472261)) (node (lf 91880723694654925561987088) (lf 137999447097376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12765696389844703002698) (lf 3457393)) (node (node (lf 1220629) (lf 12885721152) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 1103496271069052996) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 827433) (lf 131948912345099)) (node (node (lf 990878240020267148) (lf 1117021358502264922) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044291) (lf 7969849206241004863510) (lf 127008023044291) (lf 127008023044291)) (lf 2040053) (lf 116559507521576)) (node (node (lf 126456052383911) (lf 1130493675819008012) (lf 126456052383911) (lf 126456052383911)) (lf 62128917192781) (lf 3178785) (lf 9150638997438796218412))) (node (node (node (lf 9740061023700435124228) (lf 128655075131446) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550824083) (lf 1103489671851704356) (lf 12550824083) (lf 12550824083)) (lf 1843297) (lf 85768618082315)) (node (node (lf 10256632915856606773254) (lf 1035940071327170636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732417495893935505438) (lf 1103512764549021776) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15906726061) (lf 9150395794262824747036)) (node (node (lf 12953329821) (lf 15435874404) (lf 12953329821) (lf 12953329821)) (node (lf 565257) (lf 7305766428382346068006) (lf 565257) (lf 565257)) (lf 2056315) (lf 8855491090059883266088)) (node (node (lf 401449) (lf 1103469879568367636) (lf 401449) (lf 401449)) (lf 14430134467) (lf 3309873) (lf 8265006135112823734324))) (node (node (node (lf 112161729912964) (lf 1116994970223067194) (lf 112161729912964) (lf 112161729912964)) (node (lf 65425170161703) (lf 1130525563401519142) (lf 65425170161703) (lf 65425170161703)) (lf 6778560549) (lf 864790088797028363)) (node (node (lf 87970997764232) (lf 1035944469373681748) (lf 87970997764232) (lf 87970997764232)) (node (lf 1581246) (lf 7231979435594699227144) (lf 1581246) (lf 1581246)) (lf 7583965233) (lf 117658213859356)) (node (node (lf 12013887651) (lf 137999850315814) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 7674737355146901635140) (lf 44535388921869) (lf 44535388921869)) (lf 3252619) (lf 8633895976193365557292)) (node (node (lf 102266125508770) (lf 1130488178931875862) (lf 102266125508770) (lf 102266125508770)) (lf 65427317907527) (lf 3195211) (lf 12080332852)))) (node (node (node (node (lf 1335443) (lf 7896071254737473241142) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 1130507970409906202) (lf 3288719403) (lf 3288719403)) (lf 8120901717) (lf 3490145)) (node (node (lf 1204243) (lf 963875880085143616) (lf 1204243) (lf 1204243)) (node (lf 1405189058732654632) (lf 138003205521456) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 8121016421) (lf 1080976068271767563)) (node (node (lf 18143888236565) (lf 9150666042126304673878) (lf 18143888236565) (lf 18143888236565)) (node (lf 6778691653) (lf 7231979437793722482700) (lf 6778691653) (lf 6778691653)) (lf 2023603) (lf 9150404808059149271080)) (node (node (lf 810740302977712260) (lf 1103490769484300296) (lf 810740302977712260) (lf 810740302977712260)) (lf 1712327) (lf 3293455) (lf 8634040091381441675308))) (node (node (node (lf 10000375941) (lf 12214550582) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 1130512368859136032) (lf 1466419) (lf 1466419)) (lf 15101305037) (lf 3252619)) (node (node (lf 99516339626131) (lf 128655746220096) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124085) (lf 1130534361507938372) (lf 4094124085) (lf 4094124085)) (lf 991273) (lf 15704342539)) (node (node (lf 4228128799) (lf 1117015860944076896) (lf 4228128799) (lf 4228128799)) (node (lf 581701) (lf 7231979445490303877146) (lf 581701) (lf 581701)) (lf 16712130791) (lf 1035920280117788712)) (node (node (lf 2751782949) (lf 1130507969470382092) (lf 2751782949) (lf 2751782949)) (lf 16175079633) (lf 3211559) (lf 136350985551916))) (node (node (node (lf 221195) (lf 864793389076840506) (lf 221195) (lf 221195)) (node (lf 99517816152213) (lf 1103496268921569316) (lf 99517816152213) (lf 99517816152213)) (lf 123710025113761) (lf 11274616843)) (node (node (lf 14429905047) (lf 8855473095452583051340) (lf 14429905047) (lf 14429905047)) (node (lf 12886466746) (lf 1130534362850115672) (lf 12886466746) (lf 12886466746)) (lf 1080994218401956012) (lf 7084387479601361141788)) (node (node (lf 123158188531868) (lf 16107044964) (lf 123158188531868) (lf 123158188531868)) (node (lf 1663051) (lf 7231979454286396899370) (lf 1663051) (lf 1663051)) (lf 2056427) (lf 131952670539816)) (node (node (lf 92919873962120) (lf 137998641790996) (lf 92919873962120) (lf 92919873962120)) (lf 12544308436063486623812) (lf 3211577) (lf 9150449850652492824628))) (node (node (node (lf 139271) (lf 12483067962) (lf 139271) (lf 139271)) (node (lf 1107989974220161190) (lf 1130507971483648042) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7449927719) (lf 1116991671687872519)) (node (node (lf 118757994430600) (lf 14227898452) (lf 118757994430600) (lf 118757994430600)) (node (lf 1597507) (lf 7305793433487435923464) (lf 1597507) (lf 1597507)) (lf 132507124990160) (lf 9150620974244193681436)) (node (node (lf 55528894275619) (lf 138003608412254) (lf 55528894275619) (lf 55528894275619)) (lf 1495237412451287052) (lf 3318163) (lf 7527109346167288709164)) (node (node (lf 128655344099490) (lf 1130496975025029142) (lf 128655344099490) (lf 128655344099490)) (lf 122610110881943) (lf 3539277) (lf 123157382692916))))) (node (node (node (node (node (lf 155653) (lf 8855473082258443518004) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 1130514567211335702) (lf 26941055082509) (lf 26941055082509)) (lf 8191327264458147414166) (lf 3490133)) (node (node (lf 9961448981879765155846) (lf 128655343566906) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 3691421737) (lf 1130525563669954602) (lf 3691421737) (lf 3691421737)) (lf 61029808136231) (lf 918836583665713159)) (node (node (lf 85232590831888008332066826) (lf 131955623329876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 7969930263337716285448) (lf 14161584323) (lf 14161584323)) (lf 811091) (lf 136349911810076)) (node (node (lf 55528894275589) (lf 1130488177992351752) (lf 55528894275589) (lf 55528894275589)) (lf 121510062301381) (lf 3211529) (lf 864785692495446060))) (node (node (node (lf 872488965) (lf 8265060179407863906358) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 1130522264061280282) (lf 4228243499) (lf 4228243499)) (lf 16711885015) (lf 3359083)) (node (node (lf 10403094675) (lf 12885639232) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 1130517868430622782) (lf 34638576050203) (lf 34638576050203)) (lf 8121016361) (lf 6711623691)) (node (node (lf 10478020865789331144716) (lf 126450683117658) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 112163408068740) (lf 7231979442191768993812) (lf 112163408068740) (lf 112163408068740)) (lf 1859763) (lf 102265856147496)) (node (node (lf 88859811084653856798556166) (lf 1130525561388253192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1958091) (lf 3227927) (lf 9150593961442522431532))) (node (node (node (lf 13221798021) (lf 123157516910646) (lf 13221798021) (lf 13221798021)) (node (lf 12550840499) (lf 1130525562998865952) (lf 12550840499) (lf 12550840499)) (lf 1008927826794610844) (lf 3391869)) (node (node (lf 14295670933) (lf 9150539935839179931724) (lf 14295670933) (lf 14295670933)) (node (lf 4362575901) (lf 1130525565549002822) (lf 4362575901) (lf 4362575901)) (lf 130307900137643) (lf 92369446043676)) (node (node (lf 6375596055) (lf 128657893703776) (lf 6375596055) (lf 6375596055)) (node (lf 729159) (lf 7231979448788838760480) (lf 729159) (lf 729159)) (lf 16577650871) (lf 1035920280117870632)) (node (node (lf 335911) (lf 1103500665357533196) (lf 335911) (lf 335911)) (lf 6107603027) (lf 3195179) (lf 9150404814656219037748))) (node (node (node (lf 80999653353768227677749252) (lf 105565599039546) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 1130496976098770982) (lf 1499191) (lf 1499191)) (lf 6913040483) (lf 1008900880973791243)) (node (node (lf 10805764233) (lf 8265105231896812109908) (lf 10805764233) (lf 10805764233)) (node (lf 35738356260913) (lf 747672308155727880) (lf 35738356260913) (lf 35738356260913)) (lf 16175194347) (lf 102265050841116)) (node (node (lf 11208532131) (lf 131956831289446) (lf 11208532131) (lf 11208532131)) (node (lf 12175328519691929477130) (lf 7674728344649111994430) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 2007277) (lf 8264952087519248678956)) (node (node (lf 58827831877675) (lf 1130514567077117972) (lf 58827831877675) (lf 58827831877675)) (lf 9003002018649834406036) (lf 3277119) (lf 8265096207105371308084)))) (node (node (node (node (lf 286739) (lf 9150666023434607001652) (lf 286739) (lf 286739)) (node (lf 11068316686594672459788) (lf 1130525562327777302) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 9076798001593970114710) (lf 3440987)) (node (node (lf 5435957261) (lf 8265060184905422045248) (lf 5435957261) (lf 5435957261)) (node (lf 8120623145) (lf 134703462531120) (lf 8120623145) (lf 8120623145)) (lf 1108016365720846534) (lf 102261292744715)) (node (node (lf 102814874558611) (lf 9150593984532266614870) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 7453178237092054122508) (lf 15235342531) (lf 15235342531)) (lf 2056437) (lf 94569274638376)) (node (node (lf 99517413499043) (lf 1130493675550572552) (lf 99517413499043) (lf 99517413499043)) (lf 130305886822541) (lf 3195149) (lf 9150449846254446313516))) (node (node (node (lf 1409392645) (lf 9150539923744552026166) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 1130493677161185312) (lf 7449600047) (lf 7449600047)) (lf 1117015867454570708) (lf 3162479)) (node (node (lf 12013756563) (lf 1053947873035321408) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 1130525565012131902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7584129065) (lf 1053965465221333003)) (node (node (lf 88521223348365) (lf 1080990361923141722) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 7010510428015306260502) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 958565) (lf 9150503887250951602216)) (node (node (lf 100066833784994) (lf 1130485979237498892) (lf 100066833784994) (lf 100066833784994)) (lf 1712209) (lf 3277083) (lf 11543543852))) (node (node (node (lf 581639) (lf 1116992771199893558) (lf 581639) (lf 581639)) (node (lf 12282388643) (lf 134701180649508) (lf 12282388643) (lf 12282388643)) (lf 12913153249393756520478) (lf 3539325)) (node (node (lf 7822230220957683957892) (lf 1008918473428697164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 1130534361910591562) (lf 1564735) (lf 1564735)) (lf 9224444022773874507946) (lf 8633850931400998748188)) (node (node (lf 10625612834976808796176) (lf 1053968763756265572) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 663621) (lf 7453250307880231714852) (lf 663621) (lf 663621)) (lf 16712122612) (lf 8855473075661373751336)) (node (node (lf 2751766537) (lf 1103464382010146836) (lf 2751766537) (lf 2751766537)) (lf 14430150867) (lf 3522861) (lf 9150422829054728552500))) (node (node (node (lf 112711552966797) (lf 9150539925943575281722) (lf 112711552966797) (lf 112711552966797)) (node (lf 7986405415) (lf 1130514568285077542) (lf 7986405415) (lf 7986405415)) (lf 15504007331) (lf 11543085063)) (node (node (lf 14563942549) (lf 1008922871475208276) (lf 14563942549) (lf 14563942549)) (node (lf 4362575921) (lf 7453250292487068925960) (lf 4362575921) (lf 4362575921)) (lf 7584211025) (lf 105563585773596)) (node (node (lf 11476983971) (lf 136355146301546) (lf 11476983971) (lf 11476983971)) (node (lf 15772246211) (lf 7969885257028256448574) (lf 15772246211) (lf 15772246211)) (lf 3187075) (lf 98967589650476)) (node (node (lf 90068884532267569981440010) (lf 1130525562193559572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1761367) (lf 3522881) (lf 117659824472116)))) (node (node (node (node (lf 1204357) (lf 837769592960401462) (lf 1204357) (lf 1204357)) (node (lf 129753983303844) (lf 1130494776270176282) (lf 129753983303844) (lf 129753983303844)) (lf 6510288983) (lf 3318163)) (node (node (lf 3288604689) (lf 954868680830386240) (lf 3288604689) (lf 3288604689)) (node (lf 8120705065) (lf 138002668585008) (lf 8120705065) (lf 8120705065)) (lf 1108016365720617126) (lf 963882476215304203)) (node (node (lf 102265051635858) (lf 9150621006130030886998) (lf 102265051635858) (lf 102265051635858)) (node (lf 1613893) (lf 7674584201973245181964) (lf 1613893) (lf 1613893)) (lf 2056439) (lf 98967321215016)) (node (node (lf 6641602578041397330052) (lf 137997836484616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8707854107422429315212) (lf 3211535) (lf 954857685714108460))) (node (node (node (lf 10000343173) (lf 117659958689846) (lf 10000343173) (lf 10000343173)) (node (lf 91882494582086001678942224) (lf 1130507970812559392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12765696389844703002650) (lf 3482023)) (node (node (lf 46732801187861) (lf 8634112159970596012096) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998013082) (lf 1103500669115629636) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 991345) (lf 819211)) (node (node (lf 990879889489035404) (lf 15704342618) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503909063) (lf 7674737329858134196246) (lf 15503909063) (lf 15503909063)) (lf 2007253) (lf 8265105207707556298792)) (node (node (lf 126456052375714) (lf 1130496974353940492) (lf 126456052375714) (lf 126456052375714)) (lf 7584096337) (lf 3277089) (lf 128654404042796))) (node (node (node (lf 11342520453) (lf 9150666024534118629430) (lf 11342520453) (lf 11342520453)) (node (lf 1482805) (lf 1103490771363348516) (lf 1482805) (lf 1482805)) (lf 53332689952801) (lf 819747494782369803)) (node (node (lf 10256777031044682629126) (lf 1080976068271964236) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732412989545260630046) (lf 1130534362313244752) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 16175177933) (lf 819740900799725596)) (node (node (lf 15100813469) (lf 1117021358502264932) (lf 15100813469) (lf 15100813469)) (node (lf 729169) (lf 7969849215037097885734) (lf 729169) (lf 729169)) (lf 1007723) (lf 9150638995239772962856)) (node (node (lf 3288670217) (lf 1130491477332590612) (lf 3288670217) (lf 3288670217)) (lf 14430134419) (lf 3424565) (lf 864790091213045812))) (node (node (node (lf 112161730035853) (lf 12482986042) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015642841239) (lf 1130534359494672422) (lf 105015642841239) (lf 105015642841239)) (lf 13134604253569890156580) (lf 954862082686615563)) (node (node (lf 118757994446996) (lf 1053958868151599188) (lf 118757994446996) (lf 118757994446996)) (node (lf 12953567392) (lf 7305766411889671651336) (lf 12953567392) (lf 12953567392)) (lf 1657386792661942320) (lf 1035913683048103964)) (node (node (lf 15235113123) (lf 16845283376) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 7969885260326791331908) (lf 44535388872717) (lf 44535388872717)) (lf 3260675) (lf 9150404810258172526636)) (node (node (lf 128654404575394) (lf 1130491477466808342) (lf 128654404575394) (lf 128654404575394)) (lf 52232641372183) (lf 3260747) (lf 1008905279289163828)))) (node (node (node (node (lf 1597587) (lf 864791190724673590) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 1130511268944838682) (lf 3288719399) (lf 3288719399)) (lf 8120967257) (lf 3514795)) (node (node (lf 1543675923) (lf 9150548936441364922432) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 138003608223792) (lf 1531963) (lf 1531963)) (lf 843877) (lf 963886874261880843)) (node (node (lf 18143888236557) (lf 131955757547606) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 8191210129628363997196) (lf 55531042086981) (lf 55531042086981)) (lf 2056419) (lf 100066832859176)) (node (node (lf 810742502000967812) (lf 1130512367248523272) (lf 810742502000967812) (lf 810742502000967812)) (lf 1827025) (lf 3195157) (lf 9150548925446248644652))) (node (node (node (lf 11074117765) (lf 1008906378800791606) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 1130514567882424352) (lf 3691421747) (lf 3691421747)) (lf 15101304989) (lf 3449251)) (node (node (lf 117110136283283) (lf 9150666030031676768320) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124077) (lf 1130514570432561222) (lf 4094124077) (lf 4094124077)) (lf 61030076801099) (lf 16643981323)) (node (node (lf 2080595991) (lf 15033204832) (lf 2080595991) (lf 2080595991)) (node (lf 4765294601) (lf 7969849208440028119066) (lf 4765294601) (lf 4765294601)) (lf 16712130775) (lf 1053934678895706152)) (node (node (lf 22542605918217) (lf 1130512367516958732) (lf 22542605918217) (lf 22542605918217)) (lf 132506252353741) (lf 3227943) (lf 7084369478396991160372))) (node (node (node (lf 352267) (lf 864793389747929146) (lf 352267) (lf 352267)) (node (lf 134152566751396) (lf 1130517866685792292) (lf 134152566751396) (lf 134152566751396)) (lf 1013431976714764496) (lf 864785690750451719)) (node (node (lf 117659959222418) (lf 9150621000632472748108) (lf 117659959222418) (lf 117659959222418)) (node (lf 12886466742) (lf 1130534363252768862) (lf 12886466742) (lf 12886466742)) (lf 62129856929895) (lf 7527109337371195686940)) (node (node (lf 1335331) (lf 16643981412) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 7969849217236121141290) (lf 58829979623499) (lf 58829979623499)) (lf 2056379) (lf 136350717116456)) (node (node (lf 11342758052) (lf 1130507970007253012) (lf 11342758052) (lf 11342758052)) (lf 12544308436063486623764) (lf 3227961) (lf 105565196386356))) (node (node (node (lf 253969) (lf 8634112156672061128762) (lf 253969) (lf 253969)) (node (lf 1107989974220161174) (lf 1130512369530224682) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 61029808365639) (lf 12080021515)) (node (node (lf 1269787) (lf 8855473099850629562452) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 7674728314962298044424) (lf 5033730115) (lf 5033730115)) (lf 16175186128) (lf 126454307012636)) (node (node (lf 29140078370853) (lf 1103458883646619656) (lf 29140078370853) (lf 29140078370853)) (lf 121510062301387) (lf 3416479) (lf 837764094731173932)) (node (node (lf 1417261) (lf 137998776008726) (lf 1417261) (lf 1417261)) (lf 135804250415303) (lf 3178833) (lf 1035926877187637300))))) (node (node (node (node (node (lf 286725) (lf 126455917625396) (lf 286725) (lf 286725)) (node (lf 11068316686594672508964) (lf 1130517865746268182) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 9076798002144061571222) (lf 3539285)) (node (node (lf 1140957193) (lf 9150666026733141884986) (lf 1140957193) (lf 1140957193)) (node (lf 8120623157) (lf 1130534359763107882) (lf 8120623157) (lf 8120623157)) (lf 127008828350631) (lf 954865381221548043)) (node (node (lf 85232590957989897477251082) (lf 136353669906516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 7010429357724455305228) (lf 15235326147) (lf 15235326147)) (lf 679987) (lf 7084324435803647606824)) (node (node (lf 88253503491431971867082756) (lf 1103469878763061256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 130306155323589) (lf 3260681) (lf 8265006130714777223212))) (node (node (node (lf 1409359877) (lf 112162400469046) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 1130525562596212762) (lf 7449468971) (lf 7449468971)) (lf 15101272277) (lf 3457387)) (node (node (lf 14161191059) (lf 9150593972437638709312) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 972881980969123902) (lf 32439015923739) (lf 32439015923739)) (lf 843817) (lf 128649974726663)) (node (node (lf 88521223397525) (lf 131948912345178) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561454579844) (lf 8191210134026410508308) (lf 116561454579844) (lf 116561454579844)) (lf 1728691) (lf 7896071247040891846696)) (node (node (lf 88859811120685952419553286) (lf 1103512759717183496) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1827015) (lf 3277079) (lf 123156845821996))) (node (node (node (lf 73735) (lf 1035927976699265078) (lf 73735) (lf 73735)) (node (lf 12148170915) (lf 1130534359092019232) (lf 12148170915) (lf 12148170915)) (lf 1826911) (lf 3441021)) (node (node (lf 99516339626117) (lf 116561923440716) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074925) (lf 1130534361642156102) (lf 4094074925) (lf 4094074925)) (lf 9224444023324234498250) (lf 6862963500321660567580)) (node (node (lf 6375858207) (lf 9150666047623862812768) (lf 6375858207) (lf 6375858207)) (node (lf 5973270537) (lf 7969849211738563002400) (lf 5973270537) (lf 5973270537)) (lf 2039929) (lf 1080956277062664232)) (node (node (lf 3288670245) (lf 1130522263121756172) (lf 3288670245) (lf 3288670245)) (lf 5704933443) (lf 3375405) (lf 100067638165556))) (node (node (node (lf 81000833945388945089052676) (lf 918836584605384762) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228309031) (lf 137999849750566) (lf 4228309031) (lf 4228309031)) (lf 7181475939) (lf 94564711235595)) (node (node (lf 14563942551) (lf 9150548947436481200212) (lf 14563942551) (lf 14563942551)) (node (lf 4362592305) (lf 7305658325498614562824) (lf 4362592305) (lf 4362592305)) (lf 16175194343) (lf 864776896402423836)) (node (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (node (lf 12175328519691862294538) (lf 7969876249829001691198) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2007261) (lf 810742497637990444)) (node (node (lf 58827831894059) (lf 1103496267847827476) (lf 58827831894059) (lf 58827831894059)) (lf 9002984002601856041108) (lf 3375425) (lf 9150539922645040398388)))) (node (node (node (node (lf 548883) (lf 131953475846196) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 1130534358420930582) (lf 95119232770189) (lf 95119232770189)) (lf 1777753) (lf 3490139)) (node (node (lf 2214731785) (lf 918839883811356736) (lf 2214731785) (lf 2214731785)) (node (lf 4362510377) (lf 138001997414448) (lf 4362510377) (lf 4362510377)) (lf 1108016365720846502) (lf 1053944574500093959)) (node (node (lf 102265051635858) (lf 123159664394326) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161633475) (lf 7010483400919983849484) (lf 14161633475) (lf 14161633475)) (lf 2007267) (lf 6715425583125804515368)) (node (node (lf 99517413531813) (lf 1130494775062216712) (lf 99517413531813) (lf 99517413531813)) (lf 8707854109071898132676) (lf 3244301) (lf 105564659515436))) (node (node (node (lf 2483134469) (lf 116560447045686) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 1130494776672829472) (lf 62126769446957) (lf 62126769446957)) (lf 52232909840411) (lf 3244399)) (node (node (lf 14161240211) (lf 1080969471202197568) (lf 14161240211) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 1130534361105285182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 991333) (lf 15033171979)) (node (node (lf 990879889489084564) (lf 15435874394) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14430036163) (lf 7969741119849947774998) (lf 14430036163) (lf 14430036163)) (lf 958549) (lf 7896161319033439420456)) (node (node (lf 126455112851618) (lf 1130488178260787212) (lf 126455112851618) (lf 126455112851618)) (lf 6510223437) (lf 3490077) (lf 9150620983040286703660))) (node (node (node (lf 1122313) (lf 12214632502) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 137999715532836) (lf 12282388627) (lf 12282388627)) (lf 15101321431) (lf 3383707)) (node (node (lf 1237015) (lf 9150593979034708475980) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 1103500669920936016) (lf 35738356244535) (lf 35738356244535)) (lf 16175177963) (lf 9150359765465805717532)) (node (node (lf 10625756950164884652048) (lf 1080990361923141732) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436383241) (lf 8191210142822503530532) (lf 5436383241) (lf 5436383241)) (lf 136905708437720) (lf 9150620980841263448104)) (node (node (lf 335909) (lf 1130485979774369812) (lf 335909) (lf 335909)) (lf 14295916739) (lf 3178801) (lf 7527136372163099492404))) (node (node (node (lf 94568470126724) (lf 116560715481146) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638307680295) (lf 1130517866820010022) (lf 34638307680295) (lf 34638307680295)) (lf 15772442819) (lf 11543085067)) (node (node (lf 14563844233) (lf 9150593983432754987092) (lf 14563844233) (lf 14563844233)) (node (lf 4362477601) (lf 972852292208689160) (lf 4362477601) (lf 4362477601)) (lf 7584210993) (lf 9150539909450900865052)) (node (node (lf 12013854883) (lf 136355548954736) (lf 12013854883) (lf 12013854883)) (node (lf 128656552321218) (lf 7969930293024530235454) (lf 128656552321218) (lf 128656552321218)) (lf 3195139) (lf 8264961094718503436332)) (node (node (lf 129205167038635) (lf 1103512760522489876) (lf 129205167038635) (lf 129205167038635)) (lf 52232775720983) (lf 3547567) (lf 1008905279020679220)))) (node (node (node (node (lf 1335429) (lf 102266795671606) (lf 1335429) (lf 1335429)) (node (lf 129753983303820) (lf 1130496975293464602) (lf 129753983303820) (lf 129753983303820)) (lf 8120901719) (lf 3375457)) (node (node (lf 5436088337) (lf 9150539929242110165056) (lf 5436088337) (lf 5436088337)) (node (lf 1405158271735988264) (lf 134704670638128) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 9076870067985174806694) (lf 112156897542155)) (node (node (lf 12483518610) (lf 126458199326806) (lf 12483518610) (lf 12483518610)) (node (lf 5704884293) (lf 7969732107153134878732) (lf 5704884293) (lf 5704884293)) (lf 2023651) (lf 6863008542915004121128)) (node (node (lf 810742502202319010) (lf 1130507969201946632) (lf 810742502202319010) (lf 810742502202319010)) (lf 8707854109071898083468) (lf 3244303) (lf 9150539918246993887276))) (node (node (node (lf 11074084997) (lf 1008906378532306998) (lf 11074084997) (lf 11074084997)) (node (lf 91882494649641645491191824) (lf 1103489671583268896) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12765696388194831515674) (lf 3359091)) (node (node (lf 10182836931262867980292) (lf 126456722931776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126002723126591642) (lf 1130525565414785092) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8121098281) (lf 1080992560946429959)) (node (node (lf 2214846491) (lf 16107044954) (lf 2214846491) (lf 2214846491)) (node (lf 126458200121538) (lf 7010483408616565243930) (lf 126458200121538) (lf 126458200121538)) (lf 2007221) (lf 9150548923247225389096)) (node (node (lf 1384489) (lf 137998104920076) (lf 1384489) (lf 1384489)) (lf 12396716473473078755344) (lf 3178789) (lf 9150666019036560490540))) (node (node (node (lf 11275411588) (lf 131953610063926) (lf 11275411588) (lf 11275411588)) (node (lf 3557072917) (lf 1130512369127571492) (lf 3557072917) (lf 3557072917)) (lf 1585320401457315872) (lf 864783491727163403)) (node (node (lf 84023517546408279781031942) (lf 1117004865827799116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405495) (lf 1103503968992739416) (lf 106115691405495) (lf 106115691405495)) (lf 16175177901) (lf 9150404801462079504412)) (node (node (lf 123708011454621) (lf 15704342628) (lf 123708011454621) (lf 123708011454621)) (node (lf 663561) (lf 8191210143922015158310) (lf 663561) (lf 663561)) (lf 1007707) (lf 128654135607336)) (node (node (lf 335881) (lf 1130496974890811412) (lf 335881) (lf 335881)) (lf 963886882651390098) (lf 3522869) (lf 8633941016587685855284))) (node (node (node (lf 918828892453707908) (lf 1035930175722520634) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015642742935) (lf 138000118186026) (lf 105015642742935) (lf 105015642742935)) (lf 1892455) (lf 963869282075574283)) (node (node (lf 118757323341960) (lf 1080980466318475348) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953567392) (lf 7674701293364533772296) (lf 12953567392) (lf 12953567392)) (lf 132507124990160) (lf 10469802012)) (node (node (lf 1351717) (lf 138001460928574) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104516) (lf 7969930296323065118788) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3285391) (lf 100067101294636)) (node (node (lf 128655344107691) (lf 1130493676490096662) (lf 128655344107691) (lf 128655344107691)) (lf 103367511432038939215151126) (lf 3457357) (lf 8634085131775761973300)))) (node (node (node (node (lf 1597603) (lf 8855301946572114755638) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 1130512368456482842) (lf 4228259887) (lf 4228259887)) (lf 136903762043093) (lf 3424613)) (node (node (lf 1812111379) (lf 117660629778496) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399003) (lf 138004682096688) (lf 34638710399003) (lf 34638710399003)) (lf 8121098343) (lf 116554273030155)) (node (node (lf 15944730714125) (lf 136353804124246) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 7010438369321756573716) (lf 117111747289283) (lf 117111747289283)) (lf 2056403) (lf 8264979106917989695528)) (node (node (lf 810742502202318980) (lf 1130514566271811592) (lf 810742502202318980) (lf 810742502202318980)) (lf 1958097) (lf 3227925) (lf 117659287601196))) (node (node (node (lf 13221601413) (lf 8634085132875273601078) (lf 13221601413) (lf 13221601413)) (node (lf 3959857203) (lf 1103496268653133856) (lf 3959857203) (lf 3959857203)) (lf 14832804045) (lf 3187075)) (node (node (lf 12147990677) (lf 131954281152576) (lf 12147990677) (lf 12147990677)) (node (lf 4094124061) (lf 1103496271203270726) (lf 4094124061) (lf 4094124061)) (lf 61030076604459) (lf 6715371533333206204444)) (node (node (lf 4228112411) (lf 8855473106447699329120) (lf 4228112411) (lf 4228112411)) (node (lf 5973352519) (lf 8191210137324945391642) (lf 5973352519) (lf 5973352519)) (lf 16712130743) (lf 11275026472)) (node (node (lf 3288670247) (lf 1130514566540247052) (lf 3288670247) (lf 3288670247)) (lf 131956429430988) (lf 3260711) (lf 7896026217641687826484))) (node (node (node (lf 614411) (lf 8633941019886220738618) (lf 614411) (lf 614411)) (node (lf 134152566751380) (lf 1103500666968145956) (lf 134152566751380) (lf 134152566751380)) (lf 1013431976714764448) (lf 918828887084204043)) (node (node (lf 10805764245) (lf 128656551526476) (lf 10805764245) (lf 10805764245)) (node (lf 12819316918) (lf 7010438362724686807048) (lf 12819316918) (lf 12819316918)) (lf 13503521126143666995246) (lf 837755298638151708)) (node (node (lf 2617548835) (lf 8855491124144743727206) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 8191264189316566958122) (lf 58829979607107) (lf 58829979607107)) (lf 208915397509180) (lf 6862999537914772619308)) (node (node (lf 11342758024) (lf 1103489670777962516) (lf 11342758024) (lf 11342758024)) (lf 12544308434414017740820) (lf 3359035) (lf 9150503893848021368884))) (node (node (node (lf 253963) (lf 8855473085556978401338) (lf 253963) (lf 253963)) (node (lf 1107986125593821334) (lf 1130514568553513002) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 61029808365607) (lf 864791188308672523)) (node (node (lf 50031738724379) (lf 126458065109076) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 7969876220142187741192) (lf 5033746499) (lf 5033746499)) (lf 16175169744) (lf 128653330300956)) (node (node (lf 55528357437477) (lf 1130480481410842632) (lf 55528357437477) (lf 55528357437477)) (lf 130306155323595) (lf 3482023) (lf 9150422824656682041388)) (node (node (lf 26941055131685) (lf 855766400827375638) (lf 26941055131685) (lf 26941055131685)) (lf 119311441649815) (lf 3375445) (lf 1080962874132430900))))) (node (node (node (node (node (lf 286727) (lf 9150639001836842729524) (lf 286727) (lf 286727)) (node (lf 11068316686594672508940) (lf 1103500666028621846) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 9076770979996205891734) (lf 3359063)) (node (node (lf 2214731789) (lf 131953878499386) (lf 2214731789) (lf 2214731789)) (node (lf 4362526761) (lf 138001460478000) (lf 4362526761) (lf 4362526761)) (lf 131407143297191) (lf 102260621656071)) (node (node (lf 85232590957988797898440714) (lf 117654455795798) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 13624729795) (lf 6272586616372495335436) (lf 13624729795) (lf 13624729795)) (lf 111830139851395718072385586) (lf 8633850937998068514856)) (node (node (lf 95119098552483) (lf 1130491476527284232) (lf 95119098552483) (lf 95119098552483)) (lf 114912724033677) (lf 3293449) (lf 864785693166534700))) (node (node (node (lf 2483101701) (lf 8265096208204882935862) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 1130534358689366042) (lf 4228243495) (lf 4228243495)) (lf 16711885013) (lf 3506539)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665770) (lf 972881981371777086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8121098341) (lf 737291)) (node (node (lf 88521223397517) (lf 819290) (lf 88521223397517) (lf 88521223397517)) (node (lf 116561924366468) (lf 7010483406417541988374) (lf 116561924366468) (lf 116561924366468)) (lf 9224480056518695862450) (lf 9150449844055423057960)) (node (node (lf 88859811120685952352403462) (lf 1130534357481406472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1958087) (lf 3293463) (lf 1035922479141126188))) (node (node (node (lf 188423) (lf 1053942375477182518) (lf 188423) (lf 188423)) (node (lf 12148170899) (lf 1130494776941264932) (lf 12148170899) (lf 12148170899)) (lf 53332690034775) (lf 3473789)) (node (node (lf 117110136348821) (lf 117661435084876) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 1130517869235929162) (lf 4094074909) (lf 4094074909)) (lf 9224444023324234498218) (lf 7084324429206577840156)) (node (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (node (lf 581641) (lf 747687701318516772) (lf 581641) (lf 581641)) (lf 991351) (lf 1116985074618499112)) (node (node (lf 26940786647049) (lf 1130525561656688652) (lf 26940786647049) (lf 26940786647049)) (lf 5704933395) (lf 3457325) (lf 837768492777685044))) (node (node (node (lf 81000834017446539126980612) (lf 112162668904506) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309015) (lf 1130507971215212582) (lf 4228309015) (lf 4228309015)) (lf 15772475619) (lf 1053936877918584843)) (node (node (lf 14563860617) (lf 117661971955796) (lf 14563860617) (lf 14563860617)) (node (lf 4362592289) (lf 7674593206973476683784) (lf 4362592289) (lf 4362592289)) (lf 16040943847) (lf 864776897073512476)) (node (node (lf 12013838499) (lf 9150666053121420951658) (lf 12013838499) (lf 12013838499)) (node (lf 13758980291) (lf 8191237178713918963774) (lf 13758980291) (lf 13758980291)) (lf 1941725) (lf 8633886968994110799916)) (node (node (lf 90067113590792198824411146) (lf 1130517865612050452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9003002017000365523092) (lf 3408193) (lf 116560312827956)))) (node (node (node (node (lf 548899) (lf 136351522422836) (lf 548899) (lf 548899)) (node (lf 130303739125925) (lf 1130491477735243802) (lf 130303739125925) (lf 130303739125925)) (lf 53332287348821) (lf 3539291)) (node (node (lf 3288473609) (lf 112163071557696) (lf 3288473609) (lf 3288473609)) (node (lf 8120705077) (lf 138002265882672) (lf 8120705077) (lf 8120705077)) (lf 1071983720075411622) (lf 1053947873035026439)) (node (node (lf 10470252690) (lf 1117010363385938006) (lf 10470252690) (lf 10470252690)) (node (lf 15235375299) (lf 7231862344203410636812) (lf 15235375299) (lf 15235375299)) (lf 2007251) (lf 7084360464600666636328)) (node (node (lf 99517145063557) (lf 1130496974085505032) (lf 99517145063557) (lf 99517145063557)) (lf 8117504253868195217548) (lf 3293453) (lf 9150503889449974857772))) (node (node (node (lf 2483200005) (lf 8265105215404137693238) (lf 2483200005) (lf 2483200005)) (node (lf 62125695672337) (lf 1130496975696117792) (lf 62125695672337) (lf 62125695672337)) (lf 50033349713947) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 1116998268758032448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078634) (lf 1103490773510832196) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8120999977) (lf 128649974808587)) (node (node (lf 990879889489084556) (lf 1080992560946430042) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503777987) (lf 7305766419586253045782) (lf 15503777987) (lf 15503777987)) (lf 958517) (lf 9150539916047970631720)) (node (node (lf 1035927981128999074) (lf 1130491476795719692) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 7583965261) (lf 3522845) (lf 8855491092258906521644))) (node (node (node (lf 2751602697) (lf 126456051843126) (lf 2751602697) (lf 2751602697)) (node (lf 12550824099) (lf 1130507971080994852) (lf 12550824099) (lf 12550824099)) (lf 15034212566) (lf 963856087935844363)) (node (node (lf 47832446984211) (lf 123158993305676) (lf 47832446984211) (lf 47832446984211)) (node (lf 96111964126363120197550110) (lf 1130525566220091472) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15906726093) (lf 810733701544968220)) (node (node (lf 10625756967207516225552) (lf 1117019159478976612) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 729157) (lf 972868784883105830) (lf 729157) (lf 729157)) (lf 16712106200) (lf 126455112319016)) (node (node (lf 3288670217) (lf 1130488178797658132) (lf 3288670217) (lf 3288670217)) (lf 14295916691) (lf 3211569) (lf 7896071253637961613364))) (node (node (node (lf 112160656171140) (lf 1008908577555562554) (lf 112160656171140) (lf 112160656171140)) (node (lf 34638307581975) (lf 1103500667102363686) (lf 34638307581975) (lf 34638307581975)) (lf 15772442787) (lf 819754091852234763)) (node (node (lf 14563942537) (lf 123159530176596) (lf 14563942537) (lf 14563942537)) (node (lf 11806208975238779502624) (lf 999873890375565320) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 62129856716849) (lf 9150548916650155622428)) (node (node (lf 15235080355) (lf 137999045009434) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 8191291221909447508030) (lf 1679437) (lf 1679437)) (lf 3219847) (lf 819749696892747820)) (node (node (lf 129205167022243) (lf 1130534358286712852) (lf 129205167022243) (lf 129205167022243)) (lf 52232641470535) (lf 3227975) (lf 1116991671688183860)))) (node (node (node (node (lf 1597573) (lf 7527136373262611120182) (lf 1597573) (lf 1597573)) (node (lf 129753983254668) (lf 137999044444186) (lf 129753983254668) (lf 129753983254668)) (lf 6510288981) (lf 3408225)) (node (node (lf 5436219409) (lf 116561118134336) (lf 5436219409) (lf 5436219409)) (node (lf 1405189058732671028) (lf 118755510911024) (lf 1405189058732671028) (lf 1405189058732671028)) (lf 7584145509) (lf 1053954470104891403)) (node (node (lf 1286173) (lf 128657222615126) (lf 1286173) (lf 1286173)) (node (lf 6778626117) (lf 7453250294686092181516) (lf 6778626117) (lf 6778626117)) (lf 2023635) (lf 7084369471799921393704)) (node (node (lf 774711505958748292) (lf 1103489669972656136) (lf 774711505958748292) (lf 774711505958748292)) (lf 1712331) (lf 3260687) (lf 116559775957036))) (node (node (node (lf 13221568645) (lf 1116992771199811638) (lf 13221568645) (lf 13221568645)) (node (lf 91882494649641645491159056) (lf 1103490771094913056) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 15101305045) (lf 3424627)) (node (node (lf 12147925139) (lf 9150639008433912496192) (lf 12147925139) (lf 12147925139)) (node (lf 4362575931) (lf 1103512763743715396) (lf 4362575931) (lf 4362575931)) (lf 925737) (lf 1080992560946429963)) (node (node (lf 2214846487) (lf 16643981402) (lf 2214846487) (lf 2214846487)) (node (lf 5436399685) (lf 7453250302382673575962) (lf 5436399685) (lf 5436399685)) (lf 7986667575) (lf 117659019165736)) (node (node (lf 26940786663461) (lf 855760903269236748) (lf 26940786663461) (lf 26940786663461)) (lf 16174948557) (lf 3162407) (lf 131952938975276))) (node (node (node (lf 106507) (lf 136351656640566) (lf 106507) (lf 106507)) (node (lf 93091568025196665124454420) (lf 1130514568150859812) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1585320401054597152) (lf 1035920280117379083)) (node (node (lf 12282159251) (lf 13691027532) (lf 12282159251) (lf 12282159251)) (node (lf 105565935583414) (lf 1103512765085892696) (lf 105565935583414) (lf 105565935583414)) (lf 15906480301) (lf 100066027552796)) (node (node (lf 15101075617) (lf 1117024657037197412) (lf 15101075617) (lf 15101075617)) (node (lf 729097) (lf 7674737338654227218470) (lf 729097) (lf 729097)) (lf 1007675) (lf 9150666016837537234984)) (node (node (lf 92919941079177) (lf 134700106907668) (lf 92919941079177) (lf 92919941079177)) (lf 46734814781461) (lf 3178809) (lf 8855301945472603127860))) (node (node (node (lf 139275) (lf 1116994970223149114) (lf 139275) (lf 139275)) (node (lf 135802505322663) (lf 855777395541000234) (lf 135802505322663) (lf 135802505322663)) (lf 7449927751) (lf 98962757812235)) (node (node (lf 118757994446984) (lf 1117009263874310228) (lf 118757994446984) (lf 118757994446984)) (node (lf 1581216) (lf 7969849198544423469064) (lf 1581216) (lf 1581216)) (lf 16175186156) (lf 8855473069064303984668)) (node (node (lf 55528357404707) (lf 138001997799494) (lf 55528357404707) (lf 55528357404707)) (node (lf 1495239061920104460) (lf 7969930297422576746566) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3293443) (lf 7084387488397454164012)) (node (node (lf 1053944578930204834) (lf 1130494776001740822) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119311441748167) (lf 3490125) (lf 9150593965840568942644)))) (node (node (node (node (lf 106663500726404) (lf 9150449851752004452406) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449485359) (lf 1130514567479771162) (lf 7449485359) (lf 7449485359)) (lf 14564384981) (lf 3457381)) (node (node (lf 1812127763) (lf 1008911876090445888) (lf 1812127763) (lf 1812127763)) (node (lf 33539064422427) (lf 1130512370872401982) (lf 33539064422427) (lf 33539064422427)) (lf 925799) (lf 14227767307)) (node (node (lf 18143888187405) (lf 1053965465221333082) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561924366530) (lf 7010456383720266088468) (lf 116561924366530) (lf 116561924366530)) (lf 2056371) (lf 8855274917277769089064)) (node (node (lf 1368103) (lf 1103496267042521096) (lf 1368103) (lf 1368103)) (lf 1663175) (lf 3162391) (lf 1116987273641672748))) (node (node (node (lf 11074183301) (lf 8855446061760190873654) (lf 11074183301) (lf 11074183301)) (node (lf 3959873587) (lf 1130517866417356832) (lf 3959873587) (lf 3959873587)) (lf 14832803997) (lf 3219847)) (node (node (lf 14295474325) (lf 136352327729216) (lf 14295474325) (lf 14295474325)) (node (lf 4362575925) (lf 1130517868967493702) (lf 4362575925) (lf 4362575925)) (lf 58830516477995) (lf 7895963154052764991516)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (node (lf 663623) (lf 7453250305681208459296) (lf 663623) (lf 663623)) (lf 16577781975) (lf 9150593959243499175976)) (node (node (lf 26940786663433) (lf 1103496267310956556) (lf 26940786663433) (lf 26940786663433)) (lf 1728595) (lf 3309863) (lf 819754094939258932))) (node (node (node (lf 1155085) (lf 8855301948771138011194) (lf 1155085) (lf 1155085)) (node (lf 1098977826827436180) (lf 1130525563267301412) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1013431976714698912) (lf 954857684640038923)) (node (node (lf 10134659209) (lf 9150666036628746534988) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 7305586267904576503816) (lf 1581121) (lf 1581121)) (lf 1648378493627318318) (lf 8633913981795782049820)) (node (node (lf 2886000675) (lf 128658296356966) (lf 2886000675) (lf 2886000675)) (node (lf 12175256454401242972170) (lf 972881979022753840) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 2056429) (lf 7527082324569524437036)) (node (node (lf 11342741640) (lf 1103490770289606676) (lf 11342741640) (lf 11342741640)) (lf 12544308436063486509076) (lf 3522875) (lf 112162266251316))) (node (node (node (lf 253959) (lf 126456320278586) (lf 253959) (lf 253959)) (node (lf 9076653868811560468630) (lf 1130517867088445482) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 65428391780423) (lf 100062269456395)) (node (node (lf 50031738740763) (lf 9150639019429028773972) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 7674737322161552801800) (lf 13356277955) (lf 13356277955)) (lf 1007715) (lf 9150666010240467468316)) (node (node (lf 55528894308389) (lf 1130484879457419272) (lf 55528894308389) (lf 55528894308389)) (lf 114912724082829) (lf 3383707) (lf 102266124582956)) (node (node (lf 26941055131661) (lf 1130507970141470742) (lf 26941055131661) (lf 26941055131661)) (lf 122609976533143) (lf 3424597) (lf 1116991671688265780))))))
set_option maxRecDepth 524288 in
private def p19307 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2842335c55f04260bdc09582df17ba19ac5088c0980b230225eeca17149a27ec4ec809f17d904ae0958bdc97db011c12a829501a22fb42eb466b83fa28544fc8047013e05440368021006219ac4c74c098abe084c28f851d149a27d45088a49008e027c604807100da0dbc09580af003e0be41b380d114ae168425e856f181717c41b04c09808e0084018866b13152fb631e859e97d32fa40188bec980f071450b4be780a2020c5f3858098030bdc0a8806c97db2fb452681cf13152fb60e281cb13252fae00a8be98abe06e4109855b00da0b641ffc15105ed0fe62ad81e30e4506e62ad855907fd00262af855b0ab200241fc81b904260ffe0b581f883730fe45308a7303720fe45308a7302ba012400481fb0ab60ffc03d8081153a0b7416c8bd784c60b7c2ba43ff953a0fe45308a7302ba00240fd855f0ab6156410d821303f200645ea8a2700b22e8c049808f148a0ffc4d34ba3843601242ad808317c6165416f857105ae16ec13181a08be706d40d5826301a10ffe02480e3141a2f5c134813b17d50fe654e85f3134e073c1fc83ff148a2b645138ac504c617cc4d3804500122a741068a8504322e8c2b5859f0b6e2fbc5398275141a2f5c09d80d097470fe40048a9d0be6269c047820d150a08640fd855b0b9a08c416f82d895b3049c5fc4ac58ab60b7255cc02500a117ce2ad82dd07fe29142f9851f0a26038c13e45f387f200ec2d5c1d700a915d61188ba303410ffe0a38bfa87f300241bfc55f0ab6156410a807f842e01e60b281f880132fc45428bfb153a01fc0ff89c903fa298401d806d024e289c08b807f17e22a145fd8a9d03fe27240fe8a61007601b409589ef0432016c04e807900122834023813b180a0cf606885a3020f15c42ca8082801301e403f8bf1150a2fec54e81ff139207f4530803b00da01c400480cd159610b456d839b15a6041c1fc8ad9067a0ffc56241078ab6113c0aa82d8819b0e7c1c0837f158a2ae419b8ad280132a740ff89c9025627bc04e821900b60024565839f158a012c1d08adb027e040c04185a90c7e164a004ca9d03fe272409589ef013a0dbc10c805b0abe156406684f900122fb456d8be90be615d42d5810703c624bc0a8822d11412fa602d835f05fa11161d28ac48013040c2d485ab0ade15d42c985f3010600241af40cd86de0e6c1c38adb157204fc600407997f62a7404b8ad307362b6c03c8a0d17d22a7203cc44500f601e403f8bf1150a016c2ac851d0a2603345eb8c0501a216842b785a90202040c0f1842d15960e7c562840b07e6245a602c55b1807098c16e4c0185f6040c1af85ab0c5e17ca5ffc14b01062f9c2d84bfd81be04b25fdc55b17b12fe62ad811097ef156c5fac2f705ad2fce2b5858100a12fae0688bcf8342169431785bc8cd7023c0f2c0d100a2167c31e858080ff01fc0da87ab0ab6147c289850b05ba079412d825d007e065c0b18a7304fa070406f89a683cb06d40ca876b02fe298203fcbcf05be2fc4542855b0efe15643d981e50cd6016c03f8a9d17ca2b4c28e851307362b6c1cc8be3158a2fac506840b07e61e725f8c55b0ab207d25f5ca9d05ee2fa604780e3134d2f5e04c809f17ad1d7602380d08b3b16fc04185790b3106762ad8be880ff156c03f80810b3a289c09d8a0d033a2fcc16e85cd04c609d42b58a730b6e06845f8815b03e22a120cecbeb148a1674513813b141a1eac06e81b50a3e142c3ae825d032b065400a819c8ebb156c28f850b14c2097c0bf876101fe1d722cecbeb148a01f403d87ab0ab6044408a8125022e049c0098019013227bc4e4802b00c6162c2c6856f0ae2173c2ce8bf3036a065c530817f01692fce040807b0ab60b6416f823115392fae2ad8135026e2faa5f8c08100fe2fbe0af81a097db156c0a1813f17d728345138be9814e04525f3c63d0b212f9604b8be384622f862e68bdf8ad616440414bdd807201b25edcac5073e2b2a318c163035515f62be863097b30bdc16c4bd7944e2f562ad811497a7147c289827c97a3055c17b4bcf8ab60b625e6c55f179713dc5e4c39d09f91076299841d0a9905be0b6816f0a4d2f1e2138bb4978b036413e4bc3817a190e29a86428aff15fc5e0c6410ab9190e120825c8c2f185c2bdc57b0c8615725dfc167003d17962bf85e4977b02f4298824304b92eee29983cb083e10fc05f83e2977314cc12180c304b92ede29d8423176b14c42a646378c6e141a2ffc63b0bfd2ece29885390a9517f62fe86098c9a1822303c64d0c0d174e31d85d2976314b420883c107b12ebe15a8bad82ca07ca5d5c53504b52ea65d48bab092e129c46d4bab91be126446c4ba991aa234c24e88d0974f2e9c581833f16012e9e1a9834315fd2e961198ba38b6e18f42e642b58ab60ad25d0c62f0b492e7e121825a973b157430e863b0c89059e0b381690a4d2e6e1cd8b949733135c2b4454f8a62153a5cbc5590ab6220a204c0b70316007a201c4090a2e100a5cac99d085a268a5c9c4410ad110c62aa835b08622e462ae8609171f19343204b8d82d607c25c5c55d0b8e18cc3234b89887215a25c3c55506b610d25c2c487170102b6056810e879f0f341e7801e9707155c11f82cd056e0a9a5c0c16b03652dfe2aa8447079210c25bec415083620ba5bdc89b082622925bcc22d040923361d783b31199) (ReplayFast.packedGroup 6 0x16f41bf49bd8ab60b6407182f692570224101823290fb00c403647b78ab621fa37bc55b125621f407e86f68f3315840718bfc8ea31584018803302611cee0ce8a1517d6156c16e82630736069454185bb027e041a2dec55b0ab207d410681d88b43152454043618ab615644ae887d03c608ca057c049009629a2045c15f0345013e0da800700122994027873b00ee02bc3a88a750b7a022c549809501c628c2045c19d142e16842dc856f06c2022a2d0c2290b42098c0718bf68b7b29943a88a75033a285c03b8229036a156c4c9809115260e6c54d83610ade16e460185a086c317c41b040af800e2994004804f0ea229d40af89fb0e7601ec1148049036a1e641348ad90342285c2de809f015d1e662ad851f0a2609f45fa475d85fa0fcc195473b800e2994004804f0ea229d40af873b045201240da855b0ab2147c28d851305ba098c13e81a1033a16ec50b85710b2a020c09f8a9b074a0e8424a8a8d151e120c25e887b01fe24a23a8c55b0ab2147c28981f5041a0b6416e827d05ee038c0ec473b8ab6156402c805b142e29d45ea871f803207e22d0c0490ab615640d08bef02b607e453a433d95b228c2027c55b05ba001c004804f152629941bf8bf114ea057c11481b50092098c0d085bb0ae216544da80570a3e144c19e8083010e28c42d0827c8b832a3c1cf8a8c8b4326d402b8083010a038c4c94361872e0e645478a8d097a0bf42168364867b2f4c0ce8a17027e022e1cd8a9a809f29941bf8bf114ea057c11481b50092098c0d085bb0ae216544da80570116020c5e9819d142e04fc54d80570b7215bc2f883a1074a2a3c54684bd06e20bf41b040078012156c027837f067a168400382d905ba09d417b85c10eba30422e0c2f705be01ec112805b036a1c7c0ff82310b9a173c2b5856f0b82162c39d839b0b3e2fe40928397022e018c002802b03d212f44f1473b8abe13e427687b68e3f0bdc5f489aa800f00242d0822500b60cf40da804f06fe2fc42ad8bfb05b20b7416f826304ea1c7c00389ab0e7607f44d881d7180e25f239dc9ab008e089402d85590a3a144c11a89c10736271c1cb8399137a26ec20584bd07e61e62003c2df000d1c7e4da89fb044a016c0da873b1326075c38f8a4d17aa2fe4092809917da276239dc047004602145f3471f836a075c0748bdc800f016c0ff8089000d1c1e1cf8ac28b430cf4027837f17e2002453a89b30b42022402b821f036a156c16c82dd05be098c13a89f9000e301c101898f03ae29222d0c04f06fe2fc42ad82d905ba09d438f8bfa867b013c1bf8bf10012156c2d08a751366087c02b808917f60b6416e826304ea27e4383833d0e3f1d7460747078132027c5ea8a148b43156c5ec85a10012089402d804f06fe157c2ad855905b20b7413182750e7626ac38381fd1362302427c89c109de2e844be81cf0ea2078c38f4c098736271c0a18c07174225f2603c047011e073c04185910b2a15ac2b885810b46000e028800301a11c1e02382df044a016c5f48235138207442ac8707097a0e5c4de4235812e08d25f4c13b0eba26b239dc1ff0e761c2c2eb81c513ea2e8601a80548e7707fc39d8089044a016c04f813b067b011c19e473b8eba1c2c0e78c071306284401a873a9737162c31f85ce8b430024027855b136a2fec16c82dd04c609d42d089fb008e089402d839b1526022c3ae8a171822266e04f833c8b4327ec112805b1536168450b875d82a22fe22d0c143008e027c3ae85a30b4215c408e859513b2020c04280e913251d760a1875c8b4316842d1856f0ae216a42ca8103010610b40458a8f0cd70e5c549462b81260bb45f145d185da290a2bcc5a3052b18e42ca40af97420342027c0af02c600ec0dc80090ab60b6416e82df05ee098c13a8ad90cd607ec5f58295036a06b4315873b0af229d44fd8225008e027c02a899301a2168c2b88595009e020a2bcc1b50a36144c245839900aa175c02381cf043e2fa44d08235810613bc2cc82350af2174239dc1b5142e073c02a89828c5706d460880550bae04ec0e789828baf073c4c042958abe156c2ac829500f602046078c11046217342b5862b0b3e0e6c1d283a109f2175c09d8a05140613bc25e888101fe24ba2ebca21143e287427784bd08ee13722cfc59f144a050c4f8459f827604fc505429584c6157c2ac873b142e29d44fd809f052a0e7c1cc83a5151e13e45498a9b097a10b4275892e852b2a3414a81d7068e264a14ac04702c603442cf856b0bae0a5412981988e772fac0b1851b0a26001c04b808f0e76263c53f81d70732122c0d6473b812e15644cd839f07320e945638be914422b3c25e81d7085a1cea4cdc08f0abe30240eb81a91306266c5f484f7072e2e6c276847712553026047855900aa260c5f483971736267425e873a800f087c1188be30b9a001c023804b0ad627e450085c1073e07a425e8a0297d7016402d8a1497d3025c04789a08cd7058c01d851f0a1604ac12e819a815f06e4004855f0ab6147c285821317d60b6416e82df04c609d412d82f715b22fa4095866b18121dac12a851f0a3a02bc4ec89cd139e087c09d8059008e027c5f18097011e2fb428e851b12fe279c0188397073201c400f8387062130265088c0d181119ae3358c0d181e07f4608ca17027627ea607ca15027627e2606c9f50276)) (q (ReplayFast.packedGroup 6 0xa2c4b545cf8ab224cc094850b0a3e144c2ad82830a9a2024211842904ba245c2278943016e02f422381131449067e50c819d13fd04a62ac80b50ea904464f886a5139902d605a86f7025206740cf89ff022228cc09b8047150e156c08a80190b9e29e410c805b0c55173e2ac855b03f104460cf8111033a15642ad811515b2006405181f90a16147c289855f0ab208543c4827b04ba1dc4140876682232a1c2ac855b05be0bd408a811115b2006405181171372276c02b80890056018c2c5863f0b9e08c410c85dd83f229e20cfc19d0bba067c28f851304f5177628f851304f60aae16f82ab172d067e17885590ab6067a2cdc4ef110104a637b859b0252284a2cdc59b0352285c50c850b0a261564178854b05ca22ac5d288b28b37285c50c85590ab60bc4172819f85562172094c6f7033e0bc450b86f7143215642ad81290dee286428f851304f20aae2ac822f059a22e2154c5e50bb902d605a8b9682530b9442e40b58a3e144c2ac80b50252067435a4129855217743268641057625bc4de40b5816a26b41558a18816b26b45e9812917b202d2094c263158a067413489fe816b06741318ac513fe011c0fd850b0a2615642ad8a6717ba293c0eb8163132a07dc2a58a87156a29e404781ff00a226e42c181290c7e276c2cd809b016a0a0414288b697bb2f541318ac503f615642ad801903ee29e40fe8a8697b3098c56282f097a726b46028a18979b056c0fb42a9935a0aa2155c19d05552e8e12e80a3022926b64d68ba2974b126445b4ba38596156450b82f105ca22e25cac2cb05e126b61658559172a0b3445c855b13592e560ce82cb055526b6179815102210aae28f85130ab209ec42842a98576142c28f85510ab20aa4155823d10120974352855b143226b416c4b8f83fa284205ac55b0252276c05a8117022104a62ad8128956b156c01180251372276c094c0a30252044a4d6c1fb142e07fc0fe89ad142200ec6004a81833a147c28985590d6b156c02782dd0d6a09f22bfc57f0bb926f62a8855c9363285425e8a1e93532e544c14971837a29c24afc6f703a21c2a37bc55b05ba1bdc28f85130ab609f416c82f712bb038c0ee492f868229fa37bc04f0ab2156c16e86b583522f3427446a581462f5223fc47f0d4a26a408c89ac8d4b047c08d89ce88ff274c507811d135d0d8623f83611365191653e839f14f50fe62ac815f17460fe43aa462d8ab615640fa81f903f6056c5d1457180922fbc0d2848314f515be06889f88ad7023c044897c88ff080c0ff8a4888f701240df8ab881ab011c041857901a911e604b808288ef024c047898686c307f44d8422f8ab22142027c04f000e061e2ad851f0a2609f416e404f800e156c2ac8187045e001c027856f06c229aa119cbe104650d860038009073e11dc534435f84c62fba027c19d045e001c004804f08f2284a027c009009e08bc003856f097a0d7c53883a514d211fc23d8971097a156c2ac8361085e15ac14f88828adf002423c822e8ad7154426e82a5172d1376283855d171e18d21b0c55912650d7e2ac842d12650bee322855c809f06745f5822f0012013c10f81b5000e156c2ac8a63142a01242418a7b073e0e943168a7d150604fc21680830b22164c2ca856b0ade15c42e685a90be216ec17d835f0342098c16b82df046e136c499435f83f6120c53d839f14fa002c007815d02060d7c524811700c226cc01d806c85f7012410f80830b2615bc2f885910ad617345d18233001e136c1b2422f833a0024027821f036a001c1b0839f045e0bec5318a1514fa01743168049074a2a0c2ad813f09ba020c5f1859505be15c416b85bb04c60692316c093011e28bc071898e89bb0e94541813f00ba01240ce81fb09ba020c0478089131e26cc2dcc79910f91376024855b0b2a15c42dd8c0303490bee2ad8559030f07d40fc818703b508be1b083a5033a0024027821f036a001c11782fb097a16e450984dd14e116e602d804902be022c0f485b90c7e170a26ec009000e06d40278361045e0bec25e85590a36144c216848d12510bee02d83a5073e067450f8a6b159204fc0af8ba30126023c51d80e3133908be02d83a5073e067410f81b503f607f40ff84dd09de08bc17d8a1f14d62b2409f804909bf16740454295852a16ea17dc1b50ab212f417d84df00921bdc35244df836a12f426f85710b76022c2dec39914d905560aa82f689bf18b426f42fb80b6271c52f8a71159e00ec024807101160dbc1c385b9156a15bc17d8c0a89bb0e940ce821f036a16f425e84dd0c5a15c42dd86b514e2012404546b5836a157c27b85590d6a24bc04586f7885a284a2dec05b074a0e7c0ce821f143e29ac5648049011604fc2dd85710b2a020c04b8399158d0d86003851b0a2612542de83610ab21edc0f1895e86c316f402d8007015e144c28d8495033a0024027821f036a157c37b8a1302be022c2db85b90ad615bc2e685c303d212f450f839709f2288404b84ef06c11bde2af80070a26146c24a8009009e1bdc27c84ed12c51bde2de8007015e144c28d8495033a0024027821f036a0e5c540895d09da1bdc3cc89bc92bb156425e84ed12b92a062af84f6937b29ac4ce808b011e2e9239dc03d00e116f602789bd000e16f44c7808f001229ec53180af043e06d41a0873b14fd16f62ad855903ea) (ReplayFast.packedGroup 6 0x9a0c2c2e910b9009e0138023068e069c602818483470e6c1d48ad2804f008c1d08023004e06e411381b90449009e0d38023045209b40138185874a2aea013c023027a01640c2842f004d06161d28a68804f08ac02280830ab2156c0fa81f903f6056c0b283a50b2a18e42dd85910c7a17342da822b008a15444bb8a8d14aa06fc0138185034608c40d0823b057e307a136c22b027a0164022808304da29940e3c5910c7a160402285590ab607e40b28a47004e071c028426d808a15642ad848306820e6c0fc8a9302b63062114c225044f0e9453d422586820e6c53f41a780460ea4222834107362b4a0d2c1bf04de000a066c21d044e2992011c023019a05861cf8ac306820e5c56740cd804603340478a9a820f1254241887a819b30540118adb1592016407d80450ab6033455581071506089425e816114e20b7413182750b3e266c6014161982a008c2ac8a9b009e06fc3aa4107808a15642ad81b917e229c40fc82dd05b207ec114815b02ca098c16f8a5f037606842db863d0b9a08c454d40cd982a008c56d80cd0372301454140cd804629c460a8adb00b204f4022822b0106165c31785e3085e25e42a88a9b037e033416982d1172e09c413682e309761372066c059027a08ac150829d183e0582034c22b0106165431c85bb0b2218f42e689790aa215642ad823704660b8c0fd81f702b616740d0848108fa2b12011c023182a2b2c03480cd000e30041a08c0c819b04fc02c82a3019a088c02280830b2e18bc2f1810705a206941cb82e5152506962ad839f0abe0eac27c888709de0d0454641078446011404185970c5e178c5e98a9c80d32b2c0668023182a01a42b8822515960e7c09f8059008a020c2ca86390b7606941a08397020d069654f8a69151a013c1fc4107844a01142ad8a6d1546057c24182dd04c6069a034cc151596008c09f8059054601a42ad85591106144c1cf851b092a21fc26d88870abe0e5c27c406980d20244607406994e6088c02280830b2e18bc2f181a48047305403480230372001c53c4023820e3054034857115960334011821f04522992011c5590ab607e400e836d06de0e5c0fa81fb0a260e7c28d8495027e016402280830b2218f42c4802313760e04335457180122ab2083c06915960e7c60a813f00b201145428a6314f208a406681070b7608a42ad82dd04c607042b8466b8ac2157c2ac855b072a13e4035866b01fa220c43f84db110d19ae2ac86fc80d32b2c066806903722ff41cb892e819b023c048866a80d330541658ba50a261564565839f0a36125409f8059008a157c2ad80830b2218f42c480cd183607d40fc801d06da0e5c03480fd110621fc26d84f9110d008e011806680d30dbc0fd80450106164431e85890a26146c24a855f0ab201a44dd806b09f21bf638086fd09b61bea4ddc9c1068226ea60dcbfd0682302a066c0590ab2156c54281f503f207ec00e816506da29841b780cd004e019c4e44bd385ca0b420d2c26505a5058604185950c7216ec2ce81a502c209c426e4acb982a10b45658bd314fa089409f8059008a306c6108082983730542168acb17a629f4112813f008a156c2ca86390b4616ec6118c1b1541308e2cb862f0bc62b2c112813f05460b441728a8e97a710b45e98c21811e2a3a1fcc1bf07f1307e240847d09b9306e16e8263183e306c5354c1f808a07045f74c1d84ca29aa5e9cc15085a2b2c09f8059008a15642ad81b903f229ac0b2822914ae020c0dd802717a530561ce8c15159e0e9c1a08ac2983709d42198c02810b023c04289b4983306fc2ce4bdd83fe2f7260bc39d159d30562168c1507460e9c55d4c15873a10b41d18341158d304e56d83f3141930462168a9a981f0e5c5694c0d95562a8c2168be098172a0c53f842d072e29f2604c55b054621ca602c2a317e715642ad8bf29807282c2168a0297f7161c5fd4c01953e2aac1cf842d15412ff6322842d15052fee53c822515592fde1f980d2925f06e44974bf5825226c64d88a2686cb12f41b245878446161a5f9c4bd11052fa6151886281ab0fcc06a4be1872e2a825eec2e905461dda5ecc5a7043a29e226fcbeb09be28525e9cbf30b212e965d282290456299a5d2ca73044e2ab2383c70715910fc617488a287df0fc41f784dc974729f4216892c958b09b426e459d8b3a068a2c7c0630b1e16fa4e6c55b10720b3443949bd808a06ec0138050935b0a8c167496f8436285a350c5610a26147402d805d145e29f4322839f072e0fcc205845f14fe114c35045a784460864543458784562a120f2c267154100161338a788007011400186130b7e0684005800503c9000e02285870b4e000a14ac2950349248e543826f13f5245e155885c80f315642ad8a4d00f229d245bca2705462a12352ca7505462a1a219c09f01a1072e1e484470865064e491835b11a104a645981290d4a2b641bf41298326072c09481cf1499064e4598129036a142c28f855b116e245c5d18192922f00645ea48b78ab6004c08a41cb839604a2352c8b3009a067435280f09167285c0e881288ee30d0451047678a3e144c13c46f7868228722c7c6130b1d1ad60a8812c8c83055c23045778c2615da072c40b01ca10022e7c013006204cc089422f8b9e08ba2f2c50b0a3e1a945ea8ad904ba0064009837f0325173e09485590b9e))) (q (q (ReplayFast.packedGroup 6 0x3545ed85c1143a1914047819d022a016c00d836d072e0e841b78083157e13e4383840b0b2213bc25d863d123617ec22383b481ab01142ad814501aa04540428099072e0e840b0808300b6015c4fc8a8313662b643504161808a165431c85a3068228145fb8ace828b067406a408d8042002c04681098742008a046c0cd00420e7c1ac800b0212170450e8a69011e0674046410980420e7c28f85130a3a03540ce827f06820e5c1d08a0514da2b3c205826f07e620ca06ac00b00530e5c3b84021801604a406a8021037206ec0ce814501aa00840dc81bb0ab604540518099003202140ce8587008a00a450189e314fa009402d80d3810601142c885950c7a18e42c085a30be60142014c0d5004206e40dd855b022a028c04c8019010a067400581290452161c022805d0106002c09481b9008a16442ca863d0c7216042d18029097a27542b7802504c601440da81aa8053164431e8581008a27bc01281d300a1008606980d500162e94010819d0052050401183a5140100a606a8ba501a60424010c00b144e06ec50b8a1f143a284c02e8021074a008a010c1bf011e002c09480450ab2156c04185910b2a18f431c85810b7600844f8826f04da068426d815b038d00860df808f00160084050847b139d00860058045137a014450880210052059400f82ff1435034e06a800b025206940dc81bb033a02140a2858702c206ec2ad8115013206740058129008a089c02e80830b2a18e42d1813f052a12f460980d2852b01145fb8a82827f04fc5064227808a29f45018ac900b60fcc1134229951e29d425e8a9c834b002c0d281610045069606a8ba5034a04262ad8115013200640ce80850ab2156c0fc8108834b0ca4289851b092a002c2af8a27142e287c5098483034a008c1cd84f9144213bc4b141a5890601740058a17037e023c022826504d905861a08160811b06945004085811a023c19e808481ab002c02285590ab60e741d483a701aa008c114819d022a006404c80a303f208ac1a38a8d157628044f0805d004a020c2c885950c7a18e42c085a308f601440688a69036a098c0d5422b8b4e2f6453a4229801607a61ce83a70dee28820ddc00b17e9058600581290ab2156c1cd81a3074228845638115097a00640fc8a7e8213002c094804502c2016c04185950c72168c0dd84bd14d6042450141bb808a28340848a7282c301140818a6313f2017413780830af215ba0a2c141141a280c09fc4bd13f1042613780d080f3002c2ac855b143201e453c4103801615642ad8a1f14fa01e638f8114804705040a28a0b033a2892005c0230016023c048807881ab02440478a9281170ba442c400f8ece0bc4006c9cd1145002e01181bb0016003402781cf0e79003600581bb06aa156c16e800d0432003c1ce826300b229b413a8a0505c60b4c04f813b01a9003e0dd800d0432002c2ad82dd04c60d5402c8045037e2fbc2df86130b32020c09f82d2801b002c0dd8355073a156c16e826305b20b7c022855914fe06e45f881f914da07ec0ad81bf043615d2005c1bb06aa008c02c8045053a022c0dc8bd90106164c31f85a90b8617c4005810902c230242b88a9f073e2a8425e836506c60034007836f020607a408b81fb03fe01cc4dc41618212002c1aa829d00b201140dd808b03722f6404185930c7e17c40118161154615c41688be082c30a54084c1bb011606e40118a7905e20b94451400b86aa0a7402c80450376022c0dc8bd90106164c31f85c30b520584005839d1545002e1aa802300b20a8c08481050016027408b81e703f607fc0fe839d13ce270452d803f00d905860dc839d14fd022e0458355088a022c1aa81610b7a29a20b0c355053a12045d2816101160d5401183f882c306ec2ac855b08f9022e1aa829d00b201142408ba50106165431c85bb0376058411482a314ce15c40df8483011508a601182a082c3144c240851b0652125401181610455071e0fb81fb046505861aa8481053a01640228ba5010606ec0b081c714c505860118355090208a4289851b0652125414e8059008a2e9404185930c7e17c40dd85590ab60e6c1cb816108fb07e423e81f482c32a140b08483174508a6289851b06521254536822915a512061aa834705c50a7609e8225053911f60ad81fb0b6906ee1aa802300f32a4c23e866b0902001c532804f153a146c28985590652120c24a89290e7206ec03c84bd072e2a3a23ec355152611f4240c399151911f63358023090206e423e466b86aa0e7454945b783f62f322dac059008a020c2ca86390b76008c0df8be30342098c4e644bb89de24d2240c3290a26146c24a8a6504522a7223ec55b0d4a21ca1fcc3f9181211165518399153d0fe653f839914f50b8e1ce83a7157d0b4e1d48c1682c3008c02c8adb1506058456482d185fa0d92150c55b10e50a7609e813f15550a560118c0884e3114c490426d852a020a115ca670ae208a6241892c844f020c2bc80d2844b0e6c551402788421182011c0270046157c1cd83a5075215c41138a9f044a2a3427c8007009e13bc53481bf0eb1089e0138023075215c41d2839b0a36144c1a08aa31526001c0278a6d092a120c0df874e804f008c013808f0122069a112c39b074a2afa083cac715a612f408341a787362a4a083c3290a36144c2ac855b020e29b2013c0230742) (ReplayFast.packedGroup 6 0x29c4094c279020f0b94080c265104102be003898f1352302204ac2e5104101fe00680fd0dae01ac412406d8ab2156c11486a5122d01a62ac855b10b2217421684bd15b5013e17a80cd009e29ac5478a3b00920ba40498a3b027a01642ad80831146218c2c880fd0c7a16c40a5404f85ea01940578095009e01fc03482e5074a2914516851b0a2612540d28a3880d30334174806914e6157c1cd84f9030a29b2034c09305d204f402c8069009215642ad839b03ea07ec106823517c606dc52d406985d204f402c80490ab2156c0d181f503f608345f281b714c1013e17a8065020204a4083806d0062056c007809305ea0424174842f03760e64024813d00b22b3c277804f00d106ee28d8513092a2b0c0d2c4831169056e0848ada8253001c4c389a907e1040617a8561025e0404083c1091485040617481090252271a04ac0cd027a0164003899314ca2a740848a9b00fe00c40248007132628c42ac855b07360e940fc8a93151a056c04a8483009e167203fc55f0ab2156c03f81f4815f0bd403280cd027a01642af816102020e6c1d284f9015e061c151810708f2164c31f85c3034a057c6028a72834b156c0f584bd148a0ba4278885e830f2a145178a7f05d2061627788bc820f041c55f412982361baa081c0070ab2156c4d3898f130e12f4151818482030bd40948101011601ec0668103001229c20b0c5590ab608a4352888280cb033409e80590ab2156c03281f503f207ec0b28187073a0e9c5358a8f14ae2b1c05781b702c1061e2ac80650ab607d40fd80cd027a01641d483a7015e0444007842d05a625c40b0c09705ca2f8a0a2c56114622a6c216839d08be09c45494101820201b2094c2f514c6040404040658a3e144c2ad8065151e29f4151827905e23074082c2e5102101961ce806482030124066813d00b20414088800f085a290c17480930106165c31785e3020104460848a9a820b0eac605800e811715842af855b042a04bc04582a3020a04442168a4317ba271a088c55b10b21dec17481ff135d04162ad8a31136a2a6c08d842d0db9022e53a89b3145e2a0c08d82e9085a1b9203dc0070ab6263c4c9898713520a8c045406580ca0ea4036c10914e10196036807b07520192080c2651359019602480cd027a019408282a302be042456780591536025c04185930c7e16a42e181e703f621f4095811713d6027604e8100820b042454140658ac2157c2ad8215072201941518111020a2a4c56781ff085a1dea088c9c7021310b400741058ab60dc43bc886503fe3042032c9b3150629fc216806480f701b406682f500f60ea4081c049027a016404082a302be040c2c9863f0b52170c0f381fb10fa16e408b81050202027c601410382062a4c51f80930105040e0418097012a28c2040c56108be29d45178a8314fe0ba42168453113d01ee17a85610abe0e4409783a90abe08542b0855b08be01ec1518081085a1b74432886f10b21dec0308149135d01ee2b0845f14ea26cc5178a8314fe0dc41748453111501b6066813d00b2001c4c689a1131e264c02480970546057c04185930c7e16a42e181e703f607fc0fe897d131600ec03d812b12fe01b404e8117020101ee15183a900f503562af84f515a627241b88ba8811b12f448b408588c2113a040c55b138e290c567811b06e21b6a03dc56108be001c2ad89a9134626844c3807988a621ba032c3711191013e0da8054809b099413389f680532aac51985610ab2117c5518453123d00864d888b2801709945394009854610b41504007800e002c0278020800f0084005855b05b206e401482f715b20dfc003895f150217941b0400780160084003855b05ba0ea413a800913f6050c54d40298042002c2ad82dd04ea06e4004859f075206ea005c02100ca002c026839f00522872026c079009901960ce8186809b002403d80810042002c02285590ab6284c50b81bf009a2fc40fc81fb05b20b740ad8bd6809b002c0f481ba8013008402680850012013e1d18006801301e4026839f0042002c022851b0a26284c50e8a17037e086c1d18009009e125424184df0cae18b2026c085004201942ad82d90372013404683ff17f102360058a150432285a026c0650ab60114046811501320134041805b00ba040a026c0210ab60b7413180450b22165431e86390b02168c06880210ab60b7413a800b008a013408889fb0bae2ae2046c02100ca156c16e827504c606e40058beb13e2301c50b406580ca0216042808f0016285a032c0210a3e144c2ad806505ba02340ce827c811b002c4b78a1280cb019403cc19d030e0082032c00b142e284c0df800b143e017401080450ab6020c3168595142a18e42dd835f05b9008600580450ab2156c0108a19033e067408a8085003202640328aa1073e2a7c1d18397074201e40fc8bfb1556016c0a18161010501960058021033e28642ad8115013200640428ab5025201740328a67037229e411584bd0ae202340a180d387522aaa046c04501a5019602e800b0042067c50c855b022a028c4ed8bf9022e021455a8a8708f6160c31f858b011a050c09b8aab1466089456c89b906e20192046c021150e002c50c855b022a028c4ed808508f6160431e85910436017402280828043002c010808d037208ac1d181090ab20e7c1ac800b008a144c2af855b0a3a)) (q (ReplayFast.packedGroup 6 0xcc2b0855b0b9d00a61738bec80170d6c0058267104900861ad8824801727dc4f982e704ca205a004c047009227da002c0070abe002c0dc80051432287c4c18a1500420e9c50e82fd142e002401481d705e2284410982e503fa1e32014ca17000e260c50c851f0a260bc407182e513e209ec13381ab0e2e058c0e28a108013285c1d38a1d009628640dc8a150446001c4c18beb141e04e404982e9001206d40eb8b8f17c500260dc8beb1432283c09c83a7143a012c50a8223142e024c04185950c7217bc2c8863d0b620ba417a80071306147c289800902c606ac0d6827b08ea053c073832b0826288a004ca17037228542af8a11042607f40e48704800b002c0dc80070a16147c289855f000a26545508a79150e00240eb854b05e2293c109825b03fa00a42168aab075215c425e804e80531d843cf828f0f050026002800b0012001c4ca851f0a26038c13d8a87037229e42af81ab02c6293c10981fd038a1c2a002c009001606e4285851f0a26157c00282a300da01ec0eb854b05e2084c03c8029073613f41d4807f01c609ec046808080ff15642ad8229153a069c275888080f3156c547807f14ad00a628f850b04b60a8c03c80290ab6297c03fc2e503fa1dda03cca9b005310b4014406d800a0a8c004800b0372147c289855b00f60bc4071827b00f201b4040808d00fe280a040c55b141a0b94133881080f3147c289855b04f600341d48c0300f22a3c03fc1e5020901e62ad842d00f22a6c0e8871480f70014151800b0372001c2ad899300f60bc403f82e510b101fe00383a9135101ee0038993133a157c4d380af073613e40884005801606e4115813d00122fac003850b0a3e144c2af898f14ea00140da81d70a960bc41098a4904b60b9403d812b13aa09543ec80ef0b4101ee4d983610112196c5f140058012001c00581b9131e29d4285851f0a260bc417280e313f209ec07780e9000a153412e881f0e2e0a443dd407984ce300a014c55b10b221c414787c68013002c0dc8beb000e157c2ac8009132a2a845438a79005215c425e804f00aa00cc01a80310ea2084c1b0847f0d95013e2b881b914f22a1c00389950abe15640eb84f7149e084c27681fd0f5d00a61ce8a33026a2a1c04981b904560e9c54f804b0106165c317861114f225d42b085510ab62a8c1d4845f155610b4229802910de112c25f829f054a0fba004c2f5001606e42ad8009151e28ec53e82e917d1002600581b905ea013c004839b00fd01a606f840680cb058c0cb4009809e002c17a807b0372157c00480690546019404081d70426021403c85610abe01c443e838d025a0bfc05f832480f3002c0dc82f5009e01a415185610abe15642ad839100f21a1c346835b0d0501e62af800b03720bd403d808103ae084c28585130a9606d40278069054604f41158beb010e01e40d4806d09e20272042c50b0abe084c289854b0a36122c043887d0ac204b4289851d0f3203b42038084810f157c2b0839117e60352040c00b05ea01ec0dc804f00d20a8c032805480d3157c27c818714e90026040800905462a6c52182e900d1013e1ce804e80f301e40438a31011226ba043c093010e26d203cc0830b2218f42c48079146229344da811b005a0804031407986c208ca032c5610abe15642ad803300621d4401b847f07261b7436f835b0db5013e00582f500f606e41158beb0abe15641d4808b01020514018804f09fa13a2027c56108be06e41d38065027a01540da81a903ae003403c804f085a025c0fe85d117c501ee0dc8007132601ec1d4810280ff01fc5218a8305460b9c034407f885a302451782e7114501e62ad8a3f159e29fc21682a305ce2162032c56108be156c0258a7b15862afc51c82a308a61a22027c55b1492297c51582a3085a01e2005c00b1426286450b851f0a260bc4094400f81c61012005c0070abe016400589951542299c54380490436003c03f80650736089427c809f009e11e204fc57114ce146c28983a5092a2a7c25d848301fe1eda03fc3a900cb2aac28f851304f210b45338007132a142c0778aa90a9a152441b826901c627fa027c5950c72168c07189ff013e09a4068400f8016299c543821b00922a8402c8a33026a024c00785710106164431e85cd009e0bb40de823709de0892027caa1155610b42b88a870abe13dc2768934801f2a1c5198093026a0bd4533821b00920bb40de80d300b215642ad842d17c6216445081fb03c607d453c400b80b2001c09e80cd009e04241cd800b133a29ac5478ac70092025c04185950c72168c0718a03183a10ca005c0650abe013c084839b09f2147c28982f10016041c007827905ca22f4277810114d9003e0f082f10abe0e6c2b0851f0a261544532897304f2003c132882105560b841ad855d0c8e18cc2e388250722017c103855b102a01fc3ba410780ca013c084839b05e2002c28f851302c209e4046810714c502362ac855b0546023204ec55b14fe270415181ff05ca1dda005c0cd027a01642ac855b153a29cc5698049012e020c2c985950c7e18e42d485c30b76027400582e5037a2f8c2db81a0813b001c4d3813d00b22a1445b815f03ce07ec0ff89c910fa04ac08b809d13dd044600385590ab6263c4d082a3097a166a084c51f0a260bc40848a8f04f2307404a410985e2147c28981110212) (q (ReplayFast.packedGroup 6 0xce457d43d98a42145420343d78a6a2e4a1dac4930a2a123a1d8c0eb05ed0e4e1e0815e872314f4027438d8c0e18520b7c16f03550e0629a8b9886e3156c2b443658a060f5c0d2436380c60d8607482f686bf04240af435d86b62dfa19ec44107210cae5ca81728653138427b4327817e04c2190c0b102610c7e1e1819c827704ec30241738aae0aec0b9430985ba0bc2182c0b50afa13ca08dc55702e5046608d811916420474586411b82362cd2181c15105e509be13782fa823f0a740af411b963e047c58441198232046c5824187880a0e94203417383c6061a0b8c17102e6149a17ec52702e60ad217ac0c100c50ba623281a485c7010c00f42e188d2150429342d385aa092402342d189561ffa159c4290a9d0ac61338b2c855f0f04207819c855b02f403c42ab8a32030c03c42a78a3201e2152c43701050a8e266856885430c7c00b8326853f00f41c0830106410a7608480cc852b14ec5da427f82020dda13ac24300f1069e1208274820702d408181a684f70f2c04640d581aa171213ac54301b209ea138c5350ad109be2ff819c84db063410c426181aa2f0212fc0c70131048e059812284bb17e412dc1390411095e1218046846f08f40b0423580ba015c11a423380ba016c119423587620dda119c465034d08be1e181848457119c03d4229806201ba086c0a3024a0432006c46f0019089e18583090a4d08960dd832084470f2c041421984822eaa106c4cf0115080605080da83fb06ec19241878afe061a0fac2ff064107ae00e832283d3059c0cb41e78a6215a20f2c167033504fe09f80d083972e740d241c7803202a403c819a838b0bfc19241bb860a0c0c29341b9820e0332004c017001106de060840880a3011402841a78aa613020d2c52b08e5019e02b8066834714bc12b41a18a5a0f7a0cfc52d07b9067629683da830f155c15341858aaa10d20b0c5570559057e29683d882bb0b045bc415b8c7618da0a5c63b0c39051631c85da827f17b42f5413d8bda177a09dc5ed0ba904e62f685ca826b17b42d741298c361862088c61b0c19042630d8602820f186c2fb41058c3616b2081c6330c49040631985f481ff18cc30f40af8c9a02ba06ac64d0c45034e31785b2813f18fc04f40d18c961572066c6490ab902d6323855c815f18d428340118ae6004204fc56d002102762aa81ca813714ec20e40998a6a097a04bc559098d02562ad82b0811b14cc1f1408b8ab21322043c53307d1021629983e4810714cc1f040818a660f9a03fc559099501ee2ac84c480f314d412e40638a6a0982027c5310a9501362ad82b2808f156c157402b8a722ed2014c535173d001e00389928047001c4c74021800e25f2006c46d003d002e31985c6801300740cd4003827609a4001400580122a3c178851f0a2600140ce827b1406079404a8aa08013001407d851f0a26067413d822f0ab601740058ad917f2045408b8125003200240cf8a871372276c0238089005600340dc8a79097a07fc2b88063074e16340d98a9f0c720ea423a85ef0eba2aaa006c00500162b6400489b917f204944ed802b01f6067c0238a870ab6045400c811700ba15645338269037a177410d808917de07fc2c740098016001456c851f0a26067413d82f10abe021400481b9042a0034010802303ae0d8413387748047001400580850ab604540098054804300140ce82f100162b6407d851f0a2609ec1178009037200342b0855f0452099c010839d072100362af81b9042a27ec4d589f905ca01ea004c00501f6147c289819d04f608bc178800b010a156c08a809917f22b6402e85610a16157c28e8009009a03340108391073603bc011854d080a054c01480d10b4a18bc2cb8083009e022400689c4809f2a6c54c83ed16fa20c2014c5130a1615344fd8a09001b0b945be8b7a8017017400280fb0a3e144c0ce827b05e201fc04581b50016067c5198a87008e04dc0068a670372075c1158a79149e07f4315400d85da03ec0cf8137008e0174117855b04d2086c408862b03f6078c5f88a788017022c0da800500fe0174178800b0372075c115800d17aa050411580fb0a3e144c0ce827b045e0bc404c80a30052013c51589d305ca099c5f6404f8282011c133804e805305045188a4d13b2099c014400d80ba06744f989fb010e0ba4040400b800a147c289819d04f60bc4045807f00160032027c55b01260ba45f18083102216540f1863913aa168c03c400b833a03ec117800b009e1584285851f0ab62fe408a8019014604cc12e806b0335022e002807f000a013c02a407f800e265403f8992801b0bd40ce851f0a2609fc02e81b501f602d4006835d033a002406680870ab6045404c80a3011628b451589d304de057401781a1002215dc2df408b8ab604540518bf9022e0504066819d0012022c04982e917fd022e0048a6513b22934491815d179e01e2043c19d13e627ec4fa813901260ba45f181fb03fa2fc44fc407f843a01fa042c05d17f2049408b8ad9033a001c4c989810ad625f44bf821d008e0504015808500c6162c31f85930105021600381fb03fe2fc44c7408183721564025868f14020e9c09f407f833a001c4c984771302261c0a082e9000e06744c0804700ba2fe408b8bfe80f707fc3c6407981360342036c01b00260c92010c0210019002e005800c809f) (ReplayFast.packedGroup 6 0x132c2cf8781082e0c6416284e88b270afc2c943d58ab607cc15a8019003a0f540b844cb8b3e1f3222ac55309950e361c684548b5b090c1564305845a0b0418245a987a2149a0afc7e7082e057a2d3c2db0129169616087d88b470c545d845a18502226a0afc3c302be0d6c404459f87860d6c20b815f862a0eb40af837502021802190c5530641123e2cf8289091d167e38682930f75167620d88ee8b37105c4204599883622422cbc5970fee105c3f24597883610643f145958832209a2c5c58b05020a0c3934415851e0a4414287168827105420b841b0825105620a84190b291056471841511d91656208890a8827104c47245938ebe0b043e6447788ee1f622c8c7db05821daa263c4c70fb5042e08581f28b1f1e7c04e879a84a3093c128801e8b1b15542a989308b171c64146881e8aef0afc2bb45898aa620d44118bc10c122e1a2c3c4270a9d021e21f80868b0b0afc162878c86070a0441a42d585aa0c0a2c1c285107115ae0f0856a810f109c04343218aaa24ca104c52f05f602d42e9800b0346082402f83208b03051c096457f882e13a62aa84e8886b092429e84348afb259c25489528af30afc1628788810f02fc04341e789a6079a2bbc2c50f0915d6162854b8302152a2b9c2c50d9910d621a80468ae30afc162878a8adf1d8c16087d083e707cc15a407d80fa1f6a2b6c2c7058a1b222b5c2cb00990dc629984d3087a0dc22b0c353069e0d0c5b8454b85f6174c0a581a30a9606922afc18105f6052c2aec31705d1154614087728a9b14fc293454b862602c4040453b89a613f228dc4d309f1142e26a84f886bf0d7c310450787822422282c285109913d620b831902bd13ce2ad8b9289d703ec0f082b489d30f0c08f44df850a1db2260c2c50302130226dc801095a203a265c2c10199132614788a6898f0a4c38944c58a12143424542d3895a200213cc24905a60b5429e83ed04f1130e2a0827c823f14b408f44c1816a03fc0a6443587da10d225fc03b00e912ee28c804e86f306040d1850506f1124e12482d501290de620c819c820f0184066810706f1123e145870e8907077c114821689030a14428447f85aa0bc214ec29d034111f61e0826e88f714fc24544798ab6092417044778e220a1c3e1446f88de1f9a23ac3c1120d11be44b828f120911ae25c84a10e85114e142884888970a3c1488728824f0a3c09344459206129c47c43bf92d2129c4aa43af87a2007a1cbc28f116108d611a87d286ef0c640cf436d874613da18dc54104f1029e053810e854b14e4245427f851a0a0438d426187a6149a12ec3c3045e17f40af425b80860c9211bc319156503e607c80f6827f0afc09f82ee846708cc458423585121efa119c28f12b5071e294852d0fc906e64a082851079053e0a483e2829b0c641744127850a206a08bc1491175040e3eb87c10512202a06ac319034902b62a98465020501f614487c48007070400140678142071a016c02d00cd01de1a3814e80e70ae411b405b80620152000c001099a02b4358867b01aa015c02e805b09a211ac33440398076066a000c0ad0cf606e4000805700ba097406a40018002015c02e803900b62c5c33d84d503e6059458886b3030219b201cc67b015a03541b7831b09b20e5c01c40518646020a01cc3a309f5000633d80ad046a09840dc827f01aa0dbc03880390e76159c02c805d00020b1433282330cc2189c0888185045e0efc040865e80030dbc038803b006201cc08b85530a5e01dc000807d00b2017402b805b054a2d7459b8b4b15d6049c1b68b3f00a21614069814d08a6096a130c67b015a03541b7831b04c201c21b6c17f02f6199218dc27f0373035402e805700b606e4162831a846f016402d823684c3005c1b64235815a19ec06a805d00ae016c11a826103720c6e22586ae84c319ec056826107520e6c27d42a586de01c400a81f284c314bc06a823504c20dbc26c42618aa613543588261046508d616281b901aa017402b827f046a199213fc0d500ba015c26a825d8d6208d611984450c4d06e635b84d50ccd02b633d84750cf6035402e805700b6134411a81b90aaa198435180ad03020c6c104827f06f102b611a84d100ae016c33086a30d3a060412e80ac84ff04e42fc423589a20b1433641b98cf614bc0dc867b01aa015c02e83ae815b017402b80d506ee0eac1bc831304fe08d423784d10ace016402d842508c2021c152812b015a2c2c2618b0688eb09fc35c447383020822237c0d500ba015c02d86ab09a2198c354846b858a112e0c082090b921116083831706f109fe13f80d500ba015c3138107075f0ebc1bb427f84661aca12dc27f0169081e5c5820681ab1acc02b805b0952111406a84d3099e1adc334823303020b1412d862881ab111402b805b0d3219742668181058a1a5c10480d50465111626a84d70d3110d61248278835f058c0d744338a4a09f2217c243012903e610080f8885b0b1c1648768883b10dc04644098952127c259894e87bb2e9c1a383dc87f312dc259874687e305940cb43ef88d6007a1f6c16b03e502b609280ac87d3133c236836900f50f9e0b181b287cb0afc11d84dc87c7185c22b43e186a20d545b843db87b62be41a58afe87b70cfc1ed40678406019a1efc1e31705053e1a8835716e504de09b814e87bb0d541ab8b7687b7))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc225875b051a22fa098c11502610b9e173832788321672190c315120901ae035833c860b02f403143038b2e0ba4147828105fb166c41542e985d2225420b88a485d310642cc42e7920a105c4a442d585ca0b9c5a042bf83aa07440e18ae284ff131c40742498e2609fc3944235875a0922103c2070469092618a841716e908d62c58476840f105424741e189521ed20dcc37d0ad105fe0c0817f0e11057628c8bb482b7126c4b0412f84162eaa093c4d90ad1042e3da8181101502fe1dd851a815b2ecc496404d87860f24472400b809a02b40058249048602fa056c0ad05aa013400582ad017f141440040ad815a002c0268bc3015f0e5c40040ad809a002c04ac8b10512213202fc1270469002e026800b12b50136005804d0486092402f809503721fd204ac0ad017e02bc21f805f009a092411c8525012a137a05fc00b00be013412187f70a4a02bc21f87a304720252057c12f00be01341248239015a137c23285530a5606041628285019a02d45e082fb104e151c08480ff015e174c1b28378815b017c02682430ff1017e026805f015a02fc02f800b12d502fe1248480815b013402f82431011017e1ff805f009a0924121807c812b11942a9852b0ae9017e0978bbb025e10fc2328553009a092411c852b0016017c05687730f361e7c29b83c902b6182c04a858e815b002c295804d0472090c124855308ca04bc02f8525015a10fc2ba40ad887e1f0c3f485370fde0f240ad860b013a025607d80bf0d69017e005805f009a09240ae800b00be15c4097843f08ca154c02682390a4a14ac2a5405f809a090c00580950fdd01360268943040e2eec103810b03c2017c02682d509be14ac1628285105e20d41e484a7107e0dc4411858906b602b2085c10b03c10abe29f852704f311a41f741e1809a002c4a4410b80be01342644087863a020202fc04d055a1fe2026c4ad025e2eec13c800b055a017c043849301f61554295891d101e01343dc408784f2002c156810b03c2203c07d891d0792021a0f0cbaf056a113c48e880f0f72215c1f684470302036c5a482691651017e0058279055a203c2aa812f00be03ec005880f0ae215542958bc10c12027448e405f8ae210fc29582b50f720784068813908e6017c193415d8aa21e2a04ac12f0a66002c29588070ed21fa40ae8447079210c43ee80950952202a13cc00b126d082e0c4818f003d082638982850e35081e256812e80fb01f4142828f1041079e1448896825f002c4ad800b0f7204bc2d6800b0a56163440784c112d5061640788bf0502215a0afc543178905762b885a4827f0f44170412f80162412088c78b0aa21da204cc18f0131021e2c6852b010e11943d8804d1261021e04382c50b1e04bc3b9408785f603340438111013a20da097c0870c15025626984f28017002c49d800b12862edc005809504f22ef42a984650a5624843d287f9025e0b1417d409580162ef40af8095027e09242a9852b1242243446783c917820d6c3048184827f002c5de815d114d02560058bbd0129042e00c810a812b110409f82490ab6079c0af88a7124214ac2a98bc10c121e944868095079206160c280ad89d602b20afc5770add057642182810ff104fe45387a508ca154c29582c1027e0bec097c843121a04bc3fc40958aa61fe44a38181012904fe18187ec825f0f24043c23b0a6e056a005c3ff176e002c043812f124e2ef446b8955122220041e484470a5e10c2097c08705fa2ef43e982c10ec9021e5de812f0416002c5de813f010e14ac097815d064202d407f820902be026c2cf879682bf04fc0058bbd010e14ac097815d064202d407f82090136081c0af42098fbe23743c8818105d2026c18c88c4825f002c5de813f010e026c2658896810f04bc043852b064205745e0860904121ecc1ae879c841314ac19080b501fe2f04304820904172024140839110a108261ad8b7f0fd6081e0c0855c82bb0afc2c84087825e164c2958321016a03fc5e086090a621f7c46388dd0f22060404e828105d203ec4128313049214f404383d4827f2ef400588a30a560c8449987a10fe22324160855e825f14ac447889d114622e43ed83c9088e1614218409586b208b4160852b01a204e4105805f02ba02d407f82e9097a0c4c1c7830480172edc00580fb0642025445887ab1222249c160809d022203342978bbd10010136162804c812b2ef4295800b01f6156c22081e70642025409f82c109522e44097413f8f3a1e843b5809d0b0a2e4204ac0950b0a1f6a097c935013a246a04ac8a3113a01365c8809c8017002c5de855b0882079c1908531116220044ac87ab0a5e08b4140884d049214f421a83d5059602fc2c0813e801714ac5de855b0882079c19082070b0a002c1658435012a0134157823903c204bc0c08208825f14ac19087750f3a1e841e4853707ca11943d9400b8ab611040f385310016092429e8bc707a9002e2c28321055e0a0429588550eea08b40c080b5027e002c0a3820b00be04ba157c52b06422084451889d117208ec29b83c908ca1372103c3210b22202440687db0ed61fac11684550af604242f382af026204b402f8147040e15ac17742af816202fc15787e685fb0afc162878683e7156c17e81f2840f0b041168206871f0eac1c7437586b60dd2265c4cb0faa0c642bc857e8997) (ReplayFast.packedGroup 6 0x12b446b42a9859a2e0c15482ee8913127c2548742881310240ad84ad094225320adc40912ae10240ad4485803a07c2239c0190026065a230c4d317110a8e2ac82a288b3135427e444d89d608621e8c3d10662101a20bc4690662122a1fdc01f016e132a0afc24102bd0f86223891a82c308f4163818102c2078c239811d034509ee20f827a820f0b2408342e3890a1224293417182e207e20ddc1bb05c508ce119880082370aec11f811a8073135401c43bb916a21fc166884e86f3213445882cd10f10dc61fd83f70a4d0c1644a86e901661f62153c54308090a7e29a816303310a46299841681970104065403d807a11620a7c2c3029d0a36416886d059a225a11bc34b16ed04861e5854c820b0334082812083db1464291848a83af06a40ee4151868e0f82099c2a7009d03ce0c6830480730634109402782a202c417b80f3004e0a3c12a8285007201ae256889880730bdc2b1803903ae13f45258a5909e207b201cc4ad1035009e079825502a202c42b285310a66158c29a823705ee226c4578895004e02cc45286e902660c64146803b05222ac414f8325003a00e403582a0852314c417b8563076613f445d428d8a6214cc44a88af063215940998a5914a200f422c833f14a508de11b80f3051a09540a88379089a07ac1b880b10aca14c429981d711ca243c1dd873502660c6401d846105220d0426382ed146a071451b44c78a662a240e28a8a88c3142428880e7098d075e2848511178a036407881d7094d113652582ed145108de079828102a214c42b18831004e21041bc83b309fa214a079c0f3046d009e2b2802686e32a541768a4081e70dc40a882f70162158c29a84ad0fa60a241bc87bf01b203cc27e84210ffa0ecc3f94379947a0bb454843718a6a1faa148c98505da264211bc5350a62203a0a8c1510a12144429885630a6a13f411b89190fd2243c148837911360a0441884970a6e244a11bc15103d6158c27e837104aa1424298850f08c2113407780e3159a2a542038a5d09e200d44ab8459046d113612a856309fa146c1aa8a5906a20d541a38ab1089a2af228dc4610a62267c4c8898909e2255c18c833f132e11344cc43718a6214d41b84151896605442b1853509fa12d625687fc82a312cc14781510ac613f40f6c4ad1159054629e856302a213f4250851b096a07b405986fa8a37143428483330a36142428780e48a7b054429985350fd6239c05986f08a6f06a44ae827c8a370ea424544b58a6a12b425087fa86e3202c298853509521ffa148c531096a0dc405983790522054435f437982a20eea1b8c379051e0dc225ac5310a6614d439688e505221f82253c535006a06640b281950ac6016c10a444d80861162222c15701c6101c2094417870e0a821ddc5310a6a1fa4298853311ca02cc37743598a6a14c4299859706b2060447b8417127107ae0f5844506860d4c1ab834f094e10341dd844c894f14cc558899f157a126601b81c4889b1034058844d094e0bdc24c80f2894f103428485630a1e038c202849d875213da24cc5310a6614d406c830288b314cc0e2444d873226621ddc56309fa1424299850f07760a844cb844d01c61164202444d8aca0e6c22e4445888a11842068531082e256c23085650a6214d4254880b128a02cc37f8153089a1172230c5310a661182222c53308321112230c8f7049712a448041ed8a6607b424e84a711e107b629988f5093223ea0f5c5310a6614d42a487e911ca02cc3778531081a1594299841302a611741cd846082c308f40f18160835707b40f7819682db06ac0b68baa80430aec0104015802a07aa038c24b003d00c6018807088ef0104041422b88ce11da040c43f01010736270822a838707440e681c3168d12be0d481da8947128c283417d8e8e1c440c0870882f705ec0be87fe8947128c2578745093a1d0a257c499094e1d2a251c4a3095e12d44a645078a0e1d1c25487568a0f12dc25889568a0b05c40f843238026006c191426784d2099a0b5c16b035513ae120803f00f113a6021819a89bf13942464205867a007c05b8078835b090410281ac804714d401144578186018a1b6c36d09c601ea124cb8103b503f612480fd05060a3441040fd8fb60a1c3e2409d81fa0272048c09108ad099e1338b50834302cc0d044dd89aa13da265c643033111de2668476805b022401644c9831a2eaa24ac0db048e01e220ec425083910560c6802884c3025c5c6849480ef01dc20a8afc8497092c13040d781ae09f2263c1d704f911ee19984e508f51306140880e897b03bc09942d585aa2d7c1768b448837150424842fd88360bf2218c431117d124e2a185a885c304942d3420582c6057a011c24105c100860f18204800f001c0118020891f155c2a98882890315542ab887288ef138404b41ff971a0e7c1da402397e2257c0ff802288ab05940fb444b8602007a190c32111c110d629280788837106c2ca41c78a5e071a0d6c1ad02bd0d761ae87b8886322241668856882b0ce458043ef87320fb61d384fa809b013428388e887cb0e7427b43d58e5e105c39f439785fe0cf21c7c71b0e460b34394437d847a05ca1bcc735051a226a1b8c2910e490d764b581e3111109862a1826086b707c404540b98172007a19ec245048e007a125c24b06790d663d184170f290cf6126801e84ff)) (q (ReplayFast.packedGroup 6 0x2a40eb840881530e445d983e2812f0e9c03f400d86c60032020c8cd11be240411a8944801b010404b80a9016e030400384cd08b2138c0064125899a0ca2006c3f10019025e1f083f8801b003404b40f596ea0d5457e4007800e01de1b082f10c8609d416e4007800e077c020cbab048a02a40608219040a146402782a9065e05ba003c0a9016e00fc12c81cf09922f4417882f7031204ac07581dd000e153c20980f507c609dc1f3804100ed03d617b82590992075c1848125175d02a603c8519009e02a40ab842b01e902a605482f2839f0fec17b80eb0a9e00fc22c8065057e002c3ad40f58c8603d20e0c1cf037a070457641cf95d2073c5a742b1856209a41328b3085630ac45a9436397420d8a20ecbab082b06241f140f5892a03d21fdc00b07c20df61be896c87cf090429a8227003d02a603c80a901e10f8e0d981dc87c3153c0278519076201e21efc49f0952254217ec2fd128d0f6e291831083c721a40f18792876b078c3ca437d8952256a17ec3e1126901be037855085eb10dc061843501190ba644988990b462232124c24304910aa6235850484bf10fc12f42738a52124a054c2730151021e1e6808683330fec0cc4045808a2f9a0dfc08f037d07f615b82a881330c4428b8490808314d4020809903f9082e061843508390326064820b00c509be19e8205003204ba124c57104e907ce0c782f482df14440b74155898e2eba0a8c869105223cc3c983df112503160ef83e703b902e6062818f031202e2062cbab00c6031419e40b9867a02e403c4107851e206202fcbc9095d002e2a2805f081212b402f84a102a2092426f8845020e002c0aa81f2801712b402f84a11296137c422815104921e9c0838529001621d411f8173172a09ba124c4df08d6064e01c818d0491041e08384a1095a054402f84df108a0b1c0f9410785961284256805f0a5223c437987a711a20c544a5855311a2064c08342d380360812165c4d3179509be256805f03e70a242c4415180be128425684df108a0a143fd411b82a20f6a051c0a30b4d02be49384471221017e02f80a789be12b404a405f80be0b1c0f984ad059501ae17482fc80bf15ec2a48459095a02bc02f857d014e0b2c08d85ad03ce09d405882890a5201ac3c386e707820b24137411b895a02bc16584df06f214a414487871156046c42d40af80be0b4c1218029015e2eba169c4df06110b2e26f884c80bf12b426f805f095a15f426f852907fe2f4417b856d028e139427d83ab07c620ec142858483e70a1416940af84ea049417b40a7814e02bc25684df0a8a12cc0f983f9109210541448309115907ce22c80a681af0c5446940af814e12b426f84590a0d029e05383b509be15dc256884d05ba0bc414488b0814f12e425680af096612b416584df0a5207cc3fe88090f7e1d94053811b01ad07ce25984ad0596137c0f98547014f0ffc05341f389be14a4142876f108e0df440940a78a7e13942bf833309f61484291850d0736102c05381f2897312b426f82f100bd09e613c848c876b15141fc84df097218c41da44b98972018c10443b589ca0ccc1da44b989be08240608bab0a6a05bc198833c8413137c25c820888b313741ce84588b13128445441938326252a1d7c3af0b120af41648776832f007400b819689bf137c25684a112a115fe2728333091509362b184fc8193032412644df8afe137a10ac213007608522c4c2c3075d137e25c84ad0e9111de23b808c895f159c27b40d7895a1f2201ac1d7095e00d40d4854101ae137a2c2c4ad0fe5160625688f88aff06a42a0857b01ae075c02984df84f2137a2bdc4ad0af5093605d801e81af093406b457d8aa625522bdc4b312b115e61208643036e2eaa2bbc27504862eac0c4818f0a6a156c157c0a5016e0aba174c28905d115d61508310887310e41c0403b807606621e7c043079d098623382608ae302dc097431d863a14da05cc0c50171097e063825f0a4a023223ec4d304e10206063843501010ad6296847c84cf099c59741ef83de0ad22b6c56d0eca0b2436745058a0a1294258894e8a0b1d1c24d874c858f030c3218bb9061105be29185190a3e14940b7849081171414045413b858e04ea2b7c0ef08bd15ae25488848a0f12cc2a343bf877e15f21fcc507095a0fe425c8744846f00d42d541a1867208da09dc1a1016604ea038c543080e0f6428e852500e112ae39588df09562352249c52b0a5a23da038c49300e114f629e8023861a008a2afc557111115760c68062805b00b45cd892a829f0ecc0a74117928a045c37f413b8276068a229c7fd08a6255a293c5190a22149a2a3c4530ff902a605480da8a4f147c2928170815702ac08944178a4e151a090c53302410db6266836c86ff14fc20b4087887a021a003c37f000d049609284c6839b13340e6435b899a0d6a2a8c4d5042d048e163812280cf004c033446b895a11aa2a6c03f177d152e01f819a8867145c21945478016135c27941858a5a09ba081c103030a20741478852830b0a0414288ba80fb01f40c2453d889a081229bc43d010505760ae8baa8a4f133c279451b8c860864060806489d70c6414e44cb86320c5c46043af875e1b1c15b86c4875f0b0415d86d8853b14b414e4041808207f20dfc045037e086c5f340a5814a0eba263c0a3021d0cd61138334859b) (ReplayFast.packedGroup 6 0x1c0f98075075e0b5c24080770116021c03c80ab012e106418c8b1916462ce4254816e810f05d4240811b0a0614ac17d85ff01620ddc0544063800e017c015801705ea14ac1d780630162120417d85ff010e025c20c8319033e0f0c49b4097812e20b2054c4ad0495025e00381e71209022e21884190519021e15083af05ae02a4218819916c9017e00380170852109420683af00be05d403b84ad0abd01de256811b0332140c08f824a80bf001c00b8429084a10341d78063016202a40cc80d6802f001c1d782d7010e017c00b848f0a9e013c5db840d0a3214e403c8bab016205d422a807706f2022c17d80d10bfe04f40a88185063e11d203bc3af091e14ac17d814b00ed022e2968a7703c623ca03bc49b02d2035447e4017802e0564035c55900c62eac06085250a32148c0454017802e153c02f401780be005c09f8189031e081200bc05f016e021c15080070a6a007400d801708da032403a806b1766025c1de82d7022601dc0ab80ed01de039c11b811902aa099c369407785ae0ef40ab849b01da03bc08c86fa80d7001c16b80b7002e01d4035805f0a6a021c0648423081a0ebc03180b100ee02bc29688f8815f0bec2ff82e9015e1bd40a7893a80ef113c00382d705422ecc03b8b4d089e11c403b8b66827f12ec5d540b7816e017a064c443054502de0038bb301e901a643b884b12a608fc0ad405f80d205d40038087075e02dc02f855f04e625ac17d895b02960534482405f80d2063c0c4813f00d2017c0c7818906b60dac13740b7800e017c00580e500c901ae2ab89b70dc6219c030877e80cb12b425085890512211202fc37d000e01a404382d7001603240ac80b7077a0a840358b6516da12b403283b300bd05660c78189001a047409fc46d040904760f8820c816f021c21580070016032415083bd016e119c20440b7800e002c2ac82d70a6a02dc03c837101da055a05bc069097e001c16b8259015612b405b80ef02321bd205bc00702ae0ff40ac4069823a2eac12285230a3208e428f852500c6030405b80b1000e021c1d7817104e6061c218855f00d204fc4b5815b05ce13aa034c0070862030405b82d706b6022c1cf844b12b606645b08b65068a104c0348af083330c5c18c88c2830f001c16b800b06b60e7c22580c900d62dac19c8b6482e3018c058808706fa001c1d7806b0151056e43b81730f5104fe09f8794823b018c07681de819312b41bc40a9890202a2045c535001a133c04540a98a520bec2ff84ad096602ba043c00705ae030c22b80790312063c2928519048e04ac5e384310192021c25f80ab023a107c13d80a90ace0e5c200839b075213e40ad411d80e2113c59e8b2516360474381415b8256030c03c82470a32149422b818f0312001c16b84310192021c0b8841f01520e5c20083a903da056a0b8c0710156113c59e8b25077a12fc5b78b1b119a05be08e86fe8257002c095857a82b30564078416989fe140c231818511f9057e16482c10dd1055619f833916c504fe47f817310d5046e29584a9016a132c07f81a481eb0eec24d837881cb08ac0e684e103fd036608785a6812f07c404b407780ee0bf206bc481053a241205dc369041901fe236807e815f23d418f892480ef01dc05d8497015d02ee4968447122901de49f8497127501c64a48937088e2472019c03300c5019e108821709a205c2003c07707fe001a032c0d711e9017e47583151195001e5e88006803f07843d44007803e147c03c85130a3a001c17b80eb01ba061a00fc007176e007c10c805f031609b4003844d035a090429a813f0331017e003801f089a086402f801f000e11343218219031203642a180a50762061a02fc06502bd007e00f806709a6017c23e406780ce0b1c03883990176097c1fc40bb81ca00fc0e280ba81cb001c5d5824501820cb410240bb876203d2038c0670666001a033c01f000e019c17b80e509a61272033c3f900ce107412283e280cf001c29f80bb00ce046c03c803f00e205a40b18490823705bc05dc0070aee0c22038c53504b20aba033c16f1755007e00381550432046c00f81ad000e01c41de81550432190c226811b00ce090429a815f05c60fdc0fa40678482150c29a8227079602ec2a6401f8482001c2a18535044e113410c826d0312007c1d283d300ce0984153411b800e05542a18241089a01c41de8535058e089408d415587c20552130c53506e20c2c10242358542046a0aac155046a031212fc41500c508d60aa82c700e20ef4003823500c601e40c782a1067a0cc408d4235800e14d40ef803f04b20624157415580e20fe2072c15500f2149428c80e482ab0374075840280e3001c29a82f702aa0864321844d04820364075807082ab0c2417b8007048609d401480eb01ba08d41f6840307b20ea41b6850b02a908d61cc839b080501c62a1827d02c60fbc03841f587ba07d407ac0f506ae0d3c1a98afa82af08d40ab833b069a2da211acb6315e20d045b041218ab2119c090408d83ae0a8400a80c704be0f3c04640f581ea0d2c1a88b0283af10fc22082a0839f1384130415795e60cdc57a4007858e001a04bc39f012d02a621a8084800f01dc003400d86d209ba003c00d03be001c054812b899a2f2a054c00d031207cc00381dd015209bc23681b309ce0cbc1b5848b07d2145c2ba40a98312))) (q (q (ReplayFast.packedGroup 6 0x99438d82db00522d7c0158b4f04ca09d40e080e905aa2082014c2db085e03ec13a80b1048600ac04581bd00520b9402082d505da0bac55280dd05c20ac408286bc805309d4014803f05b6095c01587170562080404382950e4d022e13a8029007e0b6c12b829b04a600ac5a982e5043a0234043808a811b151404682db00562d4c1588b2d02820b3c2f08145052d023614a820081171c9c40f81c101be0ac2043c1ab001500ae043802b02ba03f2015c02b010f18c40b68206805700ac0d7404d9766013203dc6d5016620aa03bc01d00ee1fa42d0883080e30074229406f813a1da2032c17d00ca05ec0bf876880cb1d1c0bd87a880bf028421686d0809b153c17b80ef018900e60b2819b000a0fc201ac37b0371008e002816b0019008643e84bf03bd00761c8801d09be256a00ec021003a02340454021812e14d404c801d0c8608640c8818b004202942bc81a700de11e416c4021812e007410c86430162022c1c88099048214d401a84df010e15045e185790186008c234875b0b1a113c03881d503a200842ad8227083608dc5774021809a14ac01c8bc105f618242ff805f0826067200ec0971786022c04c83910a6a00d426f80870a8202a40ba8473032e00742ad82750a9a01ec219875b01be0afa00ec39109be007401a852b0abe01943dc80d1111204e401081d10eb501962a0839109be01944b540a98432025a04cc007012d017e376805f10d5025e1c8803509be025c2588710812f0e4401a827f08fe0e4401a83f908b200d41c883f90132137c01a839109621c2404b8720814310b42b9409d8f2a02cc36640998552150403240978ea608f4295832a812b103c398406b8a5601aa046c4d5077213f2034c0690ed20aec3e54069858a0ae43be403589be022c1c8803500d1022e1c8808a80d701ac27f850106be0692045c4a909be25b2043c39109be01a2040c567179501ee002851a80cb07341cf80648047156401181cc80f30054274407780ee0a1408340778f9e0a243de407583020184587406f800a06b2033c3cd0639018e03181e480cb13340e74063800a14d40f440318d820af438e40058a6a00c4031855b048600142a081a90986190c10c80a1031206ec097853d044e019a031c031000e001412081a905b20c6a01cc0390dd20af4430405f91ca23a404e88ec80832a9c1728a96806300141c880310081011e29581ca80730b0c15b86e08063137c002401d82be1e2c0af805e802f2eb4006c2db008d001600685ad001a0ab4002800d0876091c05e8153022a04b2002c00d0b5a003405c80050062018c00b84c90a4e00e200bc00d000a019401880630016007417f8017008301a44ad401d803a07dc003800b05ae0204032843112b601041bf806989362592020c41308562d940208b5a80c71334236806300f613240c9830703d9010618c804080c700741b58068800b003400280650811010647f83b510d50016018800507d2002c5d9837c802f07b41564005802e001417f800d0102001c02082d700c60f7c4ac4063877a12a424d88d9099624f41d68b628083001c07a4017800a0c2c17f800d010201bc018800705ae0cc41de807500162ecc209842b086201045b64005801a018c00382d7002e001403b853500f101de00b800d00ee0ab203fc5170a2a0c4203cc1d70542031c2ae812680ef14941ed401780620c3c00b4063806211b4031807580f61344242807e80c700c42368017802e0a9418083bd000e0b5c07a815516c20d2c5b4401786020c340068081077a08d400b842b055a14640314031874e00c2037c307017101ae05a829d023e03fc1b24031800e0b5c1d18005001a00c422083d700d60e2c15680bd048e04c2035c00d00de0ab2018c3a3001a0ab42928523006202340354031801a0e8c03a82ad0a4603cc1228525017a01ac0eb803103ba13940d94075801a01d41de808d002d01d6003800d017a03cc15682d70746001429a806f03ae15a426c8075006300c425e407589ce0312037c5230a4a01ae18880b880d311b41ad406788d20262032c0bd0265018e07383a10815017e16186cc803f0b34470401b8b02241200bc56103422dd419f8b72801b003400382490036090c06c400d802e132428c804f002e0034264851f0872005c26485190a3e14940c6853500ce08a40ef400d802e132400f800d048a063426b81f90425003600b818d03e6007c264851f0702135c13785230a4a003405d83e900be0e2410b405f86222e140ed401f802e063422b855d000e0b5c0f9801f001601bc21882a1077a0c845b18041119a03ac08b8b42803f005c0c684d10905005e00b82b3003e005c00382d703e614d402f846104de0d9c002405f80be001c031806512b5018e003801704160a8402f81f300ea0b5c07a84ad0936066458c88db0f5a018437c405f800e005c1058273003e039403182a100bd018e005843100d1017e003800b086207cc00b820b05ae0664137801d03ee2d64005835c803f005c00f82b30811007e00b8063000e017c035800b002e082c139843100d2082c139848f075e0bec0a5800b0862007c0ba896b029a12a4481401f84e62eac11c83bf0ad605cc00f406b83e60034233806b0312047202fc0170566017a031c4290055017e02f8007012a256a02fc05f0a9e102400b805f05ea00ac150806302ea) (ReplayFast.packedGroup 6 0x15c17b864101d201644f240118012158c00584f90a6214d45588ab7151200442778bd10051002e1cc800f081a00b428485310a66143c005802700ae111417b400b805a002428685090a62158c0058237091a13dc204400b801e00f40058343151500f6007834314a5009e0078343155d0046007802d0a6214cc29a8059010e0d844ee400b803a003c004802d0a6214cc2b18535006e0a84192829107d2085c05d8bd1017e002c05c80aa801f00242b184f7001e00b40738009005a143428485310a6a2b5c54a840909da122c24680af046e2acc52e847100e1003e0078009098a158c27b808c801f0e94004856309ee003c284850d0a6210241cc848a801f002401685310ac614d427c8011001e0fac07780ed05ee009c04c8028802300242b184f90a1215942878ad7152a101422d8ad5159a13bc17e400f805a159429885330ade10aa004c00917a2029c004800f02a615941d4839d08bd003e00485310a6a14cc5e8846f005a09fc02985090a1e003c0e2801101de038c203807708222b0450383f307522b52008c5330a6a14c40048bd1003a004418280410a6214d426040118a6600b429a853100122f4413f8053001e0c9417c806d0196071400e846f0466015c22889d713a2277c04982ed0096207c3ec86e9047600f4206842101ce04ec03b89cb030605e4067813701a6004201ec34313d1003e00485310a6a14cc5e8846f005a015c2b28a89001e28d4176830513ba03b41d4845c801f00b407780e9015900262988009005a14d407782f700f9002601685090a6214cc29a850f0012104c04382f70752003a004c5310a6a0024256804904650026004803d009300b41ce82f7075203a40718ad513d2281c1d3802707e62b0201ec5310a6614d402b8233156612a415080a90051002654a802d00b6014c28685090a6214cc2b18535138602240048217046e29bc024821b007a015c1198ab3093607142488964807b07ec54a802d00e60b7c17b82310752038c01e85cc80132a5400e802d0a6214d40048a5d04061da4055825505ee03a44f440098a6614d4004832515660d2c1ce8acc80b701cc01685310a66158c29a805b094e082410b83d500c902be0168533093102a61c3824c805b02a4016856307c902b655989dd082207aa054c24d00590166298853303d60fac209403d940e2b540a180a8805b02b401681d90a6600f4057899700b2267c12d82ff067e2662057c059015e00f602c8355007a02dc558403d80b20d5401e8533005a02b417f825b03b102b629883f8805b14c401684a3015a077a05cc0b9045a00a205cc5310a6a02e445740ad803a058c01683e2807712b4085402d80b200b44c88355152100b602c803b005a13b42788ad1090e00f61a38abc805b00ec02c81d30a6602dc1a38355157a2ac40e28487054200f40218ad106de26fc0168a5880770164299899f09e200ec0da80b7067e265c4cc82a1007a0714243836f12f6010c4d28989005b087c016403b80b2267c27885650ac614d43ac81c91312058c14f803b032a010c1ca897b042a265c0b5837309be02b202cc0590a62077c1fc40bb8a660c9c1ac40b983021f62046c5310811016605c8535032a14342848531003a01cc1048631073a1d1c02c848d011902e61ce801d03ba058c0d983990989015e29885330a6a015a05bc351015f0d2c4cf406580ca2972056c531095502ae29885350221021612781ee80c714cc0b380630a960212000c001037d0116000804480230004008409f8002027a054c00117bd0296039875a813b18c40b64073814a01cc145809d015202ac05740a9815a02a2057c2d1011502b6052809d1766001c25284b71005029605280ab800e02a60398287096222c2052c073013a0a2c0528bb3101d02960da801d036206d422c8195038502861558bc6813b0a0c039c01d0962213202ec0730e7a007441c805d05061fc202ec0730e7a001c02e407380e624dc493849b015901ce00287f1003a160a02ec287114501660ee82bf08b2127c3ac4039841e00e202bc233063211ba000c01d00b2015c000828f052619bc002865280b30004144805780ae001c00e8001095a19fc142867680af000400e80570cfa19c414580050ca9015e000801d050a19f2000c05700b219ec002865900020a1c348405980ae0004140869080af0074340400180020acc35d40018d5a1aec00386a70a9e109c0008bb7081a14c402c805d00ae02843078135027a02a403980a501561a6c12e8123013a13cc32740ab8a9e109c34f83c9176e153c21380a10c1e04f403980a5026a182c2ff805900ae048c29884f50b46194420b86948153028430585ff0cea19cc1e484f50ced0296050860b0bfe1a141e184f50d15028602c805d045e2dfc34d409d976e0c5434940238486008a04cc9e513ae13bc4f6403b82c600ea04bc84f05061d3a047c49b1099018e02180628027036c00c801305a50236256896480fb007403e408b896a202a043c01d060501ee2328046808301ec3e1402b8ab609c2014c01d0205000e16d802900820e3c001808715ed000e16d802b005201041c78b5316be000c16a87288007023c10d80dd021a2cc40018b3a810f0b6c01580e901be0b541588716808300ac0e0804105b600ac06f82b11041010616d802b038203a416a402985b600ac0148b5f169e)) (q (ReplayFast.packedGroup 5 0x4600a8bb7002a090c5d58275007e001c00e8023000a004429c83a707322e8415f84fb091202aa008c55b00220e9c0518278803709d406f80dd01f10066039801d000a1c6a00ac07d014a00dc1658099024a005422c8069014a006400f831700a2008200cc4590051005616380a50952006c00a80530032116403480a5038e0c640138413005e0e4c08480cd0086023200ac07d002a00f45e882e6802b014c03e845907d600ec00a83ff003201a405281c700ca016401a804105f603442e98139027a05840168043824a026201ec3eb005f014c03e80a50632116401d83ff003201a416f829d00de01ac08f802f030205dc1e283c70112027c2ec80868077024c00a804a804f2f4403e401580ee0074014803d002a00ec013403d8aaa017200ac027002a094c01e801a807700ec013852f04a6017c04282fa807708ec02440278032136a00ac41f00290086016808d00f5005604d80a509520f2c00a8313062e14dc041808100e10056053809b0132029425483cb004e00b40908015087a019c23b825101ca014a00ac05b000a0f2c053809b013214fc2ac8063014a12a45dd80210086022c038803b00ae01b403a8061002a2c4c1a98b148087026c04c846708f5009e053809b014a12a40238057004e026c05380a50952015c1e58537002a14ea013c0810136026402180ad00b60014053802704f601e406f81de808f026c05284650aa6029c02d800500d20144023405b8136016a053c09b014a12a422c805280d301a402f807787fe02a2028c18109b5010e1e5847700a100f626d80b30079005600a80a5006f12a4029401580b6005401b804303bd00561db80b700b6029c1d580a5000a0c4c19180150896073402e802d0a56116403b40a780b60014053407788ca155402f8047016a01dc0808374816f161c04c40af85022012001c005000502b629f83d0810f01cc04340ab800a1d62042c5d303460604052407780ee0604042407d803201f202dc07300b502a62d6807c8133026424d80a4814f0ffc03e40a58256256a00cc12b003101be095806e813304ac4b24069825601a202fc12b00bd024e095855e811b04ac2c64089825619e2043c12b05310216095878e80ef04ac3ee40718256237a036c12b0dfd019609587e480b704ac3ad405982561e5202bc12b0f69014e095896c809704ac48e40498256215a020c12b10d500f60958702806b04ac376402d825625aa014c12b0f71009e20f8222803300140524009801200d2008c0090669003e039838e8017006408780848013002401685310a66158c00584f9001e004401b81c5098a1022007c00b001e103401685650692) (q (ReplayFast.packedGroup 4 0x126c3a4400780e6007438d4005802a00141c8804c800b000403987128003007400a8bb700220002001cbb30029000600980190016003c4fe8001001200040a3800c8003005400b80050016001c050800f1656000c13a8b1d164e01cc394871b0e461cdc398826b081e0f0459880ef15ba0094000838d07e9000615b844900020bbc0fe85e9044204a404880448007005400b800f00162c9c00280730142001c0758003012a1cda00bc073000a005c3a0400d881a003407b4009802a051c00b800500e602840038009001a03c405880bd00361ccc47780310569006e002872902921b0a007c00500e61c6c00b800b00e609a402e844f001e2d5200cc005013900460038010802f0acc00a401180120b5a007c0050e6e00142238740801b00145d0803300a9002e0048007003a00140074009800a090c5d58ba10012005413a854f01c20062004c015001a00442ad801b009e002403f8243175609d401f85ad000e007410281b70016005a00dc00d070a0e0c015400d802a2edc00a800d003a09d400d801901da153a00dc27501c2006a00cc007003a008c00f8021067e2b9c00c8ae080430044003801d00462b9400c8ade803f0044003801d00460d1c1aa8b57166600661348018801b00541598243175609d401f8007003a0ef400680391795) (ReplayFast.packedGroup 1 0x74001808f000a0a04001800109362002001c00500060004057884e800b00545d980051162126c45a8005802a0074026800704c601cc0018005012e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19307 : (runProg 6 (evenMask 217) (s19307,get4 s19307 0) p19307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h88 h94 h100 h103 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s19307 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,Z6208,Z1082,Z1082⟩,Z2236,Z3712⟩,⟨⟨(R u7 Z314 7),Z5581,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1395 28),Z6480,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2631,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z620,Z5786,Z620,Z620⟩,⟨(R u65 Z1692 65),Z6865,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2943 57),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z882,Z5964,Z882,Z882⟩,Z1957,Z3351,Z5236⟩⟩,⟨⟨⟨Z35,(R (R Z5442 u63 63) u127 127),Z35,Z35⟩,⟨(R u7 Z1141 7),Z6276,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u76 Z2275 76),Z3782⟩,⟨⟨(R u65 Z415 65),(R Z5628 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1459,Z6580,Z1459,Z1459⟩,(R u52 (R u36 Z2674 36) 52),Z4595⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1760 u100 100),Z7073,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2961 121),Z5113⟩,⟨⟨Z938,Z6012,Z938,Z938⟩,(R u103 (R u71 Z2018 71) 103),Z3424,(R (R (R Z5291 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5492,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1265 121),Z6334,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2394 126),Z3873⟩,⟨⟨(R u76 Z480 76),Z5714,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u62 Z1515 62),Z6638,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2744 u54 54),Z4914⟩,⟨⟨(R u7 Z722 7),Z5848,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1825 36),(R Z7440 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z3059 121),(R (R Z5177 u63 63) u127 127)⟩,⟨⟨(R u28 Z978 28),Z6084,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u57 Z2086 57),Z3517,Z5324⟩⟩,⟨⟨⟨Z267,Z5519,Z267,Z267⟩,⟨(R (R Z1340 u92 92) u94 94),Z6400,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2506 u128 128),(R Z4223 u109 109)⟩,⟨⟨(R u76 Z576 76),(R (R Z5752 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1607 28),Z6759,(R u28 Z1607 28),(R u28 Z1607 28)⟩,Z2852,Z4977⟩,⟨⟨(R u1 Z827 1),Z5866,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1894 u39 39),Z7769,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u126 Z3198 126),(R Z5200 u109 109)⟩,⟨⟨Z1023,Z6144,Z1023,Z1023⟩,Z2183,Z3609,Z5373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5414 u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1101 u54 54),Z6220,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2240,Z3733⟩,⟨⟨(R u7 Z337 7),(R (R Z5586 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1401 28),(R Z6502 u88 88),(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2659,Z4393⟩,⟨⟨Z625,(R Z5794 u109 109),Z625,Z625⟩,⟨(R u65 Z1700 65),Z6923,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2949 121),Z5071⟩,⟨⟨Z892,Z5974,Z892,Z892⟩,Z1968,Z3372,Z5243⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5467 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z6294,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u76 Z2287 76),Z3809⟩,⟨⟨(R u65 Z427 65),(R Z5638 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1470,Z6588,Z1470,Z1470⟩,(R u52 (R u36 Z2678 36) 52),(R Z4651 u114 114)⟩,⟨⟨Z683,(R Z5828 u109 109),Z683,Z683⟩,⟨Z1765,Z7212,Z1765,Z1765⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5126 u63 63) u127 127)⟩,⟨⟨Z952,Z6032,Z952,Z952⟩,(R u103 (R u71 Z2023 71) 103),Z3443,(R Z5301 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5496 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1274 121),Z6356,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2408,Z3878⟩,⟨⟨Z486,(R (R (R Z5731 u63 63) u109 109) u127 127),Z486,Z486⟩,⟨(R u62 Z1520 62),Z6664,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2770,(R Z4931 u114 114)⟩,⟨⟨Z774,(R (R Z5852 u63 63) u127 127),Z774,Z774⟩,⟨(R u36 Z1829 36),Z7498,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u52 (R u28 Z3091 28) 52),(R (R (R Z5182 u63 63) u114 114) u127 127)⟩,⟨⟨(R u52 Z983 52),Z6100,(R u52 Z983 52),(R u52 Z983 52)⟩,(R u57 Z2095 57),Z3533,(R Z5334 u114 114)⟩⟩,⟨⟨⟨Z271,(R Z5545 u114 114),Z271,Z271⟩,⟨(R u28 Z1349 28),Z6424,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u121 Z2547 121),Z4243⟩,⟨⟨(R u76 Z583 76),(R Z5766 u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1614,Z6814,Z1614,Z1614⟩,(R (R Z2873 u87 87) u127 127),Z4989⟩,⟨⟨(R u65 Z847 65),(R (R Z5870 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,Z7777,Z1903,Z1903⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z5206⟩,⟨⟨Z1046,Z6154,Z1046,Z1046⟩,Z2188,Z3618,Z5388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5418,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6240,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R u36 Z2244 36),Z3754⟩,⟨⟨(R u7 Z341 7),Z5610,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1409 28),(R Z6514 u88 88),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2663 u116 116),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z5806 u63 63) u114 114) u127 127),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1706,Z6953,Z1706,Z1706⟩,(R u121 Z2953 121),Z5086⟩,⟨⟨Z907,(R Z5986 u88 88),Z907,Z907⟩,Z1974,Z3382,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5479,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1203,(R Z6308 u88 88),Z1203,Z1203⟩,(R Z2316 u46 46),Z3829⟩,⟨⟨Z440,(R (R (R Z5642 u63 63) u114 114) u127 127),Z440,Z440⟩,⟨(R Z1496 u94 94),Z6610,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u52 (R u36 Z2682 36) 52),(R Z4683 u114 114)⟩,⟨⟨(R Z703 u94 94),(R Z5833 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1805,Z7261,Z1805,Z1805⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5156 u63 63) u127 127)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z6048,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,Z2044,Z3469,Z5308⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5505 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1280 121),Z6370,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2454,(R Z4099 u114 114)⟩,⟨⟨(R Z514 u12 12),(R Z5738 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1577 u63 63),Z6686,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u126 Z2807 126),Z4950⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z7598,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,Z3124,Z5187⟩,⟨⟨(R u52 (R u28 Z988 28) 52),Z6110,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,(R u121 Z2123 121),Z3550,Z5345⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5564 u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1359,Z6440,Z1359,Z1359⟩,(R u52 Z2576 52),Z4263⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5774 u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z6848,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,(R u52 Z2897 52),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),Z5902,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z7798,Z1928,Z1928⟩,Z3322,Z5218⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6172,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2206,Z3663,(R (R (R Z5396 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),Z6260,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u36 Z2256 36),Z3762⟩,⟨⟨Z387,(R Z5619 u114 114),Z387,Z387⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z6520 u88 88),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,(R u52 Z2668 52),Z4543⟩,⟨⟨Z653,Z5814,Z653,Z653⟩,⟨(R u36 Z1726 36),Z7001,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u121 Z2957 121),Z5100⟩,⟨⟨(R Z914 u114 114),Z6002,(R Z914 u114 114),(R Z914 u114 114)⟩,(R u103 (R u71 Z2010 71) 103),Z3388,Z5281⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,Z6324,Z1235,Z1235⟩,(R u126 Z2388 126),Z3854⟩,⟨⟨Z472,(R (R Z5649 u63 63) u127 127),Z472,Z472⟩,⟨(R u62 Z1507 62),Z6628,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u52 (R u36 Z2686 36) 52),(R (R Z4719 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z5841 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z7362,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u121 Z3046 121),(R Z5167 u109 109)⟩,⟨⟨(R u28 Z972 28),Z6068,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u103 Z2064 103),Z3500,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5513 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1322,Z6382,Z1322,Z1322⟩,Z2489,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u76 Z529 76),Z5744,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6700,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,(R Z2821 u114 114),Z4966⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R (R Z5861 u63 63) u114 114) u127 127),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1871,Z7652,Z1871,Z1871⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z5191 u63 63) u127 127)⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z6128 u88 88),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,(R Z2157 u46 46),Z3582,Z5350⟩⟩,⟨⟨⟨(R u7 Z303 7),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1389 u92 92),Z6460,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u52 Z2620 52),Z4305⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R (R Z5778 u63 63) u114 114) u127 127),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1659,Z6856,Z1659,Z1659⟩,(R (R Z2928 u88 88) u128 128),Z5049⟩,⟨⟨Z873,Z5942,Z873,Z873⟩,(R (R Z1949 u46 46) u54 54),Z3326,Z5224⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6188,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2222,Z3679,(R (R Z5402 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5409,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z6212,Z1088,Z1088⟩,Z2237,Z3713⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z5583 u63 63) u127 127),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u28 Z1396 28),Z6484,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2632,Z4377⟩,⟨⟨Z621,(R (R Z5787 u63 63) u127 127),Z621,Z621⟩,⟨(R u65 Z1694 65),Z6874,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2945 57),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z884,Z5968,Z884,Z884⟩,Z1961,Z3352,(R Z5239 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5457,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),Z6280,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u76 Z2278 76),Z3801⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z6584,Z1461,Z1461⟩,(R u52 Z2675 52),(R (R Z4627 u109 109) u114 114)⟩,⟨⟨(R Z677 u46 46),(R (R Z5823 u109 109) u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7137,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u121 Z2962 121),(R (R Z5114 u63 63) u127 127)⟩,⟨⟨Z940,Z6020,Z940,Z940⟩,(R u103 (R u71 Z2019 71) 103),Z3425,Z5296⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5493 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1268 121),Z6340,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2396 u109 109),Z3874⟩,⟨⟨(R u76 Z482 76),Z5715,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u62 Z1516 62),Z6644,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2755,(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z5849 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z7453,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u121 Z3060 121),(R Z5178 u114 114)⟩,⟨⟨(R u52 (R u28 Z979 28) 52),Z6086,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,(R u57 Z2089 57),Z3519,Z5325⟩⟩,⟨⟨⟨Z268,(R (R Z5520 u63 63) u127 127),Z268,Z268⟩,⟨Z1341,Z6404,Z1341,Z1341⟩,(R u57 Z2509 57),Z4227⟩,⟨⟨(R u76 Z577 76),Z5754,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1608,(R Z6807 u88 88),Z1608,Z1608⟩,(R u103 Z2854 103),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5867 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1895 u39 39),Z7771,(R Z1895 u39 39),(R Z1895 u39 39)⟩,(R u126 Z3204 126),Z5201⟩,⟨⟨Z1032,Z6148,Z1032,Z1032⟩,Z2185,Z3610,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1102 u54 54),Z6224,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2241,Z3737⟩,⟨⟨(R u7 Z338 7),Z5601,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1403 28),(R Z6506 u88 88),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2660 u116 116),(R Z4399 u114 114)⟩,⟨⟨Z631,Z5800,Z631,Z631⟩,⟨(R u65 Z1701 65),Z6926,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2950 121),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨Z895,Z5976,Z895,Z895⟩,Z1969,Z3373,Z5245⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5471,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),Z6296,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2289 u100 100),Z3818⟩,⟨⟨(R u65 Z430 65),(R Z5639 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1471,Z6592,Z1471,Z1471⟩,(R u52 Z2679 52),Z4659⟩,⟨⟨Z689,(R Z5829 u109 109),Z689,Z689⟩,⟨(R Z1791 u39 39),Z7218,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u62 (R u57 Z2970 57) 62),Z5146⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z6036,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,Z2030,Z3446,(R (R (R Z5302 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5497 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1276 121),(R Z6358 u88 88),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2423 u39 39),Z3879⟩,⟨⟨Z491,(R Z5732 u114 114),Z491,Z491⟩,⟨Z1553,Z6672,Z1553,Z1553⟩,Z2771,Z4933⟩,⟨⟨(R Z779 u12 12),(R Z5853 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z7506,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),Z5184⟩,⟨⟨(R u28 Z984 28),Z6102,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u121 Z2112 121),Z3534,Z5338⟩⟩,⟨⟨⟨Z293,Z5549,Z293,Z293⟩,⟨(R u28 Z1350 28),Z6428,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u121 Z2548 121),(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R u76 Z585 76),(R Z5768 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1617 28),Z6823,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u52 Z2884 52),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5871 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1909 103),Z7778,(R u103 Z1909 103),(R u103 Z1909 103)⟩,Z3318,(R (R Z5207 u63 63) u127 127)⟩,⟨⟨Z1049,Z6160,Z1049,Z1049⟩,Z2189,Z3619,(R (R Z5389 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5425 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6244,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R u36 Z2247 36),Z3756⟩,⟨⟨(R u7 Z342 7),(R Z5611 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1412 28),(R Z6516 u88 88),(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R Z2664 u116 116),Z4519⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5809,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1712,Z6954,Z1712,Z1712⟩,(R u121 Z2954 121),(R (R Z5087 u63 63) u127 127)⟩,⟨⟨Z911,(R Z5988 u88 88),Z911,Z911⟩,Z1975,Z3384,(R Z5271 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5480 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1205,Z6316,Z1205,Z1205⟩,(R Z2318 u46 46),Z3830⟩,⟨⟨Z459,Z5643,Z459,Z459⟩,⟨(R Z1497 u94 94),Z6614,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u52 (R u36 Z2683 36) 52),(R (R (R Z4691 u63 63) u114 114) u127 127)⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5834 u63 63) u109 109) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u103 Z1808 103),Z7273,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u126 (R u121 Z2997 121) 126),Z5158⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6056,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u36 Z2047 36),Z3472,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5506,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1288,Z6374,Z1288,Z1288⟩,Z2463,Z4131⟩,⟨⟨(R Z515 u12 12),(R Z5740 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1579 u63 63),Z6688,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 Z2812 126),(R Z4960 u114 114)⟩,⟨⟨(R u76 Z797 76),(R Z5858 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z7601,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R u62 (R u57 Z3129 57) 62),Z5188⟩,⟨⟨(R u52 Z989 52),Z6112,(R u52 Z989 52),(R u52 Z989 52)⟩,(R u121 Z2125 121),Z3566,(R Z5346 u114 114)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z5565 u63 63) u109 109) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1379,Z6448,Z1379,Z1379⟩,(R Z2585 u54 54),Z4275⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5775 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6849,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R Z2902 u54 54) u64 64),(R Z5042 u114 114)⟩,⟨⟨(R u65 Z856 65),(R Z5910 u88 88),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z7799,Z1937,Z1937⟩,Z3323,Z5220⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6176,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2207,Z3666,(R Z5397 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5437 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),Z6264,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u36 Z2259 36),Z3763⟩,⟨⟨(R u1 Z389 1),Z5623,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z6524 u88 88),Z1447,Z1447⟩,(R u52 (R u36 Z2669 36) 52),Z4555⟩,⟨⟨Z654,(R (R Z5815 u63 63) u127 127),Z654,Z654⟩,⟨Z1729,Z7006,Z1729,Z1729⟩,(R u121 Z2958 121),(R (R Z5101 u63 63) u127 127)⟩,⟨⟨(R Z915 u114 114),Z6004,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u103 (R u71 Z2012 71) 103),Z3413,Z5283⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5488 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),Z6328,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2390 126),Z3861⟩,⟨⟨Z476,Z5650,Z476,Z476⟩,⟨(R u62 Z1509 62),Z6632,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2731,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1822 36),Z7366,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z3047 121),(R Z5168 u109 109)⟩,⟨⟨Z973,Z6076,Z973,Z973⟩,Z2070,Z3501,Z5314⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5515 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6384,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2501 u128 128),Z4201⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5745,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z6708,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,Z2826,Z4968⟩,⟨⟨Z811,(R (R (R Z5862 u63 63) u114 114) u127 127),Z811,Z811⟩,⟨Z1879,Z7656,Z1879,Z1879⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5192 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z6136,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,(R Z2159 u46 46),Z3583,(R (R Z5351 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5577,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1390 u92 92),Z6468,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2625,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z599,Z5780,Z599,Z599⟩,⟨(R u1 Z1666 1),Z6858,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2929 u88 88) u116 116) u128 128),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z875,Z5954,Z875,Z875⟩,Z1952,Z3331,(R Z5227 u109 109)⟩,⟨⟨Z1076,(R Z6192 u88 88),Z1076,Z1076⟩,Z2223,Z3689,(R Z5403 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5411 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1098 u54 54),Z6216,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2238,Z3715⟩,⟨⟨(R u7 Z335 7),Z5584,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1398 28),Z6492,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2655,Z4383⟩,⟨⟨Z623,(R (R Z5788 u63 63) u127 127),Z623,Z623⟩,⟨(R u65 Z1695 65),Z6892,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2947 57),Z5060⟩,⟨⟨Z885,Z5970,Z885,Z885⟩,Z1962,Z3355,Z5240⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5463 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),Z6284,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u76 Z2281 76),Z3806⟩,⟨⟨(R u65 Z422 65),Z5636,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,Z6585,Z1464,Z1464⟩,(R u52 (R u36 Z2676 36) 52),(R Z4633 u109 109)⟩,⟨⟨Z679,(R (R Z5825 u109 109) u114 114),Z679,Z679⟩,⟨(R (R Z1762 u100 100) u114 114),Z7142,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u121 Z2963 121),Z5118⟩,⟨⟨Z942,Z6026,Z942,Z942⟩,(R u103 (R u71 Z2021 71) 103),Z3427,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5494 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1270 121),Z6348,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2401,Z3876⟩,⟨⟨Z483,(R (R Z5716 u63 63) u127 127),Z483,Z483⟩,⟨(R u62 Z1518 62),Z6652,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2766,Z4923⟩,⟨⟨(R u7 Z725 7),Z5850,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1827 36),Z7457,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z3071,(R Z5180 u114 114)⟩,⟨⟨(R u28 Z981 28),Z6088,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u57 Z2091 57),Z3527,(R (R Z5326 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5534 u109 109),Z269,Z269⟩,⟨(R u28 Z1346 28),(R Z6408 u88 88),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u57 Z2512 57),(R Z4231 u114 114)⟩,⟨⟨(R u76 Z579 76),Z5759,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1611 28),Z6811,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u103 Z2857 103),(R Z4983 u109 109)⟩,⟨⟨(R u65 Z843 65),(R (R Z5868 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1897 u39 39),Z7772,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u126 Z3205 126),(R Z5202 u114 114)⟩,⟨⟨Z1038,Z6150,Z1038,Z1038⟩,Z2186,Z3614,Z5380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5416 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z6232,Z1108,Z1108⟩,Z2242,Z3739⟩,⟨⟨(R u7 Z339 7),(R Z5602 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1405 28),(R Z6508 u88 88),(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R Z2661 u116 116),Z4405⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5801 u63 63) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),Z6937,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2951 121),Z5073⟩,⟨⟨Z901,Z5980,Z901,Z901⟩,Z1971,Z3375,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5472 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1197,Z6300,Z1197,Z1197⟩,Z2310,Z3821⟩,⟨⟨(R u65 Z431 65),(R Z5640 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1472,Z6600,Z1472,Z1472⟩,(R u52 (R u36 Z2680 36) 52),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u103 Z1802 103),Z7223,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u62 (R u57 Z2971 57) 62),Z5148⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6040,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,(R u36 Z2041 36),Z3456,Z5305⟩⟩,⟨⟨⟨Z141,(R (R (R Z5498 u63 63) u114 114) u127 127),Z141,Z141⟩,⟨(R u121 Z1277 121),(R Z6360 u88 88),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u103 Z2432 103),Z3881⟩,⟨⟨Z493,Z5736,Z493,Z493⟩,⟨Z1554,Z6674,Z1554,Z1554⟩,(R u126 Z2800 126),Z4935⟩,⟨⟨(R Z780 u12 12),(R Z5854 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1831 36),Z7536,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z3120 u92 92) u128 128),Z5185⟩,⟨⟨(R u52 (R u28 Z985 28) 52),Z6104,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,(R u121 Z2117 121),Z3545,Z5341⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5550 u63 63) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1352,Z6432,Z1352,Z1352⟩,(R u121 Z2550 121),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u76 Z587 76),Z5772,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1623 28),(R Z6835 u88 88),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u52 Z2885 52),Z5019⟩,⟨⟨(R u65 Z851 65),(R (R Z5872 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1922 u69 69) u109 109),Z7787,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,Z3319,Z5215⟩,⟨⟨Z1058,Z6166,Z1058,Z1058⟩,Z2196,Z3620,(R Z5390 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5430 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6248,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u36 Z2250 36),Z3758⟩,⟨⟨(R u7 Z343 7),Z5615,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z6518 u88 88),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,Z2665,(R Z4531 u114 114)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5810 u63 63) u127 127),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u36 Z1723 36),Z6955,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z2955 121),Z5088⟩,⟨⟨(R Z912 u114 114),Z5996,(R Z912 u114 114),(R Z912 u114 114)⟩,Z1976,Z3385,Z5275⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5481 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1206,Z6318,Z1206,Z1206⟩,(R Z2320 u46 46),Z3833⟩,⟨⟨(R Z461 u12 12),(R (R Z5646 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1498 u94 94),Z6620,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u52 Z2684 52),Z4709⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1815 u67 67) u100 100),Z7298,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u126 (R u121 Z2998 121) 126),Z5163⟩,⟨⟨Z970,(R Z6060 u88 88),Z970,Z970⟩,(R Z2054 u39 39),Z3488,Z5310⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z5507 u63 63) u127 127),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u28 Z1302 28),Z6376,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2477 u46 46) u64 64),Z4139⟩,⟨⟨Z519,(R Z5741 u114 114),Z519,Z519⟩,⟨Z1580,Z6690,Z1580,Z1580⟩,(R u126 Z2813 126),Z4964⟩,⟨⟨Z800,(R (R (R Z5859 u63 63) u114 114) u127 127),Z800,Z800⟩,⟨(R u52 (R u36 Z1837 36) 52),Z7602,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5189 u63 63) u127 127)⟩,⟨⟨(R u52 (R u28 Z990 28) 52),Z6124,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,(R Z2131 u109 109),Z3570,Z5348⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5572 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1384,(R Z6452 u88 88),Z1384,Z1384⟩,Z2613,Z4279⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5776 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z6851,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,(R (R Z2925 u116 116) u128 128),(R (R (R Z5046 u63 63) u114 114) u127 127)⟩,⟨⟨Z864,Z5918,Z864,Z864⟩,⟨(R (R Z1945 u46 46) u54 54),Z7808,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3324,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6180,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2212,Z3675,Z5399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5440,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),Z6268,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2271,Z3778⟩,⟨⟨(R u1 Z392 1),(R (R Z5624 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1450,(R Z6532 u88 88),Z1450,Z1450⟩,(R u52 Z2671 52),(R Z4559 u109 109)⟩,⟨⟨Z657,(R (R Z5816 u63 63) u127 127),Z657,Z657⟩,⟨Z1743,Z7044,Z1743,Z1743⟩,(R u121 Z2959 121),Z5108⟩,⟨⟨(R Z916 u114 114),Z6008,(R Z916 u114 114),(R Z916 u114 114)⟩,(R u103 (R u71 Z2013 71) 103),Z3415,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5490,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),Z6330,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2391 126),Z3866⟩,⟨⟨(R u76 Z478 76),(R (R Z5651 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u62 Z1510 62),Z6634,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2735,Z4906⟩,⟨⟨(R u7 Z719 7),Z5844,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1823 36),Z7367,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u121 Z3048 121),(R (R (R Z5171 u63 63) u109 109) u127 127)⟩,⟨⟨(R u28 Z975 28),Z6080,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z2082 u72 72) u100 100),Z3503,Z5318⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5517,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6386,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R Z2503 u128 128),Z4211⟩,⟨⟨(R u76 Z573 76),(R (R Z5749 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6755,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R Z2848 u39 39),(R Z4971 u109 109)⟩,⟨⟨(R u1 Z814 1),Z5863,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z7675,Z1888,Z1888⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z5194⟩,⟨⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z6138,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,(R Z2161 u46 46),Z3589,Z5371⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5578,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1391 u92 92),Z6472,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2626,Z4319⟩,⟨⟨Z609,(R (R Z5782 u63 63) u127 127),Z609,Z609⟩,⟨(R u1 Z1672 1),Z6859,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2930 u88 88) u116 116) u128 128),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z877,Z5956,Z877,Z877⟩,Z1953,Z3335,Z5233⟩,⟨⟨Z1077,Z6199,Z1077,Z1077⟩,Z2224,Z3707,(R Z5405 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5413,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1100 u54 54),Z6218,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2239,Z3716⟩,⟨⟨(R u7 Z336 7),(R (R Z5585 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1399 28),(R Z6500 u88 88),(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2658,(R Z4389 u109 109)⟩,⟨⟨Z624,(R (R Z5790 u109 109) u114 114),Z624,Z624⟩,⟨(R u65 Z1698 65),Z6920,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2948 57),Z5069⟩,⟨⟨Z891,Z5972,Z891,Z891⟩,Z1963,Z3357,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5466,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),Z6292,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u76 Z2284 76),Z3808⟩,⟨⟨(R u65 Z424 65),(R (R Z5637 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1469,Z6587,Z1469,Z1469⟩,(R u52 Z2677 52),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨Z680,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z680,Z680⟩,⟨(R (R Z1764 u100 100) u114 114),Z7193,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u121 Z2964 121),Z5125⟩,⟨⟨Z943,Z6028,Z943,Z943⟩,(R u103 (R u71 Z2022 71) 103),Z3428,(R Z5298 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5495 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1271 121),Z6352,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2402,Z3877⟩,⟨⟨Z485,(R (R Z5724 u63 63) u127 127),Z485,Z485⟩,⟨(R u62 Z1519 62),Z6656,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2767,Z4924⟩,⟨⟨Z758,(R (R Z5851 u63 63) u127 127),Z758,Z758⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z7490 u88 88),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u52 (R u28 Z3080 28) 52),(R Z5181 u114 114)⟩,⟨⟨Z982,Z6092,Z982,Z982⟩,(R u57 Z2093 57),Z3531,(R Z5332 u109 109)⟩⟩,⟨⟨⟨Z270,(R (R Z5541 u63 63) u127 127),Z270,Z270⟩,⟨(R u28 Z1347 28),Z6416,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u121 Z2544 121),Z4239⟩,⟨⟨(R u76 Z581 76),(R (R Z5760 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1612 28),Z6813,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u103 Z2863 103),(R Z4985 u114 114)⟩,⟨⟨(R u65 Z845 65),Z5869,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1898 103),Z7773,(R u103 Z1898 103),(R u103 Z1898 103)⟩,(R u126 Z3207 126),Z5204⟩,⟨⟨Z1044,Z6152,Z1044,Z1044⟩,Z2187,Z3615,(R (R Z5381 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5417 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,Z6236,Z1109,Z1109⟩,Z2243,Z3741⟩,⟨⟨(R u7 Z340 7),(R (R Z5607 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1407 28),(R Z6512 u88 88),(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R Z2662 u116 116),Z4453⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5805 u114 114),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1704 65),Z6951,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2952 121),Z5075⟩,⟨⟨Z904,Z5984,Z904,Z904⟩,Z1972,Z3378,Z5266⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5474,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1198,Z6304,Z1198,Z1198⟩,Z2313,Z3823⟩,⟨⟨Z436,(R Z5641 u114 114),Z436,Z436⟩,⟨(R Z1495 u94 94),Z6602,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u52 Z2681 52),(R Z4679 u114 114)⟩,⟨⟨(R Z702 u94 94),(R Z5832 u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u103 Z1803 103),Z7258,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u62 (R u57 Z2972 57) 62),Z5155⟩,⟨⟨(R Z967 u67 67),Z6044,(R Z967 u67 67),(R Z967 u67 67)⟩,(R u36 Z2042 36),Z3458,Z5307⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5502 u63 63) u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u121 Z1279 121),Z6368,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z4087⟩,⟨⟨Z509,(R (R Z5737 u63 63) u127 127),Z509,Z509⟩,⟨Z1574,Z6680,Z1574,Z1574⟩,(R u126 Z2806 126),(R Z4946 u114 114)⟩,⟨⟨(R Z783 u12 12),(R Z5855 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z7584 u88 88),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R Z5186 u63 63) u127 127)⟩,⟨⟨(R u28 Z987 28),Z6108,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u121 Z2119 121),Z3546,Z5343⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5559 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1358,Z6434,Z1358,Z1358⟩,(R u121 Z2551 121),Z4255⟩,⟨⟨(R u76 Z590 76),(R (R Z5773 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1630 u64 64),(R Z6836 u88 88),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2888,Z5027⟩,⟨⟨(R u65 Z853 65),Z5890,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,Z7788,Z1924,Z1924⟩,Z3320,(R Z5216 u114 114)⟩,⟨⟨Z1067,Z6168,Z1067,Z1067⟩,Z2200,Z3645,(R Z5395 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5432,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z6252 u88 88),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R u36 Z2253 36),Z3759⟩,⟨⟨(R u7 Z344 7),(R (R Z5616 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z6519 u88 88),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,(R u52 Z2667 52),Z4539⟩,⟨⟨Z652,(R (R Z5813 u63 63) u127 127),Z652,Z652⟩,⟨(R u36 Z1724 36),Z6976,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u121 Z2956 121),Z5089⟩,⟨⟨(R Z913 u114 114),Z5998,(R Z913 u114 114),(R Z913 u114 114)⟩,(R u103 (R u71 Z2007 71) 103),Z3386,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5486 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1207,Z6322,Z1207,Z1207⟩,(R u126 Z2386 126),Z3837⟩,⟨⟨(R u76 Z469 76),Z5648,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u62 Z1504 62),Z6626,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u52 (R u36 Z2685 36) 52),Z4711⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1819 36),Z7337,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z3034 57),(R (R Z5164 u63 63) u127 127)⟩,⟨⟨Z971,Z6067,Z971,Z971⟩,(R u103 Z2059 103),Z3498,(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5508 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1313,Z6380,Z1313,Z1313⟩,(R (R Z2480 u46 46) u64 64),Z4171⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6698,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u126 Z2818 126),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u76 Z803 76),(R Z5860 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z7613,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u62 (R u57 Z3131 57) 62),Z5190⟩,⟨⟨Z999,(R Z6126 u88 88),Z999,Z999⟩,Z2145,Z3581,Z5349⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5575 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1385,Z6457,Z1385,Z1385⟩,(R u52 Z2619 52),(R Z4291 u114 114)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5777 u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z6852,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,(R (R (R Z2926 u88 88) u116 116) u128 128),Z5048⟩,⟨⟨Z871,Z5926,Z871,Z871⟩,⟨(R (R Z1948 u46 46) u54 54),Z7823,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3325,Z5222⟩,⟨⟨(R Z1074 u69 69),Z6184,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2217,Z3677,Z5401⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5441,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1139 7),Z6272,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u76 Z2272 76),Z3780⟩,⟨⟨(R u1 Z398 1),(R Z5625 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1455,Z6576,Z1455,Z1455⟩,(R u52 (R u36 Z2672 36) 52),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z663,(R Z5819 u109 109),Z663,Z663⟩,⟨(R (R Z1759 u100 100) u114 114),Z7059,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u121 Z2960 121),Z5112⟩,⟨⟨Z917,Z6010,Z917,Z917⟩,(R u103 (R u71 Z2016 71) 103),Z3422,(R Z5290 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5491,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1248 57),Z6332,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2393 126),Z3868⟩,⟨⟨(R u76 Z479 76),(R (R Z5652 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1513 62),Z6636,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2738,Z4912⟩,⟨⟨(R u7 Z720 7),(R (R Z5846 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z7428,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u121 Z3058 121),Z5176⟩,⟨⟨Z976,Z6082,Z976,Z976⟩,Z2083,Z3505,(R Z5321 u114 114)⟩⟩,⟨⟨⟨Z247,Z5518,Z247,Z247⟩,⟨(R Z1339 u94 94),Z6392,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2504 u128 128),Z4215⟩,⟨⟨(R u76 Z574 76),Z5750,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1606,Z6757,Z1606,Z1606⟩,(R (R Z2851 u39 39) u63 63),Z4975⟩,⟨⟨(R u1 Z823 1),(R (R Z5865 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u39 39),(R Z7701 u88 88),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 Z3197 126),Z5197⟩,⟨⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z6142,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,(R Z2162 u46 46),Z3596,(R (R Z5372 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R (R Z5580 u63 63) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1393,Z6476,Z1393,Z1393⟩,Z2630,(R Z4347 u114 114)⟩,⟨⟨Z615,Z5784,Z615,Z615⟩,⟨(R u65 Z1689 65),Z6864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2942 57),Z5054⟩,⟨⟨Z879,Z5960,Z879,Z879⟩,Z1954,Z3341,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z1079,Z6200,Z1079,Z1079⟩,Z2233,Z3710,(R Z5406 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19307 ok19307)
