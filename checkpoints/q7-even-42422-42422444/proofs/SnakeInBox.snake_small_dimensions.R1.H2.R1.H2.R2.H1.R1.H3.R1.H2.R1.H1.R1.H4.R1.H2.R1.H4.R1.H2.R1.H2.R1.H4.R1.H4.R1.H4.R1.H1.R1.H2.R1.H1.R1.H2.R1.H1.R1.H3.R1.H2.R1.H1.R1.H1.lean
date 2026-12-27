import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s30056 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328858156) (lf 7969930279830390702118) (lf 90117)) (node (lf 11879653543) (lf 1116978477548650524) (lf 11879653543) (lf 11879653543)) (node (lf 131956429430988) (lf 9371900854828492554298) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023669) (lf 1130534359763107882) (lf 2023669) (lf 2023669))) (node (node (lf 221195) (lf 131952670539816) (lf 221195) (lf 221195)) (node (lf 97318390276241) (lf 8265096200508301541416) (lf 97318390276241) (lf 97318390276241)) (node (lf 136354006221012) (lf 139646433181768) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326211) (lf 882780298319003656) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (node (lf 17047224506) (lf 864790088797044788) (lf 17047224506) (lf 17047224506)) (node (lf 15772442787) (lf 9372026971011221946454) (lf 15772442787) (lf 15772442787)) (node (lf 3227961) (lf 6125012663782550487052) (lf 3227961) (lf 3227961))) (node (node (lf 6375612447) (lf 131957099724906) (lf 6375612447) (lf 6375612447)) (node (lf 44535120437257) (lf 963875879145439286) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224435015574619766954) (lf 137998104821772) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3408241) (lf 882787994900398102) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597573) (lf 128652189450312) (lf 8191291214212866113584) (lf 1597573)) (node (lf 8633913991695749628042) (lf 7527046293573482151976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973385299) (lf 918839883140268096) (lf 5973385299) (lf 5973385299)) (node (lf 2040053) (lf 1130522267282505802) (lf 2040053) (lf 2040053))) (node (node (lf 112711552835717) (lf 139649520484396) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 7822230229749414133804) (lf 3959857203) (lf 3959857203)) (node (lf 696397) (lf 8634085144969901506636) (lf 696397) (lf 696397)) (node (lf 3211535) (lf 6494019600652427411464) (lf 3211535) (lf 3211535))) (node (node (lf 117110136283283) (lf 16643981384) (lf 117110136283283) (lf 117110136283283)) (node (lf 15235326147) (lf 954862082686779444) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 1080992560946430042) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211591) (lf 7231889365801174908940) (lf 3211591) (lf 3211591))) (node (node (lf 123156108116112) (lf 9371720694350722990108) (lf 123156108116112) (lf 123156108116112)) (node (lf 128656552321162) (lf 1035940071326974006) (lf 128656552321162) (lf 128656552321162)) (node (lf 62129856929871) (lf 1130511268676403222) (lf 62129856929871) (lf 62129856929871)) (node (lf 3416479) (lf 7305631313796454940698) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 92369446043676) (lf 8781587038866296668234) (lf 1409392645)) (node (lf 1433647) (lf 9371756729744811786280) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 1035933474257322048) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 7305541231908302716936) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 12482723894) (lf 1187979) (lf 1187979)) (node (lf 16376045716) (lf 954857684640268332) (lf 16376045716) (lf 16376045716)) (node (lf 140202833862871) (lf 1053958868151517268) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277089) (lf 8781532959386884407304) (lf 3277089) (lf 3277089))) (node (node (lf 10134634630) (lf 131955623329876) (lf 10134634630) (lf 10134634630)) (node (lf 97926681115943859833552900) (lf 8634031088580233429044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805189808295) (lf 9372026976508780085344) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473749) (lf 6125012668180596998164) (lf 3473749) (lf 3473749))) (node (node (lf 55528894308389) (lf 837755298638151708) (lf 55528894308389) (lf 55528894308389)) (node (lf 130305886822541) (lf 1080981565829988406) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411994799) (lf 1130534358689366042) (lf 131407411994799) (lf 131407411994799)) (node (lf 1105974) (lf 7674737335355692335136) (lf 1105974) (lf 1105974)))) (node (node (node (lf 1630343) (lf 136349911810076) (lf 1630343) (lf 1630343)) (node (lf 1958063) (lf 864783493472190504) (lf 1958063) (lf 1958063)) (node (lf 1777753) (lf 963886874261880904) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640414) (lf 7231799291609604079624) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5436219409) (lf 112162668904506) (lf 5436219409) (lf 5436219409)) (node (lf 11511308769138041061416) (lf 1026915279752085548) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 123709958062288) (lf 9371999948313946046548) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391789) (lf 6272559594774731063308) (lf 3391789) (lf 3391789))) (node (node (lf 18143888236565) (lf 16643981402) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 1144013269855060020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355549839528) (lf 1130491476527284232) (lf 136355549839528) (lf 136355549839528)) (node (lf 3506533) (lf 7969876226739257507860) (lf 3506533) (lf 3506533))) (node (node (lf 8486285992611741450374) (lf 1035913683047874588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 1144039658134208566) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 1130496976098770982) (lf 132507192107217) (lf 132507192107217)) (node (lf 15301927012) (lf 999907975236206628) (lf 15301927012) (lf 15301927012))))) (node (node (node (node (lf 286727) (lf 954862086109429812) (lf 7674728333653995716650) (lf 286727)) (node (lf 1400875) (lf 9150593952646429409308) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1080966172667232314) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 1130517867491098672) (lf 2007219) (lf 2007219))) (node (node (lf 1269899) (lf 11543167020) (lf 1269899) (lf 1269899)) (node (lf 132503030833297) (lf 1053934678895706152) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087627) (lf 1080990361923141704) (lf 6376087627) (lf 6376087627)) (node (lf 3383707) (lf 972852292208590856) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 131954281152576) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 98962086740020) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 1080987063388209242) (lf 195719848542244) (lf 195719848542244)) (node (lf 3440955) (lf 7674539165976971395084) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 139654083887216) (lf 1318945) (lf 1318945)) (node (lf 12101424440460528091144) (lf 1116998268757737526) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726093) (lf 1130512367516958732) (lf 15906726093) (lf 15906726093)) (node (lf 3359091) (lf 7969759134248457289750) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 112159514902604) (lf 8191246189211708604484) (lf 1204363)) (node (lf 24741897609229) (lf 8264916056523206393896) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 954868680159297600) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1130534362313244752) (lf 2023543) (lf 2023543))) (node (node (lf 7527046280383705464964) (lf 12080185396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 954857684640120876) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 9150639015030982262860) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 8781415865796572561416) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283269) (lf 13690945612) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161633475) (lf 1026919677798449204) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 1144046255204073562) (lf 15504007367) (lf 15504007367)) (node (lf 3342663) (lf 7969786150348663422988) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 810733700873879580) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 116554273030198) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 1130525562327777302) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441023) (lf 7674593216869081333786) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000343173) (lf 102265050841116) (lf 8781650092559614853200) (lf 10000343173)) (node (lf 3154468903) (lf 92365016973352) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 1144019866924826688) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 5903624711100845686792) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433735) (lf 14227767350) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 9150503889449974857772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 139653010940118) (lf 8412724220483030745172) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326245) (lf 8781541966586139164680) (lf 3326245) (lf 3326245))) (node (node (lf 32437673631771) (lf 123159664394326) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377247941) (lf 963869282344288308) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023721) (lf 9150639029324633423974) (lf 15504023721) (lf 15504023721)) (node (lf 3490135) (lf 720657306655916052) (lf 3490135) (lf 3490135))) (node (node (lf 88255274414891845003001860) (lf 9371783744745506291740) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1062962225558880396) (lf 125351037190198) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9372026984762366017710) (lf 1130512368859136032) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 1105992) (lf 909818389160312868) (lf 1105992) (lf 1105992)))) (node (node (node (lf 9740205138888510980100) (lf 11274731560) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 963862685005971496) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348809) (lf 1035944469373550664) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310388959) (lf 5903651732698609958920) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14026940557) (lf 123157785346106) (lf 14026940557) (lf 14026940557)) (node (lf 172627285393450) (lf 1116987273641672748) (lf 172627285393450) (lf 172627285393450)) (node (lf 1859683) (lf 1008923970718351446) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 7453151215494289850380) (lf 3211569) (lf 3211569))) (node (node (lf 2214830093) (lf 128657893703776) (lf 2214830093) (lf 2214830093)) (node (lf 127008023044291) (lf 8855446060660679245876) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 1130500272620437512) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424615) (lf 7674755343157132083220) (lf 3424615) (lf 3424615))) (node (node (lf 1384489) (lf 8633995046589074866204) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 1144042956669141046) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 1130514568285077542) (lf 132507191877809) (lf 132507191877809)) (node (lf 17046757502) (lf 7231889380094826070054) (lf 17046757502) (lf 17046757502))))) (node (node (node (node (lf 286739) (lf 136348502523958) (lf 7969930282029413957674) (lf 286739)) (node (lf 90068884478223274941366282) (lf 9371981903129110954012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151123) (lf 8855473085556978401338) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 1130512371275055172) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 117659287601196) (lf 42334217805837) (lf 42334217805837)) (node (lf 7084346957107568115856) (lf 8486529186987256873000) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 52232909840411) (lf 8634031101774372962380) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 6494001586253917896712) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 14227767368) (lf 14161240211) (lf 14161240211)) (node (lf 12953452704) (lf 1144013269854765108) (lf 12953452704) (lf 12953452704)) (node (lf 15906676963) (lf 1053967664244621402) (lf 15906676963) (lf 15906676963)) (node (lf 3440961) (lf 7305631306099873546252) (lf 3440961) (lf 3440961))) (node (node (lf 87046201075363972919820304) (lf 7527028272577902870556) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979623499) (lf 6040387638) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 1130534357749841932) (lf 16175177901) (lf 16175177901)) (node (lf 3252619) (lf 7969876227838769135638) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 123154631229530) (lf 8191327254005001420868) (lf 1597587)) (node (lf 97318390292621) (lf 9150359772062875484200) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098997070630109380) (lf 8634031095177303195712) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147447) (lf 5534653800828964536328) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 12080332852) (lf 385041) (lf 385041)) (node (lf 1482805) (lf 1035922479140749356) (lf 1482805) (lf 1482805)) (node (lf 53332690001951) (lf 8412679184486756958292) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 7674638242969750470664) (lf 3277079) (lf 3277079))) (node (node (lf 954862087049461892) (lf 131955086458956) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 55530236715075) (lf 918833286070501428) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577781959) (lf 9371972933313251541088) (lf 16577781959) (lf 16577781959)) (node (lf 3195211) (lf 7674737324360576057356) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 85767947206684) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 1053958868151468086) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332299202606) (lf 1130494776270176282) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 9060286475) (lf 882793492458536992) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 13221666949) (lf 116558702215196) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 1116985074618122280) (lf 11879702695) (lf 11879702695)) (node (lf 135804653068487) (lf 9371954901322555981888) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905708437720) (lf 7453151213295266594824) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214731789) (lf 15301640246) (lf 2214731789) (lf 2214731789)) (node (lf 4362526761) (lf 8634031084182186917932) (lf 4362526761) (lf 4362526761)) (node (lf 53332690018385) (lf 9150593983432754987092) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 8191291192222633558024) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 131955757547606) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 954875284410613892) (lf 9150548929844295155764) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712081637) (lf 9372063008604333998182) (lf 16712081637) (lf 16712081637)) (node (lf 3318163) (lf 7674566191972782178324) (lf 3318163) (lf 3318163))) (node (node (lf 88858040197222780681601030) (lf 8265006121918684200988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 136347495645238) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712696983726) (lf 1130534359092019232) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 14228185172) (lf 972870983906312228) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 92918464454789) (lf 112161460944936) (lf 92918464454789) (lf 92918464454789)) (node (lf 91882494582086001678942224) (lf 7822338313941447966760) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769429) (lf 1008923970718318664) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443678942) (lf 720650709586149384) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11879587985) (lf 131953878499386) (lf 11879587985) (lf 11879587985)) (node (lf 12550824091) (lf 8634112148975479734316) (lf 12550824091) (lf 12550824091)) (node (lf 15504023779) (lf 1080981565830021206) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 8781316788803793485836) (lf 3326257) (lf 3326257))) (node (node (lf 88521223348365) (lf 126459138850916) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575395639430) (lf 9371999930721760002100) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407546245323) (lf 1130522262853320712) (lf 131407546245323) (lf 131407546245323)) (node (lf 3441003) (lf 5903651740395191353366) (lf 3441003) (lf 3441003))) (node (node (lf 3288670247) (lf 8265096193911231774748) (lf 3288670247) (lf 3288670247)) (node (lf 101553310987325458780586000) (lf 864793389076840506) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16174948529) (lf 1130534359494672422) (lf 16174948529) (lf 16174948529)) (node (lf 774711497837576199) (lf 7969786164642314584102) (lf 774711497837576199) (lf 774711497837576199))))) (node (node (node (node (lf 1106053) (lf 1116998269764829248) (lf 7674728336952530599984) (lf 1106053)) (node (lf 6862972516324592599178) (lf 6641602578033813061672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134467) (lf 9372026955618059157562) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 1130522267014070342) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (node (lf 8855301943827497287824) (lf 9372026945722454507560) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 745501) (lf 1035940071327088716) (lf 745501) (lf 745501)) (node (lf 3195149) (lf 7674593206973476683784) (lf 3195149) (lf 3195149))) (node (node (lf 10182836931262867980292) (lf 15301640264) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 5033746499) (lf 864790090541957172) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 1053968763756265562) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227973) (lf 882782497342259212) (lf 3227973) (lf 3227973))) (node (node (lf 123705863938193) (lf 774704901438930972) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291233317385788735498) (lf 136347495497782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855504637150434525356) (lf 137998775910422) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3449251) (lf 7969930271034297679894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 1117015862219309152) (lf 8191327255104513048646) (lf 872488965)) (node (lf 129754184655018) (lf 7822230227550390878248) (lf 129754184655018) (lf 129754184655018)) (node (lf 1098997070629994644) (lf 963875879414054976) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7986798679) (lf 6124949611188743929864) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 128654940913716) (lf 385055) (lf 385055)) (node (lf 1387137825643986964) (lf 9371783753541599313964) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105784551419033653416149022) (lf 9371909876321398472788) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326235) (lf 7453367386077380771848) (lf 3326235) (lf 3326235))) (node (node (lf 10256777031044682629126) (lf 123159530176596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55530236715013) (lf 954862083089530932) (lf 55530236715013) (lf 55530236715013)) (node (lf 127008828350631) (lf 8855491120846208843872) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211601) (lf 8781587004781436207116) (lf 3211601) (lf 3211601))) (node (node (lf 55528357404707) (lf 1053928081825644572) (lf 55528357404707) (lf 55528357404707)) (node (lf 130305886871693) (lf 117653784674358) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 1130512368456482842) (lf 132507192090799) (lf 132507192090799)) (node (lf 11275427880) (lf 7231889376796291186720) (lf 11275427880) (lf 11275427880)))) (node (node (node (lf 581639) (lf 125354795368476) (lf 581639) (lf 581639)) (node (lf 1433771) (lf 8486340035802906968104) (lf 1433771) (lf 1433771)) (node (lf 9076798002144061571270) (lf 9371999937318829768768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056429) (lf 5903633718300100444168) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 16643981366) (lf 3288473609) (lf 3288473609)) (node (lf 8120705077) (lf 963864884297777196) (lf 8120705077) (lf 8120705077)) (node (lf 123710025179345) (lf 8855473099850629562452) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 5682263784414951669772) (lf 3162411) (lf 3162411))) (node (node (lf 102265051635850) (lf 15301640282) (lf 102265051635850) (lf 102265051635850)) (node (lf 1630279) (lf 1035926877187555380) (lf 1630279) (lf 1630279)) (node (lf 136355549855972) (lf 1130480481410842632) (lf 136355549855972) (lf 136355549855972)) (node (lf 3375461) (lf 7305658332095684329492) (lf 3375461) (lf 3375461))) (node (node (lf 88859811120685952352403462) (lf 918820090991411228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1053965465221333046) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713584) (lf 138001997414436) (lf 202317723713584) (lf 202317723713584)) (node (lf 1106010) (lf 936856480001851428) (lf 1106010) (lf 1106010)))) (node (node (node (lf 92368171745412) (lf 123156577386536) (lf 92368171745412) (lf 92368171745412)) (node (lf 132503030849709) (lf 8486421100596199784488) (lf 132503030849709) (lf 132503030849709)) (node (lf 136903762043093) (lf 126450683035720) (lf 136903762043093) (lf 136903762043093)) (node (lf 3219847) (lf 7674566185375712411656) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 112163071557696) (lf 1204243) (lf 1204243)) (node (lf 17114341563) (lf 8855491092258906521644) (lf 17114341563) (lf 17114341563)) (node (lf 15772475619) (lf 9150593984532266614870) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 7231799293808627335180) (lf 3473717) (lf 3473717))) (node (node (lf 86321998758028) (lf 139653278580836) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933703852103) (lf 1035930175722176566) (lf 48933703852103) (lf 48933703852103)) (node (lf 129207851638955) (lf 1130484879725854732) (lf 129207851638955) (lf 129207851638955)) (node (lf 3285391) (lf 8191048005539336503318) (lf 3285391) (lf 3285391))) (node (node (lf 26940786647049) (lf 1008892084881145884) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353741) (lf 9150503897146556252218) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 1130514568553513002) (lf 811091) (lf 811091)) (node (lf 1053934681110429736) (lf 7969876236634862157862) (lf 1053934681110429736) (lf 1053934681110429736)))))) (node (node (node (node (node (lf 155653) (lf 1035922481624170540) (lf 8191291208715307974694) (lf 155653)) (node (lf 11342766217) (lf 1144000075715526684) (lf 11342766217) (lf 11342766217)) (node (lf 123159329734800) (lf 1008908577555562554) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056437) (lf 1130511270421233712) (lf 2056437) (lf 2056437))) (node (node (lf 352267) (lf 136350717116456) (lf 352267) (lf 352267)) (node (lf 132503030833321) (lf 8412670153098246389800) (lf 132503030833321) (lf 132503030833321)) (node (lf 136354476007638) (lf 1026943867054456904) (lf 136354476007638) (lf 136354476007638)) (node (lf 3350935) (lf 891787497707962376) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 125357211287616) (lf 10403094675) (lf 10403094675)) (node (lf 139650863153326) (lf 98960878780468) (lf 139650863153326) (lf 139650863153326)) (node (lf 8634112179769926238370) (lf 1026943867054456922) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277113) (lf 6272586616372495335436) (lf 3277113) (lf 3277113))) (node (node (lf 2080595991) (lf 136355146301546) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 105559156588598) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444022773874507946) (lf 1130494775330652172) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3441009) (lf 999881586956861462) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1204359) (lf 131950455947336) (lf 8781650074967428808752) (lf 1204359)) (node (lf 1417261) (lf 7822194198753371848744) (lf 1417261) (lf 1417261)) (node (lf 5973385285) (lf 8265060184905422045248) (lf 5973385285) (lf 5973385285)) (node (lf 2007269) (lf 1130525565817438282) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 12080037940) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 810742496966901804) (lf 3959873587) (lf 3959873587)) (node (lf 696349) (lf 8855446073854818779212) (lf 696349) (lf 696349)) (node (lf 3244303) (lf 7231889363602151653384) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626117) (lf 17046683720) (lf 99516339626117) (lf 99516339626117)) (node (lf 13624729795) (lf 963869282075738164) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 1117021358502264922) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227975) (lf 7674611223571009454092) (lf 3227975) (lf 3227975))) (node (node (lf 123158188531868) (lf 810733698457960476) (lf 123158188531868) (lf 123158188531868)) (node (lf 1053954476615417994) (lf 1080976068271767606) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826572574823) (lf 1130512368188047382) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359103) (lf 7674566195271317061658) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 8781650089261079969866) (lf 2483134469)) (node (lf 3288719403) (lf 864783491727278120) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 1053947873035239488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 7453115184498247565320) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187975) (lf 12885426230) (lf 1187975) (lf 1187975)) (node (lf 3691405351) (lf 94564040376364) (lf 3691405351) (lf 3691405351)) (node (lf 15034212566) (lf 1080980466318393428) (lf 15034212566) (lf 15034212566)) (node (lf 3293473) (lf 7674737322161552801800) (lf 3293473) (lf 3293473))) (node (node (lf 117657878806662) (lf 136353669906516) (lf 117657878806662) (lf 117657878806662)) (node (lf 117111747289283) (lf 8855392017465150701620) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 8855473108646722584676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 7231817312605183361044) (lf 3490133) (lf 3490133))) (node (node (lf 55528894341157) (lf 8264979100320919928860) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027697860) (lf 1117010363385823286) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773485231) (lf 1130494776672829472) (lf 140203773485231) (lf 140203773485231)) (node (lf 1138742) (lf 765703198936973348) (lf 1138742) (lf 1138742)))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 9150449844055423057960) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 116554273030216) (lf 53332287348821) (lf 53332287348821)) (node (lf 210015244697710) (lf 7305586267904576503816) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 9731940489) (lf 116560715481146) (lf 9731940489) (lf 9731940489)) (node (lf 1405189058732654632) (lf 1035922479141044268) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 123709958062240) (lf 9150666041026793046100) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440941) (lf 6493920523659648335884) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236557) (lf 17046683738) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821732469624815622) (lf 8412724202890844700724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 137997836386312) (lf 1925227) (lf 1925227)) (node (lf 3539301) (lf 8781532965983954173972) (lf 3539301) (lf 3539301))) (node (node (lf 1035920284480454790) (lf 1053928081825792028) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434569) (lf 1053968763756265526) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107185) (lf 1130500274633703462) (lf 132507192107185) (lf 132507192107185)) (node (lf 15436144742) (lf 972891874627551268) (lf 15436144742) (lf 15436144742))))) (node (node (node (node (lf 155659) (lf 1116991672695062580) (lf 7969876238833885413418) (lf 155659)) (node (lf 58827831877675) (lf 9371954881531346681884) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 1144016568389943354) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 1130522265537675312) (lf 2056439) (lf 2056439))) (node (node (lf 1400971) (lf 11543314476) (lf 1400971) (lf 1400971)) (node (lf 106114751733905) (lf 1080956277062582312) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376087579) (lf 1144040757645852744) (lf 6376087579) (lf 6376087579)) (node (lf 3178761) (lf 999873890375467016) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 136352327729216) (lf 12013723795) (lf 12013723795)) (node (lf 4362477601) (lf 1008905279020384308) (lf 4362477601) (lf 4362477601)) (node (lf 1603336999258325028) (lf 1117015860944044122) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473723) (lf 720652908609404940) (lf 3473723) (lf 3473723))) (node (node (lf 53328528793629) (lf 139654620758136) (lf 53328528793629) (lf 53328528793629)) (node (lf 12101460473106039095304) (lf 112155286896694) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906726061) (lf 1130514566540247052) (lf 15906726061) (lf 15906726061)) (node (lf 3391859) (lf 7305793441184017317910) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335435) (lf 116557561413716) (lf 8781541999571487998020) (lf 1335435)) (node (lf 26941055082509) (lf 8486276985408123666472) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 8265096213702441074752) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523817079) (lf 1130525566756962392) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046286980976582794) (lf 112162266251316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 94564040228908) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034775) (lf 9150666036628746534988) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 7231916385199915925512) (lf 3227925) (lf 3227925))) (node (node (lf 810733704834072708) (lf 123158993305676) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15235375299) (lf 1053941275965325364) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 1144050653250650202) (lf 15504007335) (lf 15504007335)) (node (lf 3408201) (lf 7453367388276404027404) (lf 3408201) (lf 3408201))) (node (node (lf 2885984291) (lf 864776894657511452) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 1008922871206674486) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 1130534358420930582) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473791) (lf 8191102050933888303130) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 1008898681950617640) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 8412724209487914467392) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 666607514057605128) (lf 2039929) (lf 2039929))) (node (node (lf 95667176423558) (lf 14362001462) (lf 95667176423558) (lf 95667176423558)) (node (lf 4362526773) (lf 7896161321232462676012) (lf 4362526773) (lf 4362526773)) (node (lf 17047478486) (lf 8486511196778003169364) (lf 17047478486) (lf 17047478486)) (node (lf 3162407) (lf 7674755336560062316552) (lf 3162407) (lf 3162407))) (node (node (lf 50029859676187) (lf 125358687682646) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111747289221) (lf 8265105214304626065460) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712081639) (lf 9371999958209550696550) (lf 16712081639) (lf 16712081639)) (node (lf 3178845) (lf 7231844334202947633172) (lf 3178845) (lf 3178845))) (node (node (lf 1368103) (lf 7822284264148849655836) (lf 1368103) (lf 1368103)) (node (lf 1062963875027648652) (lf 126450683035702) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1080995317913796782) (lf 1130514567882424352) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 589835) (lf 936839987327189028) (lf 589835) (lf 589835)))) (node (node (node (lf 79791760605864921497911300) (lf 102265856147496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672337) (lf 92365017120808) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769431) (lf 1053958868151468104) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783983) (lf 693629111821877256) (lf 17114783983) (lf 17114783983))) (node (node (lf 10805715081) (lf 125356808634426) (lf 10805715081) (lf 10805715081)) (node (lf 172627285393434) (lf 1144008871808548908) (lf 172627285393434) (lf 172627285393434)) (node (lf 6913040483) (lf 1026938369496268886) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7674512144379207122956) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397525) (lf 131956428636256) (lf 88521223397525) (lf 88521223397525)) (node (lf 117661100425350) (lf 9150593965840568942644) (lf 117661100425350) (lf 117661100425350)) (node (lf 1630363545428901930) (lf 1130512367248523272) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457383) (lf 7969930269934786052116) (lf 3457383) (lf 3457383))) (node (node (lf 26940786663461) (lf 8855355975473992138780) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192781) (lf 1144046255204073526) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177937) (lf 1130517866820010022) (lf 16175177937) (lf 16175177937)) (node (lf 774704907143184412) (lf 7674611237864660615206) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548883) (lf 102263910252602) (lf 8191291210914331230250) (lf 548883)) (node (lf 90068884532267569981440010) (lf 8855491083462813499420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 9371981919621785370682) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 1130517868833275972) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 11543461932) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8855301943827497320616) (lf 8855473075661373751336) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 794715) (lf 9150539935839179931724) (lf 794715) (lf 794715)) (node (lf 3293449) (lf 7231871349203642138632) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 14362001480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 837768491569725492) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1080989262411497562) (lf 15906676933) (lf 15906676933)) (node (lf 3473729) (lf 7674566187574735667212) (lf 3473729) (lf 3473729))) (node (node (lf 10625756967207516225552) (lf 7822176177757792567324) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99739700883462732043010058) (lf 123151745351734) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 1130496974890811412) (lf 15906676941) (lf 15906676941)) (node (lf 3375481) (lf 7674737329858134196246) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 128649974726663) (lf 8781623064364780814404) (lf 1597603)) (node (lf 130304007577771) (lf 9371720700947792756776) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098997070630109332) (lf 8855392024062220468288) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523800679) (lf 5682227753418909384712) (lf 8523800679) (lf 8523800679))) (node (node (lf 647185) (lf 123157382692916) (lf 647185) (lf 647185)) (node (lf 3557187621) (lf 1053936877918666796) (lf 3557187621) (lf 3557187621)) (node (lf 69825364451415) (lf 8486466160781729382484) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 7969786148149640167432) (lf 3293463) (lf 3293463))) (node (node (lf 954862087519248516) (lf 136353133035596) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 46734412161093) (lf 8265060178308352278580) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 8634112177562782056544) (lf 15503777959) (lf 15503777959)) (node (lf 3244363) (lf 7674755338759085572108) (lf 3244363) (lf 3244363))) (node (node (lf 15235080355) (lf 1008892084880850972) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323595) (lf 1080980466318344246) (lf 130306155323595) (lf 130306155323595)) (node (lf 110621361574202983892762670) (lf 1130496975293464602) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 10470088732) (lf 891800691847495712) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 73735) (lf 117658213859356) (lf 73735) (lf 73735)) (node (lf 1450159) (lf 1144006672784998440) (lf 1450159) (lf 1450159)) (node (lf 122609976533143) (lf 8634103152771341254720) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 7674512142180183867400) (lf 2089211) (lf 2089211))) (node (node (lf 3288473613) (lf 15435874358) (lf 3288473613) (lf 3288473613)) (node (lf 8120705079) (lf 8855392013067104190508) (lf 8120705079) (lf 8120705079)) (node (lf 53332689952801) (lf 9371954912317672259668) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 8781587002582412951560) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 136353804124246) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026932878448541828) (lf 9371909858729212428340) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175112361) (lf 9150666053121420951658) (lf 16175112361) (lf 16175112361)) (node (lf 3342687) (lf 882786895388770324) (lf 3342687) (lf 3342687))) (node (node (lf 88859811084653856798556166) (lf 8412580074508629049372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 139646433181750) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 137999849668644) (lf 1974385) (lf 1974385)) (node (lf 14228217940) (lf 999892582073188388) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 756683911430455428) (lf 116559507521576) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91882494649641645491159056) (lf 7896125290236420390952) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426865737) (lf 1117010363385823304) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 6125039683181291503624) (lf 3162371) (lf 3162371))) (node (node (lf 14027071633) (lf 136351925076026) (lf 14027071633) (lf 14027071633)) (node (lf 12550758555) (lf 8855473077860397006892) (lf 12550758555) (lf 12550758555)) (node (lf 15772459235) (lf 1144031961552732246) (lf 15772459235) (lf 15772459235)) (node (lf 3375413) (lf 5682272791614206427148) (lf 3375413) (lf 3375413))) (node (node (lf 720662262378037388) (lf 128658162139236) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120453701) (lf 9150666023434607001652) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 1130525561388253192) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457387) (lf 693636808403271702) (lf 3457387) (lf 3457387))) (node (node (lf 26940786663433) (lf 8486457122796149047324) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901283135817486237712) (lf 8265006138411358617658) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919390896) (lf 1130500274902138922) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 774711497837576203) (lf 8781442903887011250214) (lf 774711497837576203) (lf 774711497837576203))))) (node (node (node (node (lf 1138821) (lf 112155286896647) (lf 7969876242132420296752) (lf 1138821)) (node (lf 8633859947400709554314) (lf 774711498508697640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 954868679756546112) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 1130525565549002822) (lf 1859763) (lf 1859763))) (node (node (lf 112710479126669) (lf 128654404042796) (lf 112710479126669) (lf 112710479126669)) (node (lf 8855301943827363070096) (lf 810742494550982700) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 794709) (lf 1117004865827717196) (lf 794709) (lf 794709)) (node (lf 3244301) (lf 7969741112153366380552) (lf 3244301) (lf 3244301))) (node (node (lf 10182981046450943836164) (lf 15435874376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13356277955) (lf 8265006135112823734324) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 1080990361923141722) (lf 61029808365607) (lf 61029808365607)) (node (lf 3293509) (lf 972854491231846412) (lf 3293509) (lf 3293509))) (node (node (lf 123708011454621) (lf 774704903854850076) (lf 123708011454621) (lf 123708011454621)) (node (lf 129206375243971) (lf 954875276826345526) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 1130494776001740822) (lf 1957999) (lf 1957999)) (node (lf 3473785) (lf 720660605190799386) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409359877) (lf 1053968763756265479) (lf 8781623065464292442182) (lf 1409359877)) (node (lf 1062946280693907596) (lf 810740297943646248) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 8265105220901695832128) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 6272523563778688778248) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 131953475846196) (lf 647199) (lf 647199)) (node (lf 16376045746) (lf 7822284272944942678060) (lf 16376045746) (lf 16376045746)) (node (lf 105785658228184424664121374) (lf 1008922871206723668) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 7674728314962298044424) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044238822162438) (lf 125358553464916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55531042086981) (lf 8265096207105371308084) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 9150639026026098540640) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244369) (lf 5682272796012252938260) (lf 3244369) (lf 3244369))) (node (node (lf 55528894275619) (lf 1080949679992520732) (lf 55528894275619) (lf 55528894275619)) (node (lf 130306155323589) (lf 1008923970718318646) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735783) (lf 1130514567479771162) (lf 140203907735783) (lf 140203907735783)) (node (lf 11543830572) (lf 7305793446681575456800) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1122439) (lf 126454307012636) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 8855274917277769089064) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571222) (lf 954875276826345544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007277) (lf 675614713312362504) (lf 2007277) (lf 2007277))) (node (node (lf 5435957257) (lf 17046683702) (lf 5435957257) (lf 5435957257)) (node (lf 8120606761) (lf 8265105209906579554348) (lf 8120606761) (lf 8120606761)) (node (lf 123710025179297) (lf 9371981933915436531796) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195179) (lf 5903624713299868942348) (lf 3195179) (lf 3195179))) (node (node (lf 837755303000948874) (lf 15435874394) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 56630687899719) (lf 1053941275965472820) (lf 56630687899719) (lf 56630687899719)) (node (lf 131956832239784) (lf 1130484879457419272) (lf 131956832239784) (lf 131956832239784)) (node (lf 3391845) (lf 7231916391796985692180) (lf 3391845) (lf 3391845))) (node (node (lf 96218610196643) (lf 963856087936204828) (lf 96218610196643) (lf 96218610196643)) (node (lf 6375989319) (lf 1080987063388209206) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792661942320) (lf 138002265882660) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1138778) (lf 972885277557686308) (lf 1138778) (lf 1138778)))) (node (node (node (lf 92368641532038) (lf 125355600674856) (lf 92368641532038) (lf 92368641532038)) (node (lf 106114751783081) (lf 8855355982071061905448) (lf 106114751783081) (lf 106114751783081)) (node (lf 136904298930391) (lf 128649974726728) (lf 136904298930391) (lf 136904298930391)) (node (lf 3252619) (lf 747672307484622856) (lf 3252619) (lf 3252619))) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (node (lf 17114341551) (lf 9371999926323713490988) (lf 17114341551) (lf 17114341551)) (node (lf 15504007363) (lf 9371954913417183887446) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 7453160222693544607756) (lf 3522869) (lf 3522869))) (node (node (lf 87971467526284) (lf 131956831289446) (lf 87971467526284) (lf 87971467526284)) (node (lf 44535120453641) (lf 1144016568389681206) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234498250) (lf 1130485979237498892) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3309935) (lf 720658406167543830) (lf 3309935) (lf 3309935))) (node (node (lf 2751766537) (lf 1026906483659063324) (lf 2751766537) (lf 2751766537)) (node (lf 123709085556881) (lf 954865381624414266) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 1130517867088445482) (lf 811059) (lf 811059)) (node (lf 954857688331354156) (lf 8191237165519779430438) (lf 954857688331354156) (lf 954857688331354156)))))) (node (node (node (node (node (lf 286725) (lf 1053936880133685292) (lf 7969786166841337839658) (lf 286725)) (node (lf 11879653513) (lf 8634085118581622439964) (lf 11879653513) (lf 11879653513)) (node (lf 131955422757008) (lf 1035930175722438714) (lf 131955422757008) (lf 131955422757008)) (node (lf 2007267) (lf 1130512369932877872) (lf 2007267) (lf 2007267))) (node (node (lf 614411) (lf 139649252048936) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 1008898681950912552) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 1035951066443415624) (lf 136354476007636) (lf 136354476007636)) (node (lf 3416479) (lf 909801896485879816) (lf 3416479) (lf 3416479))) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (node (lf 17047224494) (lf 954862082686631988) (lf 17047224494) (lf 17047224494)) (node (lf 1876069) (lf 1035951066443415642) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7231817308207136849932) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 139653681234026) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852041) (lf 1008911876090232886) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 1130496974353940492) (lf 16175177963) (lf 16175177963)) (node (lf 3457393) (lf 7231871356900223533078) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335431) (lf 139647037456456) (lf 7674737355146901635140) (lf 1335431)) (node (lf 26941055131685) (lf 7895981175048344272936) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704818709) (lf 9371864829330008408128) (lf 5704818709) (lf 5704818709)) (node (lf 2007253) (lf 1130534361910591562) (lf 2007253) (lf 2007253))) (node (node (lf 6346382602072256233604) (lf 102266661453876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550840499) (lf 8264952087519248678956) (lf 12550840499) (lf 12550840499)) (node (lf 630813) (lf 9150593979034708475980) (lf 630813) (lf 630813)) (node (lf 3260687) (lf 7674611221371986198536) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670533) (lf 116561923440716) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161600707) (lf 98962086887476) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 1144042956669141082) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260743) (lf 7969759128750899150860) (lf 3260743) (lf 3260743))) (node (node (lf 123158188531856) (lf 7527082315773431414812) (lf 123158188531856) (lf 123158188531856)) (node (lf 128656485138570) (lf 1144026463994478646) (lf 128656485138570) (lf 128656485138570)) (node (lf 62129856897071) (lf 1130514567211335702) (lf 62129856897071) (lf 62129856897071)) (node (lf 3383707) (lf 747682203089272858) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 98966515908636) (lf 8191327260602071187536) (lf 4630618117)) (node (lf 3288719399) (lf 92363809013800) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038389123694614) (lf 1080969471202115648) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 7674476113383164837896) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433745) (lf 589878) (lf 1433745) (lf 1433745)) (node (lf 3691405335) (lf 1035922479140896812) (lf 3691405335) (lf 3691405335)) (node (lf 139653010940118) (lf 1117009263874228308) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260709) (lf 7969885227341442498568) (lf 3260709) (lf 3260709))) (node (node (lf 14362534022) (lf 139652204838996) (lf 14362534022) (lf 14362534022)) (node (lf 125907840311491) (lf 9150539922645040398388) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175128805) (lf 9371981942711529554020) (lf 16175128805) (lf 16175128805)) (node (lf 3408215) (lf 7305604288900155785236) (lf 3408215) (lf 3408215))) (node (node (lf 55528894275589) (lf 8633913981795782049820) (lf 55528894275589) (lf 55528894275589)) (node (lf 936861435992506508) (lf 1144031961552699446) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773452463) (lf 1130496975696117792) (lf 140203773452463) (lf 140203773452463)) (node (lf 12886007872) (lf 792724797103849508) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 40134926016521) (lf 94569274638376) (lf 40134926016521) (lf 40134926016521)) (node (lf 35737416605737) (lf 918826688061177896) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603593) (lf 1008922871206674504) (lf 48934106603593) (lf 48934106603593)) (node (lf 210015244697694) (lf 7674521149379438624776) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10805715085) (lf 117660227125306) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 1053936877918961708) (lf 1531963) (lf 1531963)) (node (lf 123709957996704) (lf 9372026969911710318676) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522861) (lf 7231790286609372577804) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 125359358771296) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 8486511179185817124916) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 1130494775062216712) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 7674737328758622568468) (lf 3359079) (lf 3359079))) (node (node (lf 1035923583082487942) (lf 7822338307344378200092) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62128917192783) (lf 1144040757645852726) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 1130511269750145062) (lf 16175194321) (lf 16175194321)) (node (lf 15435874315) (lf 1071978764487606308) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 286731) (lf 1116991672963498036) (lf 7674737340853250474026) (lf 286731)) (node (lf 58827831894059) (lf 8634112140179386712092) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107603027) (lf 8855446063959214129210) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 1130525564072607792) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 112161729380396) (lf 1663115) (lf 1663115)) (node (lf 132504104607913) (lf 1116985074618417192) (lf 132504104607913) (lf 132504104607913)) (node (lf 6107586635) (lf 954875277229064268) (lf 6107586635) (lf 6107586635)) (node (lf 3211529) (lf 1071931485487136776) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 139650862661696) (lf 14161207443) (lf 14161207443)) (node (lf 175926222913568) (lf 1026919677798301748) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603336999258325028) (lf 1144037459110920282) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522875) (lf 6125039685380314759180) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293661) (lf 6346436651858344083484) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460473106039078920) (lf 116553870278710) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175177957) (lf 1130517865075179532) (lf 16175177957) (lf 16175177957)) (node (lf 3424627) (lf 7453367393773962166294) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597579) (lf 1008922874092453972) (lf 7969930296323065118788) (lf 1597579)) (node (lf 1351106279510458404) (lf 8633850937998068514856) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 117112149942421) (lf 8412670166292385923136) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 1130534363252768862) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980775231620) (lf 116560312827956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 1008900880973873196) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701915) (lf 963886874530332756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 7305703361494888349704) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 125358016593996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8338874188302428700867) (lf 1116991671688036404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 8486529217773582450784) (lf 16040911047) (lf 16040911047)) (node (lf 3490121) (lf 7674728317161321299980) (lf 3490121) (lf 3490121))) (node (node (lf 2886000675) (lf 918820090991263772) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 1026937269984591926) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 1130491477735243802) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506559) (lf 8191291202118238208026) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10000375941) (lf 10469572636) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 1026913080728535080) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 8486511185782886891584) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716307161176) (lf 7231790284410349322248) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187857) (lf 737334) (lf 1187857) (lf 1187857)) (node (lf 3691421737) (lf 954857685043019820) (lf 3691421737) (lf 3691421737)) (node (lf 1843297) (lf 8634085149367948017748) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 7969903241739952013320) (lf 3211559) (lf 3211559))) (node (node (lf 50031738724379) (lf 126458199326806) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182341) (lf 8412679166894570913844) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175128745) (lf 9150666050922397696102) (lf 16175128745) (lf 16175128745)) (node (lf 3211615) (lf 7305631310497920057364) (lf 3211615) (lf 3211615))) (node (node (lf 56628540153895) (lf 7896071240443822080028) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 128649974726710) (lf 5436465227) (lf 5436465227)) (node (lf 1144046262788374702) (lf 1130517866417356832) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 1138760) (lf 999890383049900068) (lf 1138760) (lf 1138760)))) (node (node (node (lf 9740205152082650513412) (lf 105564391079976) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91880723694654925561987088) (lf 1026913080728682536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882121) (lf 1117009263874179144) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114783967) (lf 6125012661583527231496) (lf 17114783967) (lf 17114783967))) (node (node (lf 11879456905) (lf 126456320278586) (lf 11879456905) (lf 11879456905)) (node (lf 1414162721943142426) (lf 8486511174787770613804) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 1035945568885227606) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 7969660049559096819724) (lf 3260721) (lf 3260721))) (node (node (lf 88521223397517) (lf 136354475212896) (lf 88521223397517) (lf 88521223397517)) (node (lf 126457193447558) (lf 9371954894725486215220) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630361895557480490) (lf 1130514566271811592) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359083) (lf 8191291198819703324692) (lf 3359083) (lf 3359083))) (node (node (lf 2751782949) (lf 9150503880653881835548) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192777) (lf 1144050653250650166) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177905) (lf 1130522264866586662) (lf 16175177905) (lf 16175177905)) (node (lf 837755301926486044) (lf 7453277330577507614758) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 548899) (lf 1008908580441292858) (lf 8781650071668893925418) (lf 548899)) (node (lf 102816082665643) (lf 9150638988642703196188) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916739) (lf 8855491099955487916090) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 1130514570432561222) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 123156845821996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8855234388183685070992) (lf 8855491090059883266088) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 745557) (lf 8265105227498765598796) (lf 745557) (lf 745557)) (node (lf 3326217) (lf 7305658325498614562824) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 737352) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 837768492777685044) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260036) (lf 1117018059967332442) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3547567) (lf 747674506507878412) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516209168) (lf 756690505345335324) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 99740291179273090748661770) (lf 125351037042742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 1130534358286712852) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 7969885235038023893014) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 136348770959450) (lf 7969930297422576746566) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 810740295527727144) (lf 130304007577741) (lf 130304007577741)) (node (lf 9002984002601856041108) (lf 9150539929242110165056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 5903588682303826657288) (lf 8523800663) (lf 8523800663))) (node (node (lf 253963) (lf 125356405981236) (lf 253963) (lf 253963)) (node (lf 3557187605) (lf 837764094731173932) (lf 3557187605) (lf 3557187605)) (node (lf 69825364451359) (lf 8634040113371674230868) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 8781442887394336833544) (lf 3195163) (lf 3195163))) (node (node (lf 47830836371475) (lf 117661971955796) (lf 47830836371475) (lf 47830836371475)) (node (lf 55530505183301) (lf 9150503893848021368884) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 8855473106447699329120) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342667) (lf 8781559983183671934988) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 1026906483658768412) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 1117009263874179126) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090855) (lf 1130500273828397082) (lf 132507192090855) (lf 132507192090855)) (node (lf 10470121500) (lf 999887084515000352) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 188423) (lf 10469720092) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 837761894499958824) (lf 16040468655) (lf 16040468655)) (node (lf 135804653068439) (lf 9371972915721065496640) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056427) (lf 8191020976244990836744) (lf 2056427) (lf 2056427))) (node (node (lf 5435957261) (lf 15704342582) (lf 5435957261) (lf 5435957261)) (node (lf 8120623145) (lf 9150539918246993887276) (lf 8120623145) (lf 8120623145)) (node (lf 53332287299617) (lf 9371972926716181774420) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 8781623031379431981064) (lf 3326247) (lf 3326247))) (node (node (lf 102814874558611) (lf 139652339056726) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026937276495052932) (lf 1008905279020679220) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711983273) (lf 9372063010803357253738) (lf 16711983273) (lf 16711983273)) (node (lf 3490145) (lf 891794094777729044) (lf 3490145) (lf 3490145))) (node (node (lf 88859811120682653817520134) (lf 8633941003393546321948) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 1026943867054456886) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 138000118136868) (lf 62129856716849) (lf 62129856716849)) (node (lf 14362402902) (lf 972874282441244708) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 79174032212100) (lf 117659019165736) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318524526761) (lf 918826689000734760) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769417) (lf 123151745499208) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 7231844327605877866504) (lf 3187075) (lf 3187075))) (node (node (lf 14027202705) (lf 139650460008506) (lf 14027202705) (lf 14027202705)) (node (lf 1126002723126591642) (lf 9150620983040286703660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15369789635) (lf 8486511197877514797142) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 5903633720499123699724) (lf 3391797) (lf 3391797))) (node (node (lf 87971467575444) (lf 131956697071716) (lf 87971467575444) (lf 87971467575444)) (node (lf 48933166964805) (lf 9372062981116543303732) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 1130534357481406472) (lf 131407411962027) (lf 131407411962027)) (node (lf 3162479) (lf 6125012669280108625942) (lf 3162479) (lf 3162479))) (node (node (lf 2751782921) (lf 8634031075386093895708) (lf 2751782921) (lf 2751782921)) (node (lf 101553901350691461298487312) (lf 954865381221662778) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974947) (lf 1130511270018580522) (lf 974947) (lf 974947)) (node (lf 1035920280117379083) (lf 7305793449980110340134) (lf 1035920280117379083) (lf 1035920280117379083))))) (node (node (node (node (lf 1204357) (lf 116557292929096) (lf 7674737344151785357360) (lf 1204357)) (node (lf 8633913991695816810634) (lf 6862963506918730334248) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 963886882651390098) (lf 105559156654144) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1728691) (lf 1130534361642156102) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 131952938975276) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 6862999537914772619308) (lf 1466419) (lf 1466419)) (node (lf 794701) (lf 1144026463994593356) (lf 794701) (lf 794701)) (node (lf 3293453) (lf 8191102041038283653128) (lf 3293453) (lf 3293453))) (node (node (lf 99516339626131) (lf 15704342600) (lf 99516339626131) (lf 99516339626131)) (node (lf 13624713411) (lf 9150449850652492824628) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780391) (lf 1117019159478976602) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342661) (lf 7231871351402665394188) (lf 3342661) (lf 3342661))) (node (node (lf 123708011454609) (lf 8486276978811053899804) (lf 123708011454609) (lf 123708011454609)) (node (lf 128656552321218) (lf 112156226453558) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129856929895) (lf 1130496975025029142) (lf 62129856929895) (lf 62129856929895)) (node (lf 3187075) (lf 6125039693076896153626) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 1080992560946429959) (lf 7969930299621600002122) (lf 2483101701)) (node (lf 129753983303820) (lf 8264952085320225423400) (lf 129753983303820) (lf 129753983303820)) (node (lf 52232775720983) (lf 1008911876090445888) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 6493884492663606050824) (lf 7986667575) (lf 7986667575))) (node (node (lf 647215) (lf 136351522422836) (lf 647215) (lf 647215)) (node (lf 134152566751380) (lf 8265006130714777223212) (lf 134152566751380) (lf 134152566751380)) (node (lf 105785658228184424395685918) (lf 1026937269984641108) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211553) (lf 7969876220142187741192) (lf 3211553) (lf 3211553))) (node (node (lf 10256777044239291965446) (lf 126458065109076) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 97926090784102505085681668) (lf 8412670159695316156468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 9371999954911015813216) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342673) (lf 7305586274501646270484) (lf 3342673) (lf 3342673))) (node (node (lf 29140078370853) (lf 1144000075715231772) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 1026938369496236086) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735727) (lf 1130517866014703642) (lf 140203907735727) (lf 140203907735727)) (node (lf 12080701492) (lf 7674728328156437577760) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1237127) (lf 128653330300956) (lf 1237127) (lf 1237127)) (node (lf 1433767) (lf 9371783751342576058408) (lf 1433767) (lf 1433767)) (node (lf 9076770979996205891734) (lf 112156226453576) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16779215084) (lf 6124994647185017716744) (lf 16779215084) (lf 16779215084))) (node (node (lf 3288604689) (lf 105565599039546) (lf 3288604689) (lf 3288604689)) (node (lf 8120705065) (lf 8486466138791496826924) (lf 8120705065) (lf 8120705065)) (node (lf 123710025113761) (lf 8855491114249139077204) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 666609713080860684) (lf 3244331) (lf 3244331))) (node (node (lf 102264984453258) (lf 15704342618) (lf 102264984453258) (lf 102264984453258)) (node (lf 56630687883331) (lf 1080962874132348980) (lf 56630687883331) (lf 56630687883331)) (node (lf 136354878750888) (lf 1130485978969063432) (lf 136354878750888) (lf 136354878750888)) (node (lf 3424613) (lf 7305793440084505690132) (lf 3424613) (lf 3424613))) (node (node (lf 127005338443943) (lf 85767947354140) (lf 127005338443943) (lf 127005338443943)) (node (lf 7449731143) (lf 1117015860944044086) (lf 7449731143) (lf 7449731143)) (node (lf 202317723467824) (lf 138003608223780) (lf 202317723467824) (lf 202317723467824)) (node (lf 15033491552) (lf 936857579513495588) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 92368641532036) (lf 126455112319016) (lf 92368641532036) (lf 92368641532036)) (node (lf 132504104607919) (lf 7896161319033439420456) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930389) (lf 131948912263240) (lf 136904298930389) (lf 136904298930389)) (node (lf 3285391) (lf 765686706262540296) (lf 3285391) (lf 3285391))) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (node (lf 17114292399) (lf 9150666019036560490540) (lf 17114292399) (lf 17114292399)) (node (lf 15504007331) (lf 8486529212276024311894) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 7674521151578461880332) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 136354877866086) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964745) (lf 918839882200645686) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234498218) (lf 1130488178260787212) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3342703) (lf 6125039690877872898070) (lf 3342703) (lf 3342703))) (node (node (lf 3288670217) (lf 1035913683048022044) (lf 3288670217) (lf 3288670217)) (node (lf 132505178579089) (lf 8265096210403906191418) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 1130522265135022122) (lf 679987) (lf 679987)) (node (lf 94564040146951) (lf 7674737338654227218470) (lf 94564040146951) (lf 94564040146951)))))) (node (node (node (node (node (lf 548869) (lf 1144008872681259052) (lf 7305793452179133595690) (lf 548869)) (node (lf 96768366002312) (lf 8855446047466539712540) (lf 96768366002312) (lf 96768366002312)) (node (lf 131956429430928) (lf 1053944574500356154) (lf 131956429430928) (lf 131956429430928)) (node (lf 2007251) (lf 1130514568956166192) (lf 2007251) (lf 2007251))) (node (node (lf 1155211) (lf 98967589650476) (lf 1155211) (lf 1155211)) (node (lf 132504104607917) (lf 1035920280117788712) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087635) (lf 1117015860944044104) (lf 6376087635) (lf 6376087635)) (node (lf 3482023) (lf 936823494652755976) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 128655746220096) (lf 14161191059) (lf 14161191059)) (node (lf 17047175342) (lf 963869282075590708) (lf 17047175342) (lf 17047175342)) (node (lf 195719848542276) (lf 1053965465221333082) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391803) (lf 7305604284502109274124) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 136355548954736) (lf 6375596055) (lf 6375596055)) (node (lf 12101460473106039095364) (lf 1035933474257109046) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726117) (lf 1130500272888872972) (lf 15906726117) (lf 15906726117)) (node (lf 3482023) (lf 7674593214670058078230) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 954875280517398604) (lf 7969885260326791331908) (lf 1597575)) (node (lf 26941055131661) (lf 774711500924616744) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544182333624451366932) (lf 7896161332227578953792) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007221) (lf 1130525566220091472) (lf 2007221) (lf 2007221))) (node (node (lf 7526974222789667537028) (lf 105565196386356) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170915) (lf 9150395803058917769260) (lf 12148170915) (lf 12148170915)) (node (lf 12839366270349736509468) (lf 9371954907919625748556) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3293455) (lf 7969759126551875895304) (lf 3293455) (lf 3293455))) (node (node (lf 117110136348821) (lf 117661435084876) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235342531) (lf 1008905279020531764) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012120989734) (lf 1117024657037197402) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3293511) (lf 7674638245168773726220) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 7822230220953321111580) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 963886874261880886) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 1130517865746268182) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408255) (lf 999883785980117018) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9463472261) (lf 10469425180) (lf 8781623070961850581072) (lf 9463472261)) (node (lf 7449485359) (lf 954855485616865320) (lf 7449485359) (lf 7449485359)) (node (lf 122610110882003) (lf 1116998268757950528) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 5682263782215928414216) (lf 17114783959) (lf 17114783959))) (node (node (lf 1433739) (lf 13690830902) (lf 1433739) (lf 1433739)) (node (lf 3691307031) (lf 8633995055385167888428) (lf 3691307031) (lf 3691307031)) (node (lf 17047486687) (lf 1144030862041104468) (lf 17047486687) (lf 17047486687)) (node (lf 3309861) (lf 8191246156226359771144) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 14362034262) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 9371900851529957670964) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711999717) (lf 8855491124144743727206) (lf 16711999717) (lf 16711999717)) (node (lf 3424599) (lf 7674539170375017906196) (lf 3424599) (lf 3424599))) (node (node (lf 88255274378863047984037892) (lf 8855274910680699322396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062963875027697804) (lf 123151745499190) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1144046262788374758) (lf 1130500274231050272) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 589831) (lf 882796790993436708) (lf 589831) (lf 589831)))) (node (node (node (lf 9740061023700435124228) (lf 98967321215016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695672361) (lf 954855485617012776) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882133) (lf 1026937269984591944) (lf 66526426882133) (lf 66526426882133)) (node (lf 210015244632158) (lf 7969669054559328321544) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 11879456909) (lf 12482986042) (lf 11879456909) (lf 11879456909)) (node (lf 32439015923739) (lf 1080958476085837868) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709555343520) (lf 9372062998708729348180) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178801) (lf 7305577262904345001996) (lf 3178801) (lf 3178801))) (node (node (lf 18143888187405) (lf 126458870415456) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 8634085131775761973300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 1130496974085505032) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408231) (lf 7969885233938512265236) (lf 3408231) (lf 3408231))) (node (node (lf 1035923583015338118) (lf 8265060165114212745244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395977) (lf 1080992560946430006) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194289) (lf 1130512369261789222) (lf 16175194289) (lf 16175194289)) (node (lf 16644104312) (lf 6494019617145101828134) (lf 16644104312) (lf 16644104312))))) (node (node (node (node (lf 548875) (lf 116557292929078) (lf 7969885246033140170794) (lf 548875)) (node (lf 90067113590792198824411146) (lf 8855473069064303984668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 8634112156672061128762) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1130534360165761072) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 116559775957036) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 1144006672785293352) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107521051) (lf 8265096220299510841420) (lf 6107521051) (lf 6107521051)) (node (lf 3227913) (lf 6272640657369000624136) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 13690830920) (lf 12013756563) (lf 12013756563)) (node (lf 12953460897) (lf 1116991671687888948) (lf 12953460897) (lf 12953460897)) (node (lf 195719848296484) (lf 1035953265466703962) (lf 195719848296484) (lf 195719848296484)) (node (lf 3350935) (lf 7231844329804901122060) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808796176) (lf 6641584557038233780252) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663051) (lf 117653516124214) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 1130525561656688652) (lf 16175177933) (lf 16175177933)) (node (lf 3539315) (lf 7674728322658879438870) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1335443) (lf 1117009264881107028) (lf 8191291225207982391364) (lf 1335443)) (node (lf 1351106279510409228) (lf 8855211866882985787432) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311307415701) (lf 8486457142587358347328) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 5460866824533992112136) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 117659824472116) (lf 253969) (lf 253969)) (node (lf 837768498751226002) (lf 1026915279751790636) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825498701911) (lf 8265105231896812109908) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 7453277314084833198088) (lf 3227927) (lf 3227927))) (node (node (lf 954862087519248530) (lf 128656551526476) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1613893) (lf 7822338320538517733428) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 9150612004428334268512) (lf 16040911015) (lf 16040911015)) (node (lf 3162443) (lf 8781532961585907662860) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 954848888547098652) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 1035944469373550646) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 137999044345882) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3539327) (lf 747685501624156192) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221601413) (lf 112160655638556) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 1035920280117493800) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631495) (lf 8855446067257749012544) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130777) (lf 7305577260705321746440) (lf 16712130777) (lf 16712130777))) (node (node (lf 1140957193) (lf 15033172022) (lf 1140957193) (lf 1140957193)) (node (lf 8120623157) (lf 8265096202707324796972) (lf 8120623157) (lf 8120623157)) (node (lf 6510338129) (lf 8855446078252865290324) (lf 6510338129) (lf 6510338129)) (node (lf 3227943) (lf 7969930263337716285448) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 128657222615126) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276964839618) (lf 8855401024664405458996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16711999657) (lf 9372026979807314968678) (lf 16711999657) (lf 16711999657)) (node (lf 3277151) (lf 7453205263087864905748) (lf 3277151) (lf 3277151))) (node (node (lf 56628540203047) (lf 864776896402423836) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 131948912263222) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262788341934) (lf 1130525562998865952) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 13691347020) (lf 1071947978161569828) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 9740205152083120300038) (lf 11274879016) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 91882494649641645491191848) (lf 1053934678895558696) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53332287332425) (lf 117653784674376) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114718431) (lf 6272586614173472079880) (lf 17114718431) (lf 17114718431))) (node (node (lf 14026940553) (lf 128655343566906) (lf 14026940553) (lf 14026940553)) (node (lf 12550824107) (lf 8855446056262632734764) (lf 12550824107) (lf 12550824107)) (node (lf 7181492323) (lf 1053959967663145046) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 8191020978444014092300) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 139653010145376) (lf 86322065875085) (lf 86322065875085)) (node (lf 126458200121478) (lf 9150639001836842729524) (lf 126458200121478) (lf 126458200121478)) (node (lf 131407546245347) (lf 1130517864806744072) (lf 131407546245347) (lf 131407546245347)) (node (lf 3391851) (lf 8191327227616722354196) (lf 3391851) (lf 3391851))) (node (node (lf 22542605918217) (lf 954848888949997596) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 7822284280641524072506) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 1130525563401519142) (lf 132507057660081) (lf 132507057660081)) (node (lf 1116978478823964700) (lf 7674638259462424887334) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868683179196480) (lf 7305793455477668479024) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 9371999917527620468764) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916691) (lf 9371999934020294885434) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 1130517868967493702) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 125355869110316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855301943827497320592) (lf 9371999924124690235432) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 745549) (lf 1008918473160212556) (lf 745549) (lf 745549)) (node (lf 3178765) (lf 7453232278088559411208) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 15033172040) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033730115) (lf 7822284277342989189172) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1144039658134208602) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 765688905285795852) (lf 3178821) (lf 3178821))) (node (node (lf 106113677893777) (lf 8264898035527627112476) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291233317385855918090) (lf 128649974579254) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 1130488178931875862) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 7674755344256643710998) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 139646433181703) (lf 8191291226307494019142) (lf 1089541)) (node (lf 96768634470540) (lf 7084360464600666636328) (lf 96768634470540) (lf 96768634470540)) (node (lf 1098995421161226388) (lf 9371900858127027437632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800631) (lf 630578717038575624) (lf 8523800631) (lf 8523800631))) (node (node (lf 647175) (lf 126455917625396) (lf 647175) (lf 647175)) (node (lf 3557072917) (lf 8486340038001930223660) (lf 3557072917) (lf 3557072917)) (node (lf 69825364418639) (lf 8855401042256591503444) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 7305793433487435923464) (lf 3277083) (lf 3277083))) (node (node (lf 10256632915856606773254) (lf 14227816532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042054213) (lf 7896161325630509187124) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 9371981940512506298464) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 8191291194421656813580) (lf 3178833) (lf 3178833))) (node (node (lf 15235113123) (lf 1035913683047727132) (lf 15235113123) (lf 15235113123)) (node (lf 130305886871749) (lf 1144030862041055286) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 1130511268944838682) (lf 140203907735787) (lf 140203907735787)) (node (lf 11275395112) (lf 7305658338692754096160) (lf 11275395112) (lf 11275395112)))) (node (node (node (lf 319495) (lf 123155772080156) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 837761895707918376) (lf 11745452199) (lf 11745452199)) (node (lf 135804116066455) (lf 8634112159970596012096) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 5682272789415183171592) (lf 2056379) (lf 2056379))) (node (node (lf 2214731785) (lf 16107044918) (lf 2214731785) (lf 2214731785)) (node (lf 4362510377) (lf 9371900847131911159852) (lf 4362510377) (lf 4362510377)) (node (lf 12986944728738332016672) (lf 8634112170965712289876) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522857) (lf 5534689831825006821388) (lf 3522857) (lf 3522857))) (node (node (lf 85772310036618) (lf 15033172058) (lf 85772310036618) (lf 85772310036618)) (node (lf 1026937276964839556) (lf 1026919677798596660) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16712081577) (lf 9372063014101892137072) (lf 16712081577) (lf 16712081577)) (node (lf 3514795) (lf 972858889278357524) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952419553286) (lf 9371810766343270563868) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1035951066443415606) (lf 6375989323) (lf 6375989323)) (node (lf 202317723713616) (lf 138000520839204) (lf 202317723713616) (lf 202317723713616)) (node (lf 14362435670) (lf 891820483057057828) (lf 14362435670) (lf 14362435670)))) (node (node (node (lf 756683911430455428) (lf 11275026472) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 106114751783085) (lf 8412634124301227360296) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622509781) (lf 125351037190216) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 7305631303900850290696) (lf 3195139) (lf 3195139))) (node (node (lf 7674638256168252833928) (lf 12885491776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953542831) (lf 9371981911925203976236) (lf 12953542831) (lf 12953542831)) (node (lf 15369789603) (lf 8855446079352376918102) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 675616912335618060) (lf 3424565) (lf 3424565))) (node (node (lf 87971467575436) (lf 136354743648356) (lf 87971467575436) (lf 87971467575436)) (node (lf 40136939708425) (lf 102259413696566) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 1103463281961631756) (lf 131407411765419) (lf 131407411765419)) (node (lf 3244399) (lf 6272586621870053474326) (lf 3244399) (lf 3244399))) (node (node (lf 3288670245) (lf 8855392004271011168284) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461298454544) (lf 102260621770810) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 1130512369530224682) (lf 974899) (lf 974899)) (node (lf 1035920282600914984) (lf 7674728331454972461094) (lf 1035920282600914984) (lf 1035920282600914984))))) (node (node (node (node (lf 1335429) (lf 9328869448) (lf 7969885249331675054128) (lf 1335429)) (node (lf 8633913990596238000266) (lf 774711499716657192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 7822338327135587500096) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 1130517869235929162) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112710479093893) (lf 136350985551916) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 810742495758942252) (lf 3691421747) (lf 3691421747)) (node (lf 794653) (lf 8486511192379956658252) (lf 794653) (lf 794653)) (node (lf 3162383) (lf 8781397851398063046664) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670547) (lf 16107044936) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161584323) (lf 918833285130944564) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1144040757645852762) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 7674593209172499939340) (lf 3162439) (lf 3162439))) (node (node (lf 105563922071696) (lf 8855211860285916020764) (lf 105563922071696) (lf 105563922071696)) (node (lf 112163810721930) (lf 1008918473160097846) (lf 112163810721930) (lf 112163810721930)) (node (lf 69826572574827) (lf 1130500273559961622) (lf 69826572574827) (lf 69826572574827)) (node (lf 3219847) (lf 7231844337501482516506) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 1117021359777448042) (lf 8191291228506517274698) (lf 4630585349)) (node (lf 129754184654988) (lf 9150395800859894513704) (lf 129754184654988) (lf 129754184654988)) (node (lf 48934106488855) (lf 1026926274868363328) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 7231754255613330292744) (lf 17114800375) (lf 17114800375))) (node (node (lf 81605370723245044590002182) (lf 139650057355316) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 134152566751380) (lf 918828887084433452) (lf 134152566751380) (lf 134152566751380)) (node (lf 105785658223678075989245982) (lf 1035944469373599828) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244321) (lf 8191237149027105013768) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546408279781031942) (lf 128657088397396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97926681079912863791333380) (lf 8486457135990288580660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 9150666047623862812768) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 693635708891643924) (lf 3391829) (lf 3391829))) (node (node (lf 55528357437477) (lf 7084387479601361141788) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306155323533) (lf 1035945568885194806) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485287) (lf 1130525562596212762) (lf 140203773485287) (lf 140203773485287)) (node (lf 12080734260) (lf 7969876233336327274528) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 1368199) (lf 131951865233436) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 864783492264230952) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 1008918473160097864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 6272568599774962565128) (lf 2089087) (lf 2089087))) (node (node (lf 5436088337) (lf 12482838586) (lf 5436088337) (lf 5436088337)) (node (lf 1405158271735988264) (lf 1008900880974168108) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 123709622460577) (lf 9150639019429028773972) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 16107044954) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 1116991671688183860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355549855912) (lf 1130488177992351752) (lf 136355549855912) (lf 136355549855912)) (node (lf 3457381) (lf 7674728321559367811092) (lf 3457381) (lf 3457381))) (node (node (lf 783718705347707014) (lf 1008892084880998428) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7449862223) (lf 1144037459110920246) (lf 7449862223) (lf 7449862223)) (node (lf 16175194349) (lf 138004682096676) (lf 16175194349) (lf 16175194349)) (node (lf 15033524320) (lf 972886377069330468) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 106507) (lf 128654135607336) (lf 106507) (lf 106507)) (node (lf 106114751766697) (lf 954855486019764264) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159866687700) (lf 136347495645256) (lf 123159866687700) (lf 123159866687700)) (node (lf 3318163) (lf 792708304429416456) (lf 3318163) (lf 3318163))) (node (node (lf 5570256915) (lf 12885639232) (lf 5570256915) (lf 5570256915)) (node (lf 12886425774) (lf 9372026947921477763116) (lf 12886425774) (lf 12886425774)) (node (lf 15772442819) (lf 8855473100950141190230) (lf 15772442819) (lf 15772442819)) (node (lf 3178809) (lf 693631310845132812) (lf 3178809) (lf 3178809))) (node (node (lf 2214846487) (lf 139653412798566) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852101) (lf 954868679756480566) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 1130491476795719692) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375473) (lf 7305631311597431685142) (lf 3375473) (lf 3375473))) (node (node (lf 10920688686960707141640) (lf 1053928081825939484) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 132506252353681) (lf 8855392020763685584954) (lf 132506252353681) (lf 132506252353681)) (node (lf 1666396739890462770) (lf 1130525563669954602) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94567060422700) (lf 7969885243834116915238) (lf 94567060422700) (lf 94567060422700)))))))
set_option maxRecDepth 524288 in
private def p30056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44766d981831b394366043817121b1446e02a82b705be04dc37f86ad8f3a1ab288cc055007a035c376c067017e1bb434551178cae194c18883008d6f1de435b511583ee07ec6b450c98cae194c07290c8a227195c329820b14ba16a452c51118caa194c5168a330b5228aa887c25d21bd1e163c28662931f096418340b58cae194c05a8a9d1c1d02d605a865904c6263c11c50fd88b2050a4c7c65704b219544c780870442009487e80caa21b091402b86570ca6442e8708309060144260f481dea20f0974183419183221b2a882c183026d440e0b68ab4a20300ec0334df1861609b26efc79d0d9501ce02d8072931f02d432c898f1b2b022c11e498f816a19644c7823c9b231e7c35a498f816a43fc12986570caa194c110801f005e06bc6f883032182377c05a90ff2196185c301827f057607b46c88dd11b8205dc0b1898f056e04ac6ca50ff8cb208fa87ec0b50cb2195c32980c506060a1411f80b50cae194c0628303050a43ee0728310816b43ac70088012196383c05a82251bbd43e63ce871ea1e702fc35a879f0d41432e32b865304a60c3c1814dab8cae194c8654ab58cae056604481589003195c32990e306011ffe08081408d631ac43bc86d08ffb04dc033867d8d5a06463ce868a816b195c3298307016a09741298df103e2383a05ac6570ca60c0418490eb1c02195c6d58ab50caa2b9410687ff10021ff405a80830ca6437c06282531c1e19f40c88e291ba2419c71690d721f243826d5d0eb1b563802877c7a50f1143ae32b86550233022c08c4daba1de0c2405a8653010636ac71690df018a031c120825d04a637c4707805721e536ae04190ef061236ac05a86570ca643ac18350f981a603646c88d7521ef011c03a50eba1ae1954063824104ba094c15f8df11c1e370402b90e1092219f406990eb1c4943d61da83a0a1d70e8471483b51b2136ae87790eb1c5a36ac02a80b50ca60c2486f80c5018e090412982591c1e380404190f3832219f46e890671c5143c604683a4a1d736ac02a86570ca6435c8758085092237048778309060e022432b8159016a031412082531c1e06448708dd101a605b46c850ef8cae194c18050ed8cfe1b4a875c6570caa3894046848b1b8243a60ae80310749439e0cd84e4a1cb1e9c3b7c7a10edd438e54e8310a18f195c3298a9d84a60c1a4cdc6d3017e19fc35342bf8cae438a08cc259043902d632b8653016a266c18340b5816a37040c18dab00ba431c44b8141030636ac32b86170c0604046ef82bf03822a8c0a78a9c816b43946e880b5015e431c44b8657011205640ae816b02be05b407c8d951b22010404986990d3619e433d86e90d56439c6ef81c10231439e8728dd1017202bc32b865313360c0c184830f04da383a872c65702fa05fc6e08dab0112438a866c1ad03a1266e32b8653018e0974129825921ca37c47078e011c5a06b42638301017202d4057830921ce09b46e086e702fa19d46e886d90336083c0a781491335431e32b865306020c2486890d3219a07a486f80c70482097412982591be2383c7008057035a020c86380af04da1b9c33a86d9041e439471684c721ce37040a7817d029237440cd899aa1cf195c0ac815d033604246e8817f1b55439632b8187030a36ac6e090e382120572863c1e90612194c0c88dd10cfa38a48338e2d21ae438406c8d75218e01d2870c26d21b702fc37386ed8f3a1a7a33ec65501c209b437386750d3e02fc1e683cf21a9064632b865301ba09b437386ed0cea19f434f86c1017e435c71684c7099a06440af90db02b2370286fc65721bb194c18350db82be05840b18d951b22436602680a4a1af19541ed83d721ab38748478e24a1a7195c32980c9060d433686890d31aea433443250d3a18e01da868c6570ca6433e0628306a19b07ec6ef5097a12e198a03cc05b00f11e163d585d90d0f1a1c3c250cb818a03b4864c3110605431e32c86130c06012c28a50c581c601d282cc62b0cc641643265069809641a2861c3e10785430632b90bf8112057285ec62508f219420d9c1b10366187a85dc6250cb942e604d83caa16f18b432650b58c56199237ac7a10de942ce31c835b088542c6310841308f2049c21946fd8f4a1bf2857c6210ca11e363c685fea15b0ff42f950ab81e20a42854c19b09cd1bde3cc86f6a14f0a3c13e80caa14b177c32e50a3805e00c428150a1813606640bb509f832e026c0bb509d8c26181432e509b84b20862339c33d002e1c5c3ce8672a133198484bc5d70f471e8c3d2877ea12b00740188350a127114c2278112a1230c8c1cf508f811a0c8c1d2508d8c4e0aea845c27121131b2c843c79d0dcd0bd632b82f4a10b194c32e507b898641ec22e50838ef21ac2840c06106da41fe29485310c3d41f615282baa0f7130c32384c686d701841b5507981d6068283bc0eb20eb016c03a506d8ca6419c83650738c4218fc32844dd89ba101a838c5610ab61904328506f8e3e1e7439b439f811a0e7a836cd6d092235ca831c08d063a418a835c06106360db2834c05b01de01da833c4dd098d419602d80ef00e9418e1d8839e8c0f187430382baa0c306bc10c505f8f2a41763d0875aa0b7165c32e50598f26415e3d287a2a0ab09a42ee505385460ba2828c1af04ae079a827c46907ce412a826c3e907da3292825c35b070d) (ReplayFast.packedGroup 6 0x62e1128655211e376a0a4c989016a0afc12381e9221e1964309860b0a8605240c58459044a12d440385f321ea169c2b28dda8b4f453c89e86551a3216bc3bb867b0d9e26046d8848f1bd112d61128083227a091c0f486550ca61754609826904d6082c62b8d4b1a3226742d38ab7017e053c25a8dbf158b419c1884ab7a27a1a8c507c67b0d9e26046e9499d810644f46f58e171b7a26041ee914d0d9d201e32b86551c16351a22cc6590292082411c84589007167c68f46519bd235b44c080d9211511660c581490106443c30586130a86262415f81e9016a196432b86550ca62b8c55b8af115ee19442b285ad0be603a487a8de91b76053c0a6910d133a037406c8df520da372a0c5c1490106443c89e860b0c26150c4c480b5057e091c0f486590cae43fc22c8177100e283c11380d315c62adc328899d0be605344018db11b5a2bb40c5910c941f020c6c18d7d1afe260406e817d1335200e32b865510062b8c55b8af10ca226742b283f9029a0e846dd48078caa194c1e983df07ba453c6c48e171c3602341d08227098e0fe43284459857e02d4329880708b20f4c1ef83dd1c2e419c70d48079312017432986150c16033407080d901a636346ac90671bea01d483c801d09be43f222cd0d121fe0524887860b0c26150c4c482bf03d202d432c84590be636a432882271b1235f46c685d506f6283c6fa8d588ca319543298af115ee167c4034459a27a262412386530c2a182c30190672292089c5718af7158a452c328845915ea2b74259846d1c5545260418d831afa363c8a48980a297262402e84df03421ffc0bc4aff82fa058c05f809514231a7c3ce86968293452c02e86570caa05240458259043a088487f801f21890526887913d0c16184c2a18989016a0afc12381e90cb2448c6f08db31bee0f7457f80ef1bea052411c8dd50352074c36586750dce28346c280d3045609c2506c087008e02920a4c24703d2196432a8653047237540d481d30d9e19ec3518c13029228342cf8a10829305240a680bf04d62b8a609c6570caa194c609859f181d283e32b8d1b182205345074df580ba01d4644c047009205e257fc0b51bee443c30586130a86017415f86590be637ec2ea8c8921be0dcc0628aff1be9453e1ec83dd1c29453633d814f228d1a0e39480bf0d061aa2870c6cb0da619d433f868b0e4e43828a5d10f040d452636781850cf6451e35180bea1c3438403551458f221c8a8a1c6d30ea21c9a6d4c083227a182c3098543048e19642f98da92286260436586cf0cea19ec37386a3228a175470b8dbd1c4e0f740c280bea28b195c32a8d471822082c13851438106091c32b86551bd636c46f783d30baa06146a38c11017e082c35386ef04e144f602b80591bcd36a604182470cae19546d483d30baa351c68d8c11041609c437386750d3e1b2c05f8981029e36c26d4c6531bd6385c4c083dd0da619fc39383650876132a4c0c1ad03a50afe8878981057e03346d4805d21ee081a87ac0870caa43d26d4c2bf015e260405a910f1bc6093402b81e91b3e451c6f981ad227a35a406b8dc722060b1c6da81d101fa36a4368513d93020afc066805b21ed382e1058c109c070c642208366857f2604043910f1bc602d48a291471be6437c06482bf1c06450a15fc1ad15f2093402b81e90caa26246da82bf03a6145c28f8e05211e44f470380bf0aca1a8433c873112f63834248839906260db24bdc6531c150afe4c48db515f2093402b86530d9e1b4c33d867f0d461c9c05f82bf030a371c706906712f638228a3c0870cae195412c8221003e00948648075040d451632b86550102020c6da8df3218209640178220a287367c57c824d00ae07a405f86a30cf61b3c16380570cae19540e890cd034e37cc8a0c2590441380e04382bf223e2b1e8818dc6930302d457c910f1bc6093402b81e90cae194c87f8d8721d601fc6f98301158e380c05f8307018e0afc6e389811b3e447c0c38ab51c1a44fe0cd84c6930306b412680570ca6262489e8db51c0a061428f8e0d03a6419c4c08e08857f05f40bf8db5057e367a89ec653131236d40c28e0d1c17114c2654e03835a01fc126805703d2195435086a30cf219ec36d86cf03a6147c702908f1c0e159410882291bad2b1e86990d121fe43ac6f98d87221e378c05a80d5019e38246b48e0b1b0e375c1148ac71c0a147c44c4ac79b0e196432a908f20d6381c70183c90aca0eb45634e0b8cb21954309860b0a861534847840507922bfe025807495f319541ec83dd15e7381c8478e049313022415f49818da619fc393897b87a6015c32984c70996136c21d84531c1638141bc851f06c9201e32a865315e62bfc57c48058baa25ec4c485a91301200e32a8653100e20142d4880295ff16a457f513b809241da004c083044e034c00451398ca60f4c1ef8dfb20ce37fa89bc0f901fa43046d9513580aa03640fe80bf0d3e1a8c33a867b0d161abc899c067000604da898c09304da44be34c912d8f3e1ba2895c08d0195449689280bea25322042cf8884a24f1abc3c886a2a24b1a946d4d083026d1bbe33f86ee9b2f36a46df81871b2d36a60c181851b51438600383608013091c32a826d21c21b9c004805500b219d46ce8da30db2423c10885651b49448e04080831b65448607080d91add447e6da81831b3d)) (q (ReplayFast.packedGroup 6 0x9bc88e9139226a01d46b3426f80ae091c32b8653219a1b2c33a86e710660384069874d0a3e2f945bc859f041609ba135c1490cae194c180830921a2434c02b8459071602d415f824703d2369425a82c7035a074436586750dce09ac419c2470cae194c13682730416167c5bd47058f4a1c123adc31d0795116632b86530602052422c875b05ce36723adc4590716443c05a86550c26182c25a908f0a861d6c1738de08eb7195484790df04b220cc6fb44b585ce37e222cc38b0292443c32a84591b4a37a416388d488b3443c0a4911721be031c1048309016a0afc32a83a50062430422c860b0c2619548478543041207a432c8653096a17cc1f090f520ce365c3ad899d0e9a386c1ef8008933b1954419c51f058e2f8a3adc2091b4635ec1ee8008896b091c0f486550eb6368c28f8d47096a2ada3adc2c70eb51d3632a808d211e0e846c483b51c2d1b6e36d912d04e10e2e3a680b502920afc86f8259106636741c582251b310e2e2b28085048e07a41c58ab69067052488b90df04b2195c32983010e9a0afc05a86590caa20cc0c18187058e267488e8d970aca419c2f98dbd0baa2f9a4cec6550ca62ad40cd84c71bfe159446a48338292445c86f82590cae194c180830903121d3402b80b507b20e3c04282bf048e07a432a82c7226a20cc6b38565001243345e68d590d9e440c33d8d5f0d46108489080be9067445c86f82590cae194c180830921a2434c1ec81e90cb2195411c90f7227620cc2b28009156620f61128d80906744dc6ea911b1b251d6e32a865317d22f9c2d18be28e9b02d415f910f05ce37842b284588a37194c0c181871b6237bc89f8ab488b3378432c86550472374c112889a85cf096486f4149a21e195c32a8af10291062e6f4851f1c2905260a48989016a0afc12381e9221e196432a912303160b9c28c84591bd20234847913d1bce0f74344851b0b3a16a43a685f321ea418c6c183a11bca089c02283a704e244bc04b46998f3e1a623a6c6570ca634a460c820b029e19e686d82708a37443c15f8689016a19e428d468981c2034c6f590f51b05146e05a910f057e091c0f4868904e21b9c33a851a8d1308946e946798caa194c2ea85a31bd643d487f8d83044e2bea22cc0b5221e26240a482e70a32062c89182bf03d2195433c908f08b208946ed4679816a147c0d682bf048e07a432b86531c2a19e434482110db219d43738301061209bc13685d501a6385c87a8d888d1302d428f82bf03d2195c32985ab0b3a16a43a690f521fe36245758ab901a61a223a6c2bf03d2196432b86530be6385c6948c1901c21a260a7910c8cf302d428f82bf044a376228cc6551b6236ec28f908f1b710b9e0c589892246052415f910f016a15941738db10a3208946d74519931206b412381e90cae195432982110db219d43738301061209bc13685a301b22bec4ce8d5e85cf02d40c58149057e443c17389892246159433c8def12f6379c28c8565091e196432a8689044a20f233cc3d90a2e017412386550ca618543018185092234942d18d210aa6344463d86791bce41ac1b78de5089a0cdc62b46798caa31ec419831906b60e6439886790d421d3405f84b9019a037406c84cd1b8635946fa90788a371b6410881ab1ba50b9e05a818b0aca26248918149057e146c173838b044a123c344c6550ca634942d18d210aae154c6918d110a1242d4342d0570eb1147670b897b1c4d10868368d60871706b42b2824703d2196432b86550ca6084436c86750dce0c04184826f0b4608e457d43898bfe43bc3ac42e7829202d428f851b0a3a062c2b283d91312448c15f824703d2196432b86550ca606142488d25180e168c1738d210be6155c2a983e11a46344463d8af501b220f432a86150c06089428487590eb61a2434287890e5617fc1c4838b08420cbc2308c578862330257ac057017e1a7c35186750cf61b9c367827305a643320c5c9892246052405a82bf048e07a488786570caa194c6f08db300ae147c6fb908f12f6315c6fc8dff07b2061424880bf0d3e19d43738301061209cc2d1859d1a4905264c480b5057e091c0f4910f0caa0524847897b03162bd46f08dff1b6637e41ef86b5810a315c02b897b1bfe195c32981850d6a442a62bc05d019a03640698d6721ee361235ac97b1bfe12440c2808500ae26241118151017e033406c80d31ace36146fa8a0c82a3088c04280570cae194c35086a30cf219ec35a87310d9e074c008801521a20c1c0a88393018e057c1d380910156361257ac6570caa2bc60458259043a081c4ced0ff00ba011c862418b829225ec4c480b5057e091c0f4910f031611642b28ab71b6226746f74ab78106015c0d6898104221b34507c79f0db5267605a910f03d20afc0a4818b08b2159410486590caa124441ec23915c9169e1678bcc88b3020c4bd8655211e262402e8dbb1bd2388c0c283df221a0334135c0d901a635b487b8d8a8317020c4bd8655211e262412381e9044a062c13584591b7637a4711818500ae26041ef899a88b319542b28ddd0b4e015c22c88328b4f07a41ec8ddd0106283c2d3483b83360c422d3c6a3017e06146d7418b92f6262412381e903160f642b285af0eee19ec36785a71bde201e02b89808b4f07a432a88070a9a20ec2d38d18900f195441e8d210b4f260422cc4911b61) (ReplayFast.packedGroup 6 0x14c6bd80b507ba2a546f7818b0e461e4435180bf02fa052c8658dcb0d2f094c6e6414b9af602d41ee8081152a37bc0298af503161c8c3c886a3017e052c0a7817d0e3e1e7434b81470ca6195432b838f181e35f40478039012a0e446d389c520ce05da0c5c3dd06b2194c265843b098e014c54c8313063237d40c58ded06c937d632a90f09bdf0904125824d1bc237ac04580f51833434c0654a9987ba194c265843b098e014c1af836706fa147c60c4a959af602d41ee8af50ca6131c26684cb08760204029837b152a0e7454c851f1bde092c86580bf02fa370a54cc05315ea194c265843b098e13341ac8d7b016a0dec54a839d07ba182c309854301020d94609871f029e05343ce80bf0d762a626f7c3590caa195c0c5851f011a0e946f0803318ad304e1ee8c13182f0d9483783f6873b0f741ac86550d3e1a8c3ce87910e6e1c8c1f8835f06ca0e9c189839d03152a561bd83591af602d41ee860b0c26150c57a8653098e1334265843b0102014c18c835f0e3e1c8c3ce87910d761cdc35183f707e20e4454a814f029a02fc54cc241049a385254ac5d30ca6195432b8c170b463042549ca93152a16a454c4dd18d461e44391869f0f3a1cdc1bd80530ca60c646ee835f0a3e10ec6f184c50baa373a60ac51f182a378a608c657182630426e3c247049a378a6c6c05f04a2032a6bfc6531b1a419c6bf4c0f86b2184c30586530caa195c6bd85431b8e419c6e58dd11b8615946074dc79c3e38a42b28da69b8b194c6e390671c1135f63298def20ce37146be8d7e9bdf36346be8dfa9af7194c32a8d7a9b4f0d64309860b0caa195c7058dea8ffb097c3fe451d8a3a369a6f6c37d06f6388426c8e1e9b9f13341fb4d7b84aa35ea6c7c0530ca6379c4bd8d9b099603f421d8138983337b426c8dea95eb184c30586550cae2acc2458e2d1bea423c70d8dff1832363c0be814f1b9e432c706910f00122bd46f785430a3e29626c7ce2d0ca6195c6c791071bdd363e12583dd0102014c0d690c70a3e38744cd4c19819e036c6c74c158ca6196432a865707c217542f98c190b5230526ffc48b05ce37fa70ec1f31c19382e2a18c0f8a3e303a6bec24f1af9373670590cb1b99385632986570606432c184818f1b85382e046865501ea37666ec83a49c0300e404b4dc981ae03646e48dca9bef07cc33a4df58916123c7114ddd879a014c18c8ddc9bcb014c6eec37b06c1361e06c80cf1b0d376e39b83f287fb19541fe4dc9a196381a1fec08d074a009c1fe421d8caa195c0458221004a08721fec655011a0ff41d0421d8cb2195432b808b043a37240654dd9804e032a6e9c22508410ff61fe80ca9b9303a411f4daf8cae022c32a825b044200cc1d24d8f9b1e43d4713474d9c3a37246d183d302c61d32354c6a9017d36ae33d83d91c0136a632a90d49b4b014c09c4b7985762de46e04da3a29e38741ea8e249b431a7c05f4d9da24636cc0d6899b9336074a6ccd08904e51e2e3d0878b0bfd365e02981ef007a019a6c5c38b0dd5362606b81f3048a1b4a6c2c4d307ed1ff629785d08da7014c6c287510da6074400880050ff9361602986930d6644ca6c1c3df21ad1c663c887189b031c3c3944d7d810e195432b8231043935ee2f385cc9423284405f470781161c1a6b6c459031d35861c5869a841f020c1074d4ba182040c0bd4c57849e0882383c6550cae315a36fc7a10e0d1a7636f87510d39351e8658db498af06bc12b82208c0709440ef42bb8caa235430186170576315c32a82cd11711e5e3cc87968d4f1a9c05f4d1fa19643fa62bc655146621fa57dc7490eae1eb239fc7a10e7d1b6636c908704d92ae631a84af0cc928be04486550cae28ba519c6530cae28c64c68306945f087c516c02f2181287628d83109433011c0719074931b098412980088fe7098418347f185460baa28dc0e521b1108687582630c06185c309860b0ca6196432a865715722acc05a910f048e2bec5198a1d144e28b43f987f12222146c2cf85ad0a8628c4517908f0be626342108b79107a286c16782bd143110860a7867901b203742104b799b6615946dd498da1a6180c30a8b7900ee007402480470096430421b81791446128c4c64afba21e2bea5bdc07716f303ac6d54afb83e207dc6e94af583e237ba578c6530caa17442a685cc9573098c0048ab384c2437a506c04900f126760718a0c907b040c86048339b9605fc6d246cf9b8a05f40bf8db313123672347c79d0db112d625a883d1b0919ee32a8df9211e37da33ac057048e02fc351867b0d9e1a7c33a86e70cae19543298981221a145c8898301152e0c242d182728d13022c12c86570caa0874111910c8cff1e44367451b8caa194c5199111145a152c2cf8a2e896b08ac1138dd488b31afc1c5c7910d1d0afe02b81f3220109ae32a83d907ba37a48478de68293015405f9127027d002688780b503d20afc0a4838b04d637a432a908f1bce0f746cd80550d12091c32b8653222e0c0486f830904b2146c6f080090106360c05f90f50d3e37ac33a85d504df1b9c139426b88b2052405a82bf048e07a488786570caa194c309860b00ae434c88b830121a2437c063825904d6423c1d28543004200c4189831d218209bc6d18da11b3a0f7428f89810da619fc393836106ee01d46ae426fa2460c2412381e9058e))) (q (q (ReplayFast.packedGroup 6 0xf0a341c4df080d19ee26d81a086e301841b845c783e6171a328c0f30809171e06c86d28b5707c42d545ad858e1b4a2d5c1f51d5d146628c80651aba0b1c6b24519808e12d68698b7a87fb1c3c39a42e78112057215fc031003a0d5215dc6550cae315a135c0ed00e508760259064817f1a9405f415d81ea032a04bca11012d01de102807680fb012c102807c80eb032c00d807480cb194c32b91070caa195c0ae808d21d201943298657043a263c6d9421da18e01946da8db103e619540ae908f1b720e3c13580bb015e02e415d80530c26182c55980b50012150c28c91131456260487f90e121ea0dec6de415d8caa195c10e808902ba00bc8a0821d1312431c15d8ab3016a1a0c15f910321fe12d421042bf84d60aec3678565106508763298657131e194c32b821c84d709ac15f910f07f90afe06b80db057e1a5c17343fd84d6023432a865721d209ac8638655211e019402986130c1636c46dc8db503e609142e380b50012150c1ee851f1b3a1fd4344426b8ca6195c883826b057e431c17342bf81b2035c0328d471b5909ae329865704d60904183426b8caa195c1fe808902ba00bc8a082bf218e0aec02980630ca6195c55980b500121a0c1ee83d904d616ac2d085ad0cf607cc52e820b0ca10afe86f8259057e020c0428df8857f0aec86383fd21be09641308683016a263402980bf0d3e1e7434582bf0aca37dc6f443fda18e01946da8dbb1b621b2c1eb83d9079a36fc1fe8dbc8d9707cc0328dbb010a194c32b8689043b1fcc10e46b580a602fc029869f0f3a1a2c88480668d4317541f945c78caa423c03280530ca636bc6fa8031063a43046db8db51b7236c48918db3007e0ddc06c81f300d61a2c3ce869f0d9602fc4c083cf0a2e36f42f285c68d07381c6f985651c1d0e76074817a86b3136c22e42e781ae03645638d86857f195c044815d020637cc6c982bf1bc108760328b7882a343e4345414b80a602143418ddc80cb19540a58151019a036406d90c71b0e382404390f51b920b9c05a8009043a37cc2b2806515110b9e1308c1880cb019463d41518296431c0a880bd156602d4887800906b20e741ee826b043a36ac0f982e6873b05446c1839d0caa38a471383dd07b21c7c8478e1e86b32be47074151a18e052c3508ab3016a443c004872902a207f4173c05300c6184c30586530caa195c52b8a8f151216a410585650b3e2a1c328908f0a8505468638ab3221e1ca400480b50d420e740a58081028e014c309860b0ca61954173821d1bc207cc5478a890b52167c543854306b219ec35a911d017e054433c42e785ce37ea398c0f301951a861ce90c7029619547048ab31c1e443c0048de30e621a8410e8df30aca07d4544421d84b20872398d10f1bc6002470786130c160d6428f8543150e07bc6eb439d873a0f3c1e983cd156636a2350c65515e50e761f090c70296196455985f3016a00243a687fd218e2acc88780b500120e7439483e10cb217cc040814700a61a8405f8185223e25ec70646a18ca6195c350879f0e6229644c78df294b319548478e07029602042b283971a420fa463d48038a421e2c3b347fd87c2431c0a586130c16194c32c865506b21ff42f9910f016a150c5498a591bc6147c4018d189527175452c47fd86f6431c0a587fd04c22bc453581fd03ea378a3fec6530caa1ff252cc6530caa34a469085a91a351d362ea81fd15151ca66e380b48e470924866471f8ca6131c0a581471b46385c87a906320ce13640bb8e110e9a38641c189dc8d5f03d433a46a38f3e1cc233ac08b049e032a1d0c08d07410a2614480ca8a3b03c40d0414b95ea052c06680d701b2033c06d8dc51afe094c0438c188297443c0a543a5829a1ed20a5c3a502962bd432984a90d46431c28e9067222d14762cd8009010219546f58e091c2e14740f9908f0306387c1ec86750d1237ea351cab301690ff605a865304c2195c5628302874b443c1f0814b15ea194c26384cd099610ec32c8657156602d41e990c70be6371c004839d12f6112486f8259074a17541fe8183029e366c0f98a5a87fb17541e9808100a602fc34f86a30f3a1e4439b86af07ee363c1c281f30cea37f21d2c081028e378c88f8d9f01fa0b1c0a4439d87c219642f986130c16194c32a8de71c0a150c0f985d515250d8e05f91270271052e887814a831702fc34f86a30f3a1e44345872300d2001c1af414b873a052c1ac8af50102014c309860b0ca6195c1b180b50a860f740c58dc70e461e4435180bf02fa053c6e28009074a419c6e1851f03e629621d2c60b06b2184c2a186591bd617cc28f8c1086c70e740a58af50ca6131c32a8a99152a0f541b183771bda02341d28261063a17341fe8e1286c7052c1ce8af50ca6132c21d82611532014c32986550cae17342e885d30a2e17946f58e090e3e0c0c0f9836306121ca254cc6530caa09042e685e51bd609147044a95873a052c57a8653099610ec02986550cae098418185cd0ba20c242e985170bca1c7c6f58e0906ce07cc394c72904e61c3c378471f86260c646fa8e1e873b443c1bd83cf02962bd432984c7099a132c21d808100a61c7c05a8dc7152a053c05f8dd107392a5630583590c26150c60a8c128e3f0dec02982610e3d052e0a5825121bd1c7e1e786530caa17342e885d30a2e305a0a5caf50102) (ReplayFast.packedGroup 6 0x13ac284508b8ea61d62099c10302b504be099801d025d421e2cf8662a0fb0964182506f8b0a1972836c32306d9419e21890618c1e42ba1abc5070eba1dc21a7c34f00420d5a828c0e90151407e30d85149e6b190c8574f27854a0bd2716c6550cb938ae15282bc9c53104c2194e2786921452712c6270cb915ae2cf856a9c4713cc2bd4e21851a0c4270fc25906051c7e311871e9c3b049421b428989ee13d401a427984f20a222dece1909c90ffe2de80cb1c320ffc2724e1b8b7a032a70cc1990195385e09382bc9c2b194c3524e138ae21972708c2870621383e311865c9c1b02140418e049c17049c1604e098f2e1dc2703c3ff01953816276856c9c07049c2194e018b1619726ffc25905e60c1a6fec0570e4e45148769147001a074a6fdc08507b21d5a35ec08701ca032a049c18f0d7a024a6fcc04f014d1d6e1d0875b21e137de06d80cf01b23c9a0a8c36102a201aa6fac4f90af537ce01f837706c237be0a880689bdb37b480f8383202d37b61bb837d203537ae12a85e90b9537a608481409bcf165c1e44de5818a359427c85cc8db7179c14b407d81da01f2365c10302d6056a34ec249035a1a72355c5870d55180611281ab0db514ee300865c8a03140436545358a6a14ec30f4de388a6050a6f0c327064a187a6edc0ed0f3d359e6b382e89baf07d43914dd1882610c260bc235182d373618782fe9b970f4c79a4dc98bda19726e3c03907020ebc0348d61012916062c485809b8b006c0394dc380b6094c03a4dbf805205026dec253019536de00d90749b6b09542f382949b5b0c6c6d5c52d06d936a607a85f1080917be2f7865c9b4f0174065415d84a605726d2cd9d0151368e0968133020a42326d0c5cf0b9a13e42c04d9f8876050a6cec58f0cb9366e08081429b27145c1b646bd8d321af26c7caf106a936260a0801d20e9361e01c81630da5361618d836a8d5713cc2c0469b8d561a6a60acc150e45360e38186d09aff19bc6b24a95858e2a526bec2a105d135ee2e9855a9aeb0d542c983c69ae7114c1b545eb8bd619726b8c31b08920daa6b7c03306a535b61c2806e9ad7188432e4d698eae376a6b3c70d0bfd359613085ce9ac710ec2614d5f98ae0bfa6aec31b06e1356e33784ca9ab305d40524d47871601aa62bc2610ce1306618a8360982f0efc0544c158da21c0c16f46db84861b6c1084c138cde09841824c11858e1c8c3588a94981f1ab454a4b7b85ca0c2417f4b79871601ba57fc17d02c200ec369499b81d20ef405446d9844e090c041899b000a1b6234ec0930d3a084257cc083044a06ac36c4af581261a6c579c38b00cd2bc6190831f0c3d19f6033867d15292b1e17f830104c22b1632384c10ce12ade07984028d3f013434f4ab3a2860d8235ac05f0d691b6612186d8933701fc898409780fe025a3d2c05713351e860688afe8f3f012483a414b87aa052a3cec05921c11e660bf91188f230f446c2478f87ae380a03bc06100ed1e36030815c8f1305fc6d2478782fe36223bec3cf1bc91dee03f8e008ef3092455b4775818a4322035c05300d5019e029806680db014c036406980a601a2037c05300dd074602b81d08423020c10841538102054a1b0c05906c1024e03f8092872b02141ca435f80b20d7a1b3c05906cd0d9602c836483ab015c0ea41d980ae07620e9c05703a5075e02b81d6827f015409f413980aa04e209dc055027504f602a813c826f015409b4393810a0e4a1cbc085072d025603f80948427020c1094399810a0e623b9c7990f191da63cc87688e8f1e643a3475d8f321d72370c7a10dc11c063c887008d571e4435547578f3a3682397c79d0ee91c563ce872e8e1b1c5438646fb8e2a1bea372c7150dc91b5e38a86d68eab1d5c3aa47498eae1d223a1c7570e851cb63ab872c8edb1e1c3b9476b8f0e1daa3afc7870ebd1a063d286808ecb1e943b647538f4a1d92387c70f0ef91d4638787528e7b1c3c39e471d8e1e1c723a7c7510ef51b1e3a886c68e971de43a747038ef21c0a360c7790d8119de3cf86768bff1e3c2ff46818f1217fa253c74b094d005e34080168cef19dc00b46d381ae014c3694a9985f20882391c0570e452a5607e805522092a4e071804700e5180e02f8602951f190c85e4a898116426a26ec0f309b902b604380ac8153021c05441df80be077a1d1c08d074515f632a857c83cf017c0f341e380be078a0f0c05f03c1079602f81e48443022c11042198116086210dc08b04352a1e0459060843f022c10f46718ca619c2219c6250865160632a858086db01841b6414580ba051203dc05b00f5029e04380a6814b021c05240ab810e02aa0a1c05d0285145631185148873189421c44358c4a10d2218c625086110de31284368aff19542bf45838caa160a2bdc6550af50af631382bc8583189c16041578112055a0adc08902b50dbe030836e8577022c15d4a5d8c4e41f252cc32306d5295e02590769423017c828406580ca35d24c7c0651ae526360328d70931301946b7498180ca35aa4bdc0651ad120ce0328d668fff01946b247fd80ca358a3fac0651ab51d360328d588e6b01946af469f82e21a7a394c26101951b6636c82108e3f164c32e46d39ada019a367c05d0ffd1b2e27f80348d4b162432e469f81ca021c053905b0149050602e81408d2f165c11c46898b2e)) (q (ReplayFast.packedGroup 6 0x472628f85430fc9471e1318310a38b11f485751c38b3e17628e0c1bf213546fe12881e48317062c000800f1bdd46f616391b4a3773ce42be51b981b205428dbc315007e07d4163806d0d1643e46ef8361017a075a3cec25b0aee172a0a8c1510f3946d60d481ed03a146ce33784c6a36346b424a91af894224a28d6c937093221428d5c8f705b222a28d4c33b066e299257ac03915e9469e28791a58fae17623f4c7e920b21f9a8d1c61f15e2468627e8034a33f236c45f82cf1315024e05c80b102c608a40218092a33b0bd41834af5819e2bd28cdc111217d4666075807a8af7035c03344ff8b1213fc1cd857a8c1b0a448bd82988c0b183430286130c3208040d9825103c1465e02780a4a32b012c83a519381da370a8abc51f22ad46461b98ed0a31f03242ef85cca2f306a48bc518d89b2130a8c5c17f01ba0d8a8c4c187088204e28c3c16701a2025208dc04101a2046a73cc619086d39de73a8e7906e639da8c2c3731cc9414e1059052a307168c29051818b4644328bfc0d903e609143ab83630d16000c033517d835a1e92403c249100d45ee2c8865ca2f307ac8ad5177804e0064312862306a9374e6e98832a2eb008c00c86270c4a04c27dececb075a39121a8c02700320d542c983509f773eec1bd8fbca2e71a043c951718e4a45148419147001604e27d0c5610abe13c428a47a181021e827cec4eb0a0d3c1e0bf8f9c8237059c08d45fd8bfa3e840b28f108bfb059c0b08f068bef17f42fb8442a22718ac3304e478306444a71ace351c9238bc0b18e469c6b45c471a81651cd145c60b381611c651a6e0e1850e8237025434d811a8e8b41743a2516f9f160b1c7fa4151802a00140a8516d881642ca8b5c621210939360308e4d22d30dec1c08f5c9c9b018402d8df39c9e0dcc72646b1862a37ca09fc1d90d6204fa3eec7dd09261f628b3c7e30f920d6c3ea51658f6e1f1416887c0a2c7165480fd01f211945862c98e24a2bf1f043db82cd0f794576348872506f60d7c0038068a2b709143d2479d8f3a074a8acc1a922af09340e95155886204c26a3cd470e75454e02580788e331c643995151863a0e7a8a7c1b303bd45362488152a29710648a0c32b0c3d44b6082801f054e04aa86ec62720b53de60ce8f789fe705dc0bd8103217d116e23b913d0d9e116a7d5c62f0c622f027bcc3fb09c93dc645a88591e83045c49d4f3b8f661f4408b87bc9dfb01740a1802901953bce02f81e10056032a6dfc6570cb916ee2dd8d758c8a19c241cc337106b13b428348318ace439433040b58ca6195405a85c984c21722416c62b0c9920560bb8175009a02a21abc59f09da0d5c2b348138552048415e47fb8b3a13bc2b34265837e099411747ed809e02b23f5c11505811f6e2ca865c8faf1d743c147d3810e022c2ca823c8f9f021c045827f046d0e961d287cf102a44cc3f6849910251f3e24988128f6b15947f943a58f860e9489987d30f6a1f5c3e790ae8faf1fac23e84a30ff51f3e06387da8f6b44cc3da914b226636fc06387d7029a1f3c3ed90ae8f9f02240438ef3012200a400d847d025a3bf426f87cf0fdf0234043802d003635d41e247d7818e0c1c31f90af08fa44b23e9c3a5228220d489984990fdd0e968a083a51072124c41a43a5874a1f5c3e9882d092a20c23e9c3a50fae1f4a77ec089010e3bcc7a082c71ee23cea3ebca8f0fad15be33883068a23144477e83a91df114461d583ad1f1d0e961d2843b1ef218fc85784c30ce214442b74d8782fa361a2b7c43b08fd144631090dd011a021c014802b011205e432e914d085610bc09385df078a0abc30f856f0a2216627bcc0c7060d1f6e31f8306874b10ec26187c31b7e452c1d287db09561f7a1d2c0891ef20e943ed4f799ef20b1c7d5514d81821794203514b818e00ac0ef854f03cd452623f90aea28711ec79a5141a28645248a087b488b7104c260864708b5450624c87da9e03023404586ab010e00b400d858922813bce77982c71e01452689987dea287127c3e187d30f6a021c0448179024e0b3c3df47d389361f4a89bc58f226d45061aa83c88df31d7c37c513f810e022c143823aa267021c0449132a27b11dc71451399e92058c76e4f7182ce3dc289bc08d010e0fe41e3513589da142286ec0c721b944ce0cd8176a26313b410583910ad944be01c80669e83021c0448f9d1e82059c780423b8b2208ea385c76d0e1544b6251882aa24f101c1e35123810e448604481769e13059c0b08f08a23f1dcc3d4511d84ae06bc0f04a838b1a1972533c04f015106de5418a71066a299a0dac1b5036e187a88dc61f036e0bd288cc4db0991445e1ec83190a3e0d9a889c0fd06c5444604283d70ead443e179815aa21b18cc33143b7876e1972885c0f1019537361298dcc9c0711dc2098e02a21313b4286510787560ea477251058bb2440e343879a9bdf37bc1af4f398b0616241cf401787fa005a799c0f301ca3baa6e5cdcb1e720f647995101870a0e047c84dcb879a372a87ec53f03cd43de12982fea1eb022c12c80caa1df423c84890e98b1215f2870c10f217d0d8e02a8362a1bf031433785cca1b3090c0d582250421435e2ea8272a1ab04240a150d188920dba866c2f304b20bfa864c2f315110a6e11a80e701510a4e14d80c505254316051817aa17b0c440ae84e6a137) (q (ReplayFast.packedGroup 6 0x43f2525c2cf14952cb686b8b2d16d611bc5a250d7a57e435c91b52bf964e11cc59d51ab975611cc5c94a63a3562482528ca5105960b345314a4385b20b6c1678a42a30725b4490846f1285449e82a918299a3021c04680c1224d321e1f688a898e3124c661446398e2118c235894298e333446388c8699a332bc668846d18c931c6233847318e133e6044802b24ed321e643846519f14af61678888a57718ac318862d17c92dc65b884ad16b54ae6277859d0ad12c1e318862f160d4ade2cf863721312e265c492b5854a385a58ecb1d16c212ac5a94b89a5062e2493e4b1d895e12b45a44b0f961e2c72959c29b06214ac624e8493166111ae235847512254abe06081a522454ab6155803502ab055493b52ab922e11b44a442ab85560ab401a52a98112021c0bc52a791860b3443652a18c6218bc5c05055a0aa49c618492730596236282ad273121532561f690549713325495082f9250649c41658b88a54b05d40bc80e503492e2624e84931739294652882d717114a8e87883c8a53f4a7c46752a1a506325417c9291253f0b2c480529da53a255a541c6231505444e16788d4994b167c8894c95992a4a0c93d4c9d84d230e264acc952506327264ac957192a4a6c1a48657194a32862898d6a992b328494d8e0f25064a7c2cf8497194a4a6464a84b30c6a103c33087a9173e0a7c3b984ef0a8e327a94fc49719454a7624b892a8ad7167c3ca87930ede415c2b5848922254a6e16788ce9943341c9418ca0a533104c23c8430a52f168c2eb4ba985962ea294ac2250bb14a4e1678bd2a5232f1c24b8b9ea51f167c31a86628e23167c2b385f50cc51b8e13486e30e2208bc047817b03120c32945d28d25154a0e3119282a51b126c2498cc0a517494c66651a38cae00d415591a29f033f5c2208f80a5130d6c6f8528787da18cc2d184af21314a1618e83a29943125c650525ba4b6310a941c5931b7d342e0a0845e93ff127c4ff4ca59a16125c2498ca49a17342c24e8c9a8bf717ec15c528189fa187a68acd15092634ba93fc0e7014948869108c46941349fc6858499141149fe249849f140149f6599927b892649e624e892896672ccc24b8b5496cb2d942498b5896db2d842498b6ca4ef0bd412c821aa4eb2d5c2498b62994f233424988ce993b329c249849d193949ce16c82cf1185329e65384971a19308e9388c23092e30f2938c493093a3082937d05f0c99273e4e7849313a149b631286f78b1e36fa286c6f70eba0ae4933850ca4d70b3c46352698c92187a933c32f022a10da932d26513da12745045265894a127c6524c7398e62d02931cba909262eaa930cacd09262b3a92fcb9b092e2ea24f8c40f159527be4f78493093227c24f7ccbb093e27ba60fc497183d324e24b8c92a4bb33142498cd0965f2ce424b8b2ea4b70b2c5e65259892a348a92bc58f1ad549562c88dbe9c1f163470749f9894627e24ffc49313fd494e24a849b1a0d27e624a849b13f149463d3924ea4931254924524f8b5218cc330524d859e2ab2925c2cf155549262508b30a48f126c24a8d0aa48b128464d5243892a128424d8c96a483125424d8d0ca47f0fe41d0523d85a62aea4f4c4a113d148ee8bc8ede9367126c4d9523989de16a48ee523788ea2c8291ac28d0be548ce1fc84e4a463429c188522f87f21382916c63f0ce12ec65d882cb186148ae1678bb6a2830ca48a052298c4236fa4f3c29f057127964f3922913ca12744f85229893e129464749e78942126c25189e6a447488c61a520da41a480a37cc6f90571489e1f084e0946f0b5451b522586460e8a886c5a92219488e1658bb4a4430b2c5e84b0f947e0b44587521f84c217ca90ec5e50ce1486e3208542a3a3189484247fba3a21fea90cc64d105a18bc3188bc49c3b0d2c70e52178ee21d7441a521583363fca909c031004204c2908c02f217d483e85f8178a41b0b64905c2cf16fd48261678b82a40f09fc11f52058eca1dfa901cb1705a62c128f8d1f1163548061698b08a3ff0cac8784e0f8cae383a8fec7ad0cc147ee1f085d6a3f319142a151f78b4641628fac10902ad47ce0798406a3e30b4c585514ba29643c28f7c7810bad47b61f685d6a3d718cc2d18660a3d3426c2ec81eb0a45335e66e85a319ad479e2cf85a91a6933662cf85a919b1479625684af1959478e08b8862a3c300d4156841b0c3d33d62598cf4a3bf0b6c43f48118596204266dc59d19b547761ad85208adb1dcc3b8856ca3b70dac2a151d988c242ba8ebc59f20b11db63b687ab0cc547561678bd49a7734ec1678bd8a3a71c3417651d19c1242da8e7c2cf05b621a28e4c1af04ae0882639c2cf1761118e237847108c631ca8dbc46f08c6244a8c3c82f059e203a8c1c8bd22bb229c16988a2a29b096c2e650fd8c622c4286bc46f08e22cb2806c377236d37c631991829b8f036c8ae469f8cb21a7a2d6c1f50b59370607090d69b7703746f846d981a61b622e3c2450b8d052e06d814a9b7306148a64db384a6442a6d8c0d51b8d1e4606f87908f1f01643c740418082461a6d7c25f21f9305e0748c1680ef03b403b477b819e1dea3bac0e70ee91c1e0408655010a36ec8478db9010636cc3838db11b5e3704309860b2391388e2c38e228c0b14ac3024a8784ae2a1a804d00d20120ddc75251cd8a9a0db28e5c51f02a1) (ReplayFast.packedGroup 6 0x345630e92f496c7169c5c48b33056634bc5b18e170b4e2ccc5c486f3199130b61528b63a3aa2d8a599cc2d054a2ccc2d38b89195d30b62d38b8909262f2459985a7171230b41679274985b385c6164caf91a20b3c45a4c2d8b4e2e2465e4b67893630b2599c5a705662e2468a45a78566169c1528caf166634ec5b34b33995e169c14e861d166647c423084330862045419792bd25fe22528f8d2bd23e24a44657924d03860b3c5ef862b16954af665785a7054a22ca8f8d1f1252232bc94d51f18b4e0a94657929105f247c2948c2b3195e25b2599cb33195e4a441678b6d17554a4665785a7054a2cea657ccaf2616444c9484caf8b4e0a7430e9291260a4c2c65792bd08c211d42198431022a0cbc44592ff83861be488452bd85f24af424992ff25db18ac9764cafa61632bc948530d947238845a1530b8b4e0a949795305a522169c1528493242d169e98593050b4e4a6a985c5a7056625b2983c6490c3e468627d91a0a293167c13491490cc14c162d388b31c2e42342d38b3aa5fb0b5446752f1868610da2d3c4930b4d288e5118e2115a54b760df8b4a8b4f4a442d384751229169e97e92910b4e4bf496e82f925224bc497fcaeb17a618c497652fda11a22c2978c62b24964bb60e18b4aa5bb4a448469216a0ab415445e529189260acc4b0528f94c20b4c5244a5394820b3c5295241853e18dc3b94b3396664902930c49515d143962cf917321ca15a2920c2b324b9485e90482d9240148269048b18a0bf48845af4cfb844a4bea674cd270dee326a669caa9059e2a82657c2cf260931461698c309877485c97d4c2381c217541238678978f0b4c47d4b6d892a2f1a212c29f08492d2e326905f22692cce159924696370b4c4a14adf8c6e18f467d42b397122db415989648de7125468142b396da25a41598b6d151e1bca552cd09092a333a379cadf12ad0ace5b6929d05660be42768b6d0cae495c52e896f12ae1bcc9308aa48de72db44a48b6d0566195c92b82f912de255c31a84b30de6070c989859f12d51bce5b68a5d11651096276840b0d021d643799109084a0ae256fc49512712b6e9208cd285672db46578b3316da32bc61184ed0cae495c58d8adf12de2d2c61d8adb0c6a103c25986650f4e41743c582b3226930ee4b581c304d2167c8a4866716d312cc4a44b4b954a2d2c5b484b304d22d562cf92370bb10556017815496372af46288c3d18762c6c62781c30c6a12cc98a4adf96aa2b7c6848d0d19d2070c134859f2291498656d8aef223e2ab28a4c4ed0f4e1eac82e86e10ede1a1c884822f0ace4bb42ed511f8c6a103c259911e99d333a4684928f1a1932be1528e17191a0a9470b8b6d195e2b3e56f8495159d32be5b68c232292195c92b84c5060a09841298957092a32bc6698ccf09664bfa8a4cc3d092a30aa611cb6d22924b72599cc2316660b2c94852438d021d6489a5149a4860bc470b9148a4872db4921926125bb4a7c4595261824e4a926ecc08d1bb1490e32b86210cba18fc96e82ad054a2e2495292d9248604c407280f30042014426190f1245a0f142ef8598a487069496c51e7a3ce490c6a051e58b3e1db25b6cb6d151e4c3a5b6cb89261a124c4ae8b6d25fa124c8f289470cae498492b927aa4c312bc249926115562f3c0e193112615498624992610386224a930c4af09da124c93087a92616257a930c29f25e21436204850ca3cb2db497e849b0cae3234931926123ca495c31b81c3262a31c2978c29f0c7a1dca8f6c49b19c12db6978865716da297458e91ed24ae4ac28f6c49316b62d74985859f0f561a1c8f68b2496db4bc45b692f1260d447e14f911ea62f1cb43b0514ba2960f1288fd11f22e54c562cf93138cc24c463429134a16342c4646530f8926126c49b530d89262562985cab919de167c33352ed811e0cbc1c792eca61312b42578cf0a5fb4bc497e5307854a126c2498e17198d4c1624d9262a607124c24d8acca60312b42578946a5ff167c1349022a5fb124c4b1476d8eda4bea953d2a705960b5c434442d885610b483352fb89da15a288dc657223649da978c2f925e131c624d8c70997b126c65e52f98936124c63152f7837e219a97ace1d06860aaa978d2f125ea124c97352f5892623fa978d2f125e7124c45852f1a56a2974974c49b25d132f62498cbca5df124c65f52ed87c20f12975c0eb02f54ba62498b38a29318fc8a452e785962332972c2cb11914b8e6888ae51a42143c3ae86e2a5c300cc20e52df95e20d4a5d4cba916712e9e1658ba6a5bb195c93b82f5005e00cc20e81b4a5b7166432e52d982ea05dc0268130a5a34b4448852d3a5a6245a389c6870e254b5e1698bdaa5ab0b5446150c3871e430a881d1030bb90f0e1c7832f07854b4e2328948a5a311a449a52cf82460af2966c11505792cee59d849516a94b2e25791eaa593330c1348acca58f323c962c04f02f12ea65d48c28a587124c24d8cc6a0fb41f417a52c184d2176295fc7530efd490e2ce8d3697132e249418c8ca46f1dfc82b86668e231e043bf876f20ae1c428b9c59f0c6e1982646d243191932ee7108a48991f05d40bc80e501513236647849d09263232647cc8f092e32ea580c47108e6245a51bcb0105a628da580ca3505ba2c0287ec62d09de45cc85b50d7859e2e325eecbdd08de2e625b5c64d105a))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac5c4c3bb09cd2dae159809f0cae35ac56a859916822d8e83e848d899612325b0d06108652d6e4b0849712652cd65af849716692d1606283049683288c56a907320a92cbe8579054891b12340b584e2965718448574ad985fa195c15986250cba33e456c802524ee2cac0b584330c1e42bc1ff4b2b89ce0eec83383fe95b32ccc70c84e695ab0acc04f8a2308fa41522b3c4ed0acd288e95a809e891b10e41dd84e085b32e5c1678b2a813f17dc15982d9013e2b5430482a5091a288c37b849524920b3c56c4a23854a066c17c85d316822a8416d8a22891b0b6456a82a5013e0be42464ad585b2027c8468b2f168a334c24a8ad4968b0be41598b41092a066c5a2862b25ba32ec5a4c2cf11612d169498b609683066c5a0862b25ba2d147108a46968b174c0cd82cf26192d069158b46965f423404f8b41091b123424a8b2f059e2d748eb8b60891b334c5a2848d160a4bb45db448d8c620b3c5a18b47091a2daa5a2cb3925da331a5a0c2f905b12cbe5e791d717a512362b5848d16952c6e24a8ad989422e7216ccb1b05b20a9456c809e9637027c16c82a524192ba6129830495b3125490b4ad5a4962a8a16cd08d013e2b5456c82d9092a480256cc2d924052b5604f908d15aa12549044ad5a4162c5a418c2d3179d15ae2cf910510591236112856a855b30cc1698bb2813f027c156848d0c121bdc281448d813e0ab41528ad505f2121c92c82b305f22042243ccdf168a2ed46718cc519ce13b431b859f15b21234243883095b3167c92087710f52159c244917295ab0a94546ca8d244612549104a8d96be12545a249f1a4922cba405c01b02624aa2156c2b322860ab2186cb43160a4adc5a342ad855a202c18682a5101e2a3415289f0951b125492d49f1892a2d6a407cbb116810c36156830d10170bc4407430d854a0a741868495101620be46682cb11fd202e2768b4916122c94205863d071220e2186c2a5061919862078680861b0c3455d8aa105962aa2195c59d23b90c365d488ad04cb4b946138b7f081e202204fc09f04ca1c4c2814265813e1c4c3a08265061a0cac24a896086570acc6738cc50cc20f841fc8ce30b3e0caa330c82f056633e4405858f214e19842f9809b0e51204624a8d2b1a4e2f442cf881107c231fc41c8819a0ba47ba408d0e7095245cc63f87a720ba20e2405cad519ce33145da8ce30b3e202c1f0832a9017167c27690e7095243948b992370f4e417494a913484cb250c92c830d12860acc32b880b0b1e38943308495011e311c5748d2b16be070c63f833722121d643b190570dca44341328d1d0a9a2a32405c94324c20c344a1908d101612544a18d2b16be349c0e182690b3e31fc19b91a690171254623471184d2167c38885d88e27450c159432b8e22175a186ccf905661304562864705fa166c17c9143061a49641598cf90982191c17e8ac50b360be48a1830d0656125482f43ff9022202a195c2b322860be4562859b074e189c24a8ce9188e2ba463f8269234a20e2186cad5105e30d41ff8b3319c6139413481890bb21c4c186409f813e0caa404c63d1011205e5d38b36881b070c988409f813e10343afc9610e8712544a14741a4b2337a333c6350c6e2f0a330c58f07f210963ad83c6881b0acc20684250bef257424a893e894f349424a8ce0884b195c92b84a7084a12544a0819b0b3e1c4425bd1c70bb1109632b9257126e10945738cf1179e18d42058809211a2d72212c59f084a20e43ac905d20ae1e042eb83e10cce12a48734425972231bc5618637211a2c940e18424894f129c24a8944894f2f4c6408cf315d6331c31e83371072102c3b088090e862d849668426881b195c92b84a7092a10346188ce115a2337465a84b3081e12dc2fb81c3211a2d022fbccb50c6a2b4413486650f4e1ea43d5905d0e8e1a1c287844306e6177225bc49518d5103624a865724ae25142068ad3196e12cc25b9311038642345a144b7996e18d4332440d89da12542cf84b70e2217642eb8741081a2b2c31a84b30cc21e9c3d4905d0f161d1c41a83730bed1d063718269184d1c462cf923709121c42371c59f0c6a12cc33092370f4e4c442ec876f19f512de24a8c1b18c22b0431a84b32292070c8468b20894f195c92b84a719de2b946218cc1081631ec19b84b7022a109c3a0875f0d3642345ad44b795ca4b8c0e182bd16b5129e37182b3094e12dc32b925712bd12de2cf891510721d6482e90570f0217643318635193a2b62253c65724ae0e9c266815f094e32b46148cc30e2a4b242cf8c630bb21e0491b871120ba12dc41a833107251b8e32b925719e634945758cc7189234a42058c81066e20e43b0875d0e86109c08a86e303860af45b0480f8566066c52e92d8901313b40e1829f2485027e04f832a8a07140c24a8c928a074914662432b8656125424b8924865746bc49b409f813e0be40aac961092a30d458d8bb4813f0acc0aa8cf90c422e2417c809f0fb2125440b880f05964234404409f8c4218fc17e86570c3e188467c82b30cae0cac04f8503003e0d5461643ff87fe19c2408c8111031103620689f0813f0acc27e92ad013e38648ff817b00a22d8a195caf106562d8a616d0f116c52e2632b860f083a009c578832905fa2d8e59983c50136032a599c3fb01950ace2d38b8916660acc6978c2d16c5) (ReplayFast.packedGroup 6 0x42540964bdd8c7e315a5e8c0f506212f3615482bc978706745d849b9937212645e64bb584aa442a5d8c2fb01952ea611f823d04ee08825ccc0c50b992e5e2be8a870a850a462a982908793021c04683c881c7038c0544b718336388257acb71184212846144829892a12844144a4384522bd23efc7df08ea1f3251fcd910d1914f629e861e8a8b066c0bd4471832e0c42211c47114850a462a28a3f0522108c52e858d1c3e08f2565c34d15952e2620b90be96eb0144098474d88320cb2211ca3f08450a4651f8545084616343118dbf0cba185c967807905221d32419d2d510d90a46148883296e7082c1164b71892a307a210c97b08421d325b7c347082a10da2dac5b50af92da69088218968342fc0bb47f5811a1fd2583cb07200a3ca41148fd4960f2c1c112822b1e492c1e78d82271fa12b964bd8b690ff92906127821885232b941298290947f15142c686230cba2904311858d0cba28fc0cb807b0e9a432c419c97b084343ac2108227106528fe3118a3f0cb9290614390fe947f352c0bb47f5863a00d22a2c5450b1a188c32e87758c2e42322a2cb410b1a188c5b7865d0c261454713804f0a8a066c3ba45459682188c2c68b6f0cba195454987fd0a8a18545b8830f02e244543fa8433056e11845208b07147d2dc65a086230b1a19743098515009e389c3bace110eea02a2583d059105a1e4c82b90b516e22c1c4594b71a3be0b6c2d4887c96df16345a08a930c4619743fe8b71152612144c68b2d056e1fd40b88b6e96e3066c5b7d0c706212da632a81191ba508462b2821096c70ca41cf4b59824e10dc5a8c61d057911c68d5847508e12d067078300966b434c32e45d184c2174258bc4411c8d2c464c68e24961f3ac480c837720392c1e5b884ad0b522d62238cb8d172611c45cc4afd86362b62235c46b25552b6e9618ada95cb03141814ad9854e0aa401a4acb868e2b2a332c62b0cc9266e027899a95ab097c0f04ad1922211c448b4acd80ae45fa565c12710260af41538034954309641104a8d881e12cc8594a5181460f1a521cbdd176928de95d864c944722c425988ae927f0fa4825483fa6022da44ab4825a36e4b42411c963103b12ac4aa418b80b2062a408c90b0e832364168888285bb0b4c16e8868820f4a9c4334105820a041c30f46678c56199a389cb1105aa2902246c3e709191bde3118e2c890f386406580991fe5108e2118486891b0ccc237902c890f29445874423948628da186c58b1c590b664a2892308ca25520b5c09f08c205ac24684870dee297418682d908e631ca186c2b308c2066c27184c114ba192c25484e707f20f842469133084611cc186918705ee2cca211c2b308c2066c27184c10952139c246913307f20bdc59988251046108c40e46f78dee0aca243c09f08c205ac246883f090e1c4c3a044878566027c230816b0336138c41f84c109ce0fe42468a5d0e262044243483f8566118437bc19b09c60be426542f5892a224a0b6d1350eb2415c843416b813e1184159816b0b1e0fe437b84e70c120bd483e816d08490bd615986f70c1206641fc858f05fa376417a816d078d05ae52e8b2f02d5203e24a8c7c88473294211880d8f4e417441a480b91920b2c4564797911e11cc4454711927e11cc48e43ff8052202a132c265092a2444236893484cb0994239846718dd0996656846d18c505ae52e905507fe027c23082b30cae35ac13291d90c1e1844219843102d62e22371c4090f1509961ff826514ba027c3718ad1092a2b92371c2b3228613b43cb8aa115ae2b4c5658aa9223e2b32132c2b30cae35ac1ff809f08c209948a186e30566195c6b5914316c51b8e30e843107761032132c2b322860ffc52e809f04ca125448a8465128d09964078ba904ca2d0c5a38711162d0ffe1ff86e3113d0ffe52e809f0dc611841ff8a8c85eb49dc5cb82f487ff2b6430e829d086610c41ff8115065e345441f92ff10191e5e448846511151b8e04f846120e5103626584e0813f195c04f862514462b5432e840d0dc616643cb82b303360b3c16d8e2110d11e5e17c82b30336189432b8b5108ee2c1c45f83110bde439c25486658cca1ea43cb882c8dc70acc04f8ad50c4a123423b86f7081a288c37182f9059e444c46b91d711b51b8e37b82b303362c1c17c864d0f26415c45c831104c622fc2b58b412169103656a86570566027c312865d0dc610342cc819b166a0acc0cd847d15f92d7e7c78e6106f63e2a57ece21154f23641668882881b0acc246847d05f2260c23e87e708ee189437b913303360c4413182531666439c254898b0cce19943d58687081a470c57e46e38cae027c3128ad50cba288c3718599154e2d46159819b0cae2cd627385ef06212a9e56a82b3013e288c371847d16691b8e371848d8cae0acc312865d0336139c1dd83bf086205dc20982f909191b8e31286f7056611dc23e8b5116e62a9c5b78b5f05f21b8c5ba4ba7828211725b5c62b0c622faa5a0cb5d09662d3a597d27322b92b5656a864b1446449a56aca2315aa2d043088b2e9683288c32b809f0c4a2dac15986f7168244f40928ad5082610c482a864325bd2d0604f862516d61bdc5ad8b4115aa027c5b0816b0566132c2714b97804a43d20b5c16b20f92dae511905515aa2cac15986571ad6166456a8b41013e41f45b5913d2532)) (q (ReplayFast.packedGroup 6 0x158c1d145c78b8e3b5a397cd791aee19721dbc3cf076e1ddc39791450e6e0d843508315074e454477243b7848e175407083cf0b5e16c42b1865f076e0d848a2873b07ee13342634d6982823b5a1dbcd791aee0c4c18a83a3076e3b92007c00f048e175407083cf00b21aa46b4873d23dd48060fc8edca3ff3b8c8f8c0e103d20dec2ea83cf1dba00f403586950e7a1a848f7c49d07ed47a612385d503d203841018edf1dba147c65d915906e619fc77286eb14ae09cc1858edaa3c705140a0844b003a3bb41bc837d1dd647568328e2ea30707b476e50b38a3e0c541ee836686b30d6422f4099813205ea580cb011d7a0dec8164b0186e60ddc7674ad1a3062b44580847512713da623a90b288a3113c22881b297c30b4c5f04d47a3aa25121d6cd471ed20eb47754d47875e0ea477443f381b6351c1f951df80420db239cc3a907e6159439c86a3072947760fa806e87e70ea41f951d9809601ca8ead1e3117d472e30d85752339063643c886d031a21028e3c10f02b5470e20992689b2b049c95448298b2620a2415c0871b2920a61a483c8904f20a44158497104d44e671d87cf074908ee043808b04753cfe89c8f3e9f373c2c7cd81651e9138f623e847909852ace2c98cd08bfb17f4559422b8456470c71b82251c79470e11382291cfd3c9e17c827f0749371606383a505fd36de0608db68f1f03046e247259d1e159474f4139830603f4220878f0e4a420c09c4e3b81160224793422b9c7639f41158ea09cf300cc01882ae9a1b16446b54d07869239e46374c2b8ca6191494049cb9856127c4e549c3a4de20d24e0c9c31806127c4e049c38932124c4e14a039406127c6864c3d87960f1c197838f06ad273e4e78a05893e126461e46ab8116023435549ff81ce029a22cc9ff140a1264683419588b206526b0c4d30302064a3bdcd610ef546e645188c9236f045c42351af892a22c28d5d13f0749469e2a1855c94732c1416a8a38a34b0b6c4595187848a09ca0eac1a903de0752523c2db148d0ed61da80e9080945fe23988a8a2e3066c27143898712141a38bd0f90e2d457624a8c7ea29b00bc0f3483f915e214c08b8934904720fc411896e9c4f038471351498b7e15f2892d0b50a85447e12e81df0362423288ac1bf226943962248a58a16b09748a745a7a16a25b431085a686530ca487850db8ca6389285ad1050c4e169e84290e512ca4a742c48597216a23a42d388570932255a85ad29d0b2e22542c48969041642d488a832f21ca259441a87590e0a0ba415188cea16b4a742cb88950b1225a423090b51166436c4b68a5d211a233c474829d0c62082c32687950dbe0ba286dd29d0b2e22542c4896921b625ac87289650a9e21e40df8267226a1d8c37288cf16e623a417c82d1120142d6230929d0b2e22548728965038642d44b6854f10f20b344675115a1ca259488a896d253a165c44a858912d2245c85990b5038622cc84688cf0c3a18c4218907d127142d68728965253a16244b48b4b0c62233a859d0b308e642d288ac645215d4426743837d1fb935be00f8d6ea1b7436c2a68878a1b7152c86d5105a53622ca872c5490a8e21e486dd2fd12d9432e1a48430a16b10c449c50b388e611ac2098938a12b014c84a4ae58cb208e4572509580aa01647314d8b830605f472c47199e4a07e46c540e3862e0e5438c833e808f011c071507d907211cc9375061a27a11dc82ac051086116d627c85b4a097168c3199098a083212c43082d3108d3e7e12e81de9e970f748e54f4584b608827a1c3350a0d3c16782816502c23c3a782cf0502ce3e7a559cab31dcd2c367a181631e952ace7a681631e892abe7728edf1dce0f740d4831506ea2aca54dca9b161a06f45574a9b838206fc54d48218aca208280ec0cb0056077a792c03d1e49406601e80689fab09842e64fd183e6309a7c7c1b504313e0629781e09e5306d45444d8b9b1609b222cc45900cd3c960fc80668e6b2ad439a4f1b8cba0eec2f7c5ef1e0703d42024b8f8c6218bc5c74eb1803a3842730c031003a16242c383529c8f020c0408f029c4f091c86d89f89c3f3b8c76e8af91dc1384601883529c1f1be434d4def81de01ea6ebc58b1ad52c7658e88b284af06bc12b81de9ba701240984dc786460dc26e0cdfd06c2360e00780150f49334e2c38cd29a97164411c4d3b84be07921f9c3cd07e534be32a85891ad520662cf8819226934ae1f483350faf175c3eb85069a4f360c1704d258ed61eaa68ed057230134568c08685213512de2cf862b210e1eac34384b699f70f5c1e883df2081085e12291b8842b085c10a82b28d4303843504cf98a6641aa378c73d0de133ce1638dd699e303bc677c05b019533a6045825701950d7e1ea831906bd339e2bb914c99a713cc2be4cc58b224212661c0d900d532ee1ee81a9156532d62b185ca995b1f9c3de82cf0f81327625486649927422c2924c81866e3e0263ec4eb0f4e1ea43d5905d0ed21a1c8f44c738b2a39e428a475b8742163c91f875a8d3f196c34f49f9848e37022e3c2c70b8d16d62c285b493df27e44f74c6f8b26389a62bc3bb2175311e02a91248db7095436d4c3580aa45c2559c51f1566455a616c381007e01a2613c6d10d22019c00281d28027371c1bd90830f12004c0018dee984302047234c1f850a09dc0654beb80a2) (ReplayFast.packedGroup 6 0x8dc1128a1e84df2abc194407798420084832802100ee3b8c7c080751db603741918ee9010a0c6c77280311dd60f141d683cd04de3bb426a837f07e2206c39b875702fe378c76b426f9f0201d476d80dd21a212ec29685331de23b7c2ea80570eae0c2c0f8826e98430db46108c2b8a663b7a610c36b08a63b5c227843b06da35e46bb8c2b1dd6482406f852d21023bc41268c211db20bc4870520998563bac1e98dbb9b563bc2615c36b08a604f4194d2091de104f603a8edb1dae05fc09e40df81b6037c1944b7b83ea05423ccc3db1dce0f7c1eb8ef11dd20c8c6d54721836a088233bc68b00dd12c606e80d906533b6c03a8e2e8363090c1128dba834f0dbc7734135807a3b72031cd851dc900ae0d78ee101063b7476b926104ba1104777843b034e145c6bb806309623bc41ee802b03623ba409a8eeb1e6603d476d8ee303f21e620d8c1af036213f401983291856132a194d1bb065100ae01580250195052e0398e2e826b0c6402c803d1bba052c39081350ced12c629781af1dc23b7421d8033005600941b88ee7088210fc7778eed0e5219bc5bd9119096203da930c1af1dc23b74015802504963bc4394925b84963bc41218ee30a5e2dea926c0f11b4d358606d8d608f3b07a410182010a5e38bc7718edd007a1e74773837b23e21a2c3478ee304be172c2b190d9247f2844770479d807a14bc1f0906b247e3b942b1838123e21a2c347871521b23b843ce8ee9075a0f3418b8394a4970804771523f84be172a91dc2610e6101d691d80751dbd48ee075923b040601ca91dc203003e09740f085330a5e3b9c91f8ef0a3df41b47744d899bc20db203ac0eb00b63624773923f1de2098403a4d8980b603ac87a8ee11dba46641028ee3049206a40f481cb1b1207443668a0f21b2158c91d91ef1de148ee1308dab005a032a6c4c0eb1dbe0b1c6c48ed6a113480c202413f89963bba006c00b001a04fa1dbc5d501c2090412e82591dbe3b849108edd100e42241db51798106423e8bc8edc9b9f3bc41ee83d91dce3ba41b4908f09f246ea3bcc51704a63b8c1308ef10c9211746e7908f1dd215943bc4dcf8a2e158c3bcc7791db9371e0d5824903de074a0c8c19100d52dee0768e2f01e23b6c07a8eeb019a03145bd8edf1b9e371c0f34dcf819a03b471780f11db62dec76f80c51b9e3b9c80cd23b03cd373e0788edb01da38bc0bf808300a603d477580cd06f6004c220901908763bbc34586950eae1cf41258ef11afe19bc2e98dcf099148ee019836c9b8f35e46bb83cd079e0f447748ee71dde11446e34b7b82fe09242d6420f8486089438c8b7b041d47d612e8d791aee00bc08791f50c3e19240f351f5805e097429b81e6a2b714bc50850d58b5a3b7a77ec563044104f621d824d027a46f476e413d8da2420c163813c802300440e94e278a660db26b1c05b01da032a3c8c37b06fa3bac26c8eec8d5f158c70f44bd848a092477186af1dc112c633784d909910d7e02c83cd010a037c1af837306f212f47728eed1dde01f47718f810976451c3ab9145096112ee0bf817d1dae3b6422590d486bf037c0c48059079a02148c98ee31f020d7c8a3817f02fa3b5c76c817b23e90d7e1e68319228a0d8428b835f0876037c02c80851f02358c777818109a611043ab80bf1dae1cdc3a58791249a43542e985d5018a3b6477885cf0922197c25d4d63a28a0d7c21d8d6302fe05f49254d639dba3e0402c8085079a037c3ab86e7063245141b08517061607dc713827322b63bc2258c3cd010a1b9c76e923b1dce0c6477e8edb24b612c426691531dca0dcc6b1835e9dfb47a477e523ba1a2145c299923aa4b73b741e680850e6e1b9c18c84b122a63b94883837307e112c67c081e9040612c476f8ef1061645e4139851722b7174c6bf44bd810a0dcc772807d1dc63e048f48edb01be0f3c02c81810eae12f27c0c241048609141238ee11dbe3bc40d782031f0112f68f48edb09a6060418c808506e63b9403e8ee30096037c1e780590dce01e40f4820309623b7476f8ef103520c2c122915b04e602fc28b835b0ba635943a5865f097949661858192a49b0f3c1f89195220d492e76b90d51db1490e77181f901c2091c8ff85d5223a09c41128ee0801f003c1fb523fa48648fc771524585ca0c1a921c205233148fe07591951dca48fc76e92431dbe080c03d524383d642cc28f872721da4562920d1931dc548fe075843b247e3b5c9209195062a3b92920c0eb0286007483280731dd612c41028ee29dfb0c641ea835f06c23bf4778851f1dbe080c8cc4efd887648fc77e8ed6a47f10ec21f84411dda3bbc91bc4db09853bf607582611df947c606d806aa3d30dec1b98e2f14ae3b92258d1e923e238ba1dbc22503d609c2007c37b07ba1df46ee8365001e3ba425883b71ddd45f6041917c984f06040bf8eef1dae136422584c2831f309c36085ad031e3b5c0af9237010602047708ed90212443a91bc7570f4a1a2c002857aa457020c911d0f51dc148860f58edca423038412681f3241b0dec7a5520b87624a123bcc1eb044a1de2904c05b01de43d4130866f0e5202342f28da1080a16242e64cf187aa0f3c7748eeb011a33c2901c3b11dc947be2b2908f1dd1454612280570f4a1a9c33c81a7035a1d3c1118ee10b5e4324544856305de49da3bbc5af074e))) (q (q (ReplayFast.packedGroup 6 0x164775803106da0dac0118029021203d425d86751b9d0166018836d0a2e0dac05c80df02a63bbc2248eed00ee38bc09d810d070a3b8c359908300b243b43488edf00d200140ec413b80620dac0a98eef08923bb405c810d0d66420c87683850d22052c09d8ede82a7037c018836d0a2e0dac20d843b002a3b5c05c80f91af235dc0c383d1029202040068ed91dbe043c25e414b896230b467c8ee480b30424128878f00b104ee0f98737000a0742086c0151dae03e421d813a8213094c00a8ed7017203e40188023005235e46bb80cb019a03c476d817f188e020476c810f0222420202cc2791de1005602c8015017f0984778401580b200541298ee2802b016400a825d1dbd005602c80c5003a00540f481f30295005625880bf1dde0f7c00a40af8962147c8474015815e015c0848ed9010202e48a391450d4e43b40868ee70a3e455c00a832906cd0436086810b006235e46bb9080817f00c405f83dd1ae63b9a05fc057096202bc02c81091db20204086810b017200c435390ed04b23b840d69157017e3b9a057c059018a042476c810d021602e40188023005202bc0c2817d1dde3b6c39480751b6609747788e2f1dc63b7c0f980bf1dce3d2c1be8eed027f112c0a240bf9af235dc229907f06e101660848ed9006202fc7738059030a35cc77740598052008c065813f1db63ccc1fe8ef1249a3b8c2ea83d30a82033402c8edf02123b64040815322a104fe1fe8ef10a7204fa0a9c0bf1dce00c46c9413f82123b640be80bf1dce00c46c980591dbe02e401480230196033405f8ee7027e3ba42a0810d021600c46bc8d7722fa3b8487885790c3e115c2988370817f04fc77483fd1de2150401480230196033402c8edf00ae042476c8081017203e4018851f07ba12fc76d817d017e1a9c3738dfd0f4a1adc3a78eef21e200542b183670b6612cc32f924502a504fe1fe8ef10a8200a401180cb019a016476f805702123b6404080b901f200bc1ec813f0cbe1154773851f097e3b6c0be80bf0d4e1b9c8be86b70e9e3bbc7708db9055616ca25fc0cd00ea3ccc248d1e91e9638ba22ac03106d604fc32f83fd1de20f6401480230196033402c8edf00ae042476c8081021602e421d90931dde061424880bf0e9612fa09fc3fd1de20f6401480230196033402c8edf00ae042476c8081021602e407c84551dce04fc84983071dde0b940c290f31b7104fe1fe8ef107b200a401180cb019a016476f81091db202e407c866b027d11561fe8ef100b23b7c28f875087fb0424086810b1af235dc1fe881b08aa472c30f445587fa14d42e785d31aee35e4084810b021a206c2ba8ee90a8200a401180cb019a3b6405c80f9060e0c141728309214e3b8c13986e91b2236e477784551ab514d66bb8d790212042c086881b0aea3ba41fe85170a6a1d4477345758ae615dc2ba861e90370ff4086810b006235e46bb85d10a2e14d4773875121e23ba23a8c5410052008c06580cd00b23b7c0848ed9017203e41ea866b1dde1b9c0be8edb00ea3ccc8f481511c5d1b9e8f18dc08cd7015c0408185017e1adc18382e51b710ff62a080290046032c06680591dbe015c0848ed90102043408580b901f200c40178d791aee197c335866f0c3e3bbc0c2881b1dd20f5c8888491017e1aa437386b70e960ff46dc84bf05ca10ec3a882211dc245f428b85cb05fe174c18490a704e63b8a3a8c56309f20e641b883191dcd150601480591dbe48847718d630a811ae62c8823e8aeb19ac8ce454183ea38ba29ec0230052033406545398216042401883df07ba3bbc773909306d514de10091fe80b30434085802f1af235dc0f380591dce12f629c85410c3d0aae1728efc80b300bc0ef8059040638ba02cc0290046032c0668d771af20434085802f03ce044c77883dd00b2077c0f481091db2020405c82ab097304d437642ab8052008c065817d1db63ccc88591fe817309041558ef1005e02e429781e68557091c77180b9048200bc10081de84f300bc6d7421b85e63b62089c5370a7902e6058824101f200c40118029005e3b7c126824504923bc47718ee10196358c7178a1f05ca0bcc76c80b9043609e476e90df1dde43c47748d97147e36e205ccedf04923b8450f82f3006200a4011801d05560934778802f1af235dc2ba80b91dde356c20d91e108aa044a05ccedf04923b841268ef10aee3ba42b18a1f05e63b6417282451dc600a40118db31db612f477580bd017203e401884d3092236e435c83fd0ea20e6425c831908760dac7734a1f9dbe091477180290482008c06582491dc200bc544828505fd206e2b990f08f1f0f4c1ee83d91dd63b9c774808d0f191cde0f98cc289ab03d46e144bb84aa032a194c43b02890846125821084df145c1378edf04a20804779426f8a2e147c0d8cd7f1de1037603b8ee700ea3b6c077826f1dda12ec26c84070be23b7477181f700ea3b6c2f88ee301ba1794778824707ba3b742e980ef00b2016c0d88edf19d23b8404182250cf106c62f88ee30bca3bc476e80ef036109be07780771dce016c76e826f1dc6081403e878f1dca032c6c6831506ea095476f8ef1230632ea137cedd01de01dc773826f20d207a41018edf065206c603a8edb0352016c8ab867f0dd606c4911426f80ee3b9c772837504c63b74077805b03ee09bc67482031dc2) (ReplayFast.packedGroup 6 0x1a5439e868b0e2a0f348358ee5220e00fc1f983170d420e542e98cb51de104f609e8ede831f13cc28a4181807a091c2588f4b00d63b7c345805f0d1e091c86c8f4b1dc233a476f41538a5a41ac6d585cb0ab20c9c2c385148227097c2978ef2822303cc2f2868281f3044c77183e101f23ccc76d80ef1c5e17940888edf02a604ec76b4153858e1e1a09dc00d0281044677181fd1db60c2c06284b10a5e172c2b18a111c3d03e677185e5022209840a980cb01163b8409d8edf0a5e173c2e5907301f1054e776805b00c238bc773837d0f9104ee0f88eed04c212c42f281811bbe054c345830b1db601d409d4181900e1c8c28b82c70b9e172c76b907301f2369a0a9c1f1048a12c433f86eb04da089476e413b9c5e01bc1c1837d1dca36b477341118bca101c2028ee309b2137c7778edb0f32060418581531dbe04ec28b818f04c2172c08880ca831f016c02e818b8b8e38ba0a9cee30962017c12f852f1de633a42e581e90d5d04ee18584b100ae09140f89179031e3b84717808b04b633ba089c5e51af235dc07a81130a2e1354297852d1c5e3b7c7738405080e04ec77684d909be3bbc76d879901ae1ac40a4cf1b1dc904ee0fa837d02763b941d88ee907aa0c641b08d810d2a04d4036413b807e0c540fa900d00da3b5c345805d21f201640348360822703d46f585e51af235dc352840482231aac780847d0ab103e63558558817f0c3c76d40b984a60c3c85540afa17e3b6202cc0f50975005671780b3017602f402c801500d300b40468ee907aa36ac773405980be435200ace2f002a3b7c13091b31c0e14bc6bf4015816602ec05e85ac801b35e46bb8029004600c402c8ee7015e3b640878111001a0f741ed83d5079e3bc47778ee91dd643c41cf85730c3e19a42638261166500360578ed9002a3b5c05c80f9004600a40a98113017e3bc409d80cb001a3bac79982e71db6462c771400d822602fc778813b0a7a054c00a8ed7017203e40068edb02fe0d8a006c0591dce01a476f91e90052008c05f8ef1001a3bbc5da8ee3029201d471782170a2e35fc2ef872e829302fc77880691dbe008c01481e902923b6c03a8bb51c5e07cc7714149822614f40a980591dce005476b801d0026052205fc1130a7a054c0578ed900b23b9c00a8ed7003a008c0c58ee305ce3bac05f81e903b23b6c009826b1c5d0766089802303163b8c014910a817f044c01180af1db2062c77182e71dd6016477380691dbe147c29e8153002a3b5c05c80bf02fe3b6c03a84908317016477380691dbe147c089853d02a6005476b80b9004600a491080bf02fe3b6c03a87311c5e4844775411382a601a476f80591dce0984778851f04a609647718ee124420edc4038eeb0daa360488b90b30225054e0068eef00b23b9c00a8ed7087610fc776815301be4634775415380b23b9c00a8ed7087e3bb421d800d1dde054c0bf92371db5054e00a8ed700d23b7c16380151dae10ec05c80f902a63bc409d8c4682a701a476f80591dce005476b80550172147c0a991470cfe07640d48edc82a7016477380691dbe147c2cd800d1dde00c404180850fca3b8477490f1099615e48fc414980f238ba034c25d001a3bbc0578ed9022201a4778866f23ea132a034c069029214f402c8ee7005e054c717837b0316145c1b28d810d2a077c02c8ee706f607a4037418b82a638bc02c8ee7005e14dc0f0406980d238bc0a9c02f0406077a034c0591dce005476b843f1dda10ec0a4800d1dde14f405c802f00d2054c0bf8edb09b613140068eef015e3b64088810f005e35e46bb866d0c3e14ac0f3406980b23b9c1bd800d1dde00c404280011dd201a41cf869509860e9c39e84cd07e1054e02a86a90d6a360400381e70a2e1df20a4c00d1dde14f402c8ee7002a3b5c01180291dd61cc476d80cb02fe03bc7178149087610fc8c68eec8293016477380151dae02e407c8363031602141bb81139dd2418c772400d805e003476f825d03be044c258924a822702bc76c84a9005e003476f825d03ce35dc6bc8111021e044c0a48ee101060aaa0a4cd751bfd00360a9821b1dc6016477383291de2147c12980151dae061c22080b901f214f40068148865304ec10d8ee304aa14f4155c0151dae061c02c8ee7088202e407c83628437005476b818700b23b9c22080b901f212c410d8ef106c604ee0178083010a3b84774813b0aee3d1210dc4b1002a3b5c0c380591dce110405c81b18a3e488405f413b815e086a05fcdfd1b060d9a057c0bf015e3bc409d8edf002a3b5c0c180b90052095429e8d630b5a38ba05fc0151dae04ec76f82c71dc602fc09d8edf00b23b9c00a8ed7004600a40d883cf19e2032c7998e2f0f0e3b6a0d8cee3096206c205fc0bf015f04ec76f80151dae060c04080591dce0f7415580af1dc50aae129853d002a3b5c09d8edf058e016477383dd0363005476b81830172020407c8c46827709748a6802f04ba077c09d8ee30362005476b8183010201647738055017214bc778820307ba38bc3ab82799dba1a2c792413b805e04ea0d8c02f09623b8c09dc2010c05016609d80591855054e00a82c71dad016600a8ed7058e01620a5c1f51dbd04ee018836c821b174c2ea81b082130b1c76f4059803a016477591d502123b8c258803106da145c1b580b9021a420c7e88c2a8213)) (q (ReplayFast.packedGroup 6 0xf3c77881510a2e01dc770808b04b6032c02e8ed700f21ec403a4077801e3b7c0058e2f004a07cc12283cf09620dec0a8851724223bc40d6826100ee01e476b8da70112023476c8ee9030a0c64777866f0ba2086c2b186dd0e66084c0a7839880f335e46bb81871dde42946bf4077801e3b7c04183cf001638bc1bd8025048a07cc258807580a61d5c33b400f84ba003a036c13d0b6a482a007c05f004a002c717912b1dd201b477381fd001e3bac02f802500ea3bbc6748ee101f23bc42b2807701f23bc4012800b1c5e101c3c881811db901de77084b10ba6180476e4075801e3bac012800d01f23bc412f82470962002c71780531bf609e2007c025001638bc03b8ee700ea145c2978ef1001e07f40058e2f026a038a007c5d5079e002c717837b09621a2c34a90f90e7a003a03acef300ee3b9c01282631dba002c71781f9007a038c34986ef24863bc4258879d0ba648fc121807480ef14cc80c406d8a660372012cee3004a01b476f853304d501b60058e2f03ea3b8c012806100da3ba40468dbc80db01dc7708ee300f201b40128061071e094c06587f70a5214b42c18ef10aca1fe203bcee3004a018433a406d80da3bac771802500c201e40058e2f04023b7476f80770d16377c6e386751dc101de0058e2f01be365a036cee3004a018403c800b1c5e35e46bb80f90be23bc433a84071dc2092c0898edf035a01dc0f481d31dba377c01e868b0af63b6c26f8eed00da0e0c0a44077804a044c76f80bf00c219d477081ad0be203e477880790526088c03b86cd141e0844774906d0a5243ba03bc00b00ee38ba089c20104a214cc77940bf8be200946bb8d7903c203e477880610cea3b841258079032206b40058e2f03d2074c76e8ddf007a1a2c2bd80be804b01e40058e2f1af235dc773802501f217c477881c71dbe09340f081ef04a60a5476e81e9007a06a409b81d30226377c76d868b0af507be18c831521123ba20f0d05b0809071e02f820104a2407209ec3b1080904de65d8edc8227002c717837d080e137c77640259dce01e477580251dd2044c770808b1b1a3b7c0058e2f1bba360434a837b01be4772089c209004a3ba4773800b1c5e3bac1bd81371dbe080430281131b1a160c4108ef0826f01e40058e2f1bba1c9c876807783ea201a012cee71dd60f3c0058e2f06f6037c03c808d1b1a3b7c09b802500ee071c770407780f2002c717824f0cea0a6402e81e91dae3b741638076804b02346c68edf1dce01e409e8ef104aa032c01281e11dc215dc54c8ce683c30f3c0058e2f06f6037c0e3c24916f504de0468d8d1dbe3bac773800b1c5e179c09b8ef0827b002c7178137849a07d40058e2f01be4832071c37b23e101e603c8edf026e3b9c28f80e31de2179c36d851f1de2095428b8d791aee38042e541378a2e094c06e40e380f23b7c071827b026e3bac1468309001638bc76e803d03d20dec13791f11dde1a443608d61017d038e03c8edf0a2e04f40e38ef10a3e3b9c83680e31dd617c46d4906b1bce0a4a071c13d1af235dc071824f0c19038e06f813d038e3bc403c8edf0a3e3b9c28b906d1dd2002c7178ee101c607568358ee481c715941f083d9007e0e041d6831701c61ce42828d7a838f179c12a8298827b01e476f8517027a179c13e8ef10a3e0374773413d827a06461298294827b01e476f8277026e3bac1118517001638bc2ad8505027a3b9c1bd8edd03de06a401e91f1038e1b1c349413d8a2e037603080dd019504de28b80f91de2147c773878d01bb00b41b640798a2e09aa03bc1d5007a064203ac22504e1012e1298d62801701d476d813b1dae01540bf804b1dd6037c03b81e9040a080c7718edf1dba3e0418582c7236a1b4433f90ed21061b04375813706be09cc00583e50d4d01de03b8ef101ba3b9c6d5802100f1037603a800d01ba020476c817b02ad037603a8edb02763b5c0258eeb01be01cc7718f81079e05fc02a9147228a0374437832724423b7a06ec04b1dd60dcc8a98ee480ef01cc77180771dce012c77581e11dbe4884155407780963bac1e980731dc63e0406f80751db604ec76b817f00aa0c2c03b8eef09a60d7c36186bb0dde1d5c4fc808303e23b8412b8ede80e703b403d404ba48203e4778813b1dae01d476d80ef01ba3bbc1ef8edd02fe015402d84b11f02012c03982031dbe0b1c8da867f2456451a039c0f91de204ec077807300420dac713813c80973e0425880f91de204ec76b80751db6037477783df02fe3b9c8328441003e012c61a8ee521660c5476f83670406145c0f1435f89624962194c00d02850b9e1e783731831078610180751db60d7c77483cf232601ec8a98079064e3b8c0628ee5003e00843939145048e17541b981e10e9e1cec35085170eed0aae77380751db60b9c76f851f1dba456433f86eb05550b9e10182e70dd64514193c3cf00f6454c03c80c51dca007c1b9831503c2145c1b042e780ea3b6c155c30b13f1097e0c38d6880d709ac6bc8d771dc601ac1b8845103b309740f3406ba1a23bb41c280df00660c4c18d83231dca3ba41e6806b03d2447456a8ee11de2175439c406b86363b9401f83231dd24344776838501be01ac1f985d51de2097c0ec426b840246fa10dc1f309622de210bc31b09620fdc2ea8dba821b3b9401f838503e604341f991ee83b3) (q (ReplayFast.packedGroup 6 0x17842f180f683af448439441d582fe1b4a0e9c4eb0c7217fa0e8c52f1a75071e0308afc836f3aec1d58eb8830b14447c6415182a2061453b41b180a2484c1aa41af918a0b4447b41ad8072010c0228e80835737841b541a7803e00bc096418b84ba0bfa0c2c1b702a20ccc536418180a2363a0a8d1a9036d052e42d893d022e22da0a4c80d22e504f610592b8827715a438582e8826f0a2400841358206055a089c0e5009a029a086cde106e104260198219043e096c27f40f987d6175a071c65520dd037e2dc80ca81bb0d2c21b40bf8b2e08fa05ec4a118c502be25189dc810b00c4010812a80f312ac680407799da12bc68240759a124c24694406f8c461f6a036c35b0a4d01ae58083811d8901a627c84f30ab1018e03f8243044e19e2015c4eb0fad009619789c2802b104c86540138552047415e40118b2a1452007c27f0621003609482bc801716242cb82b2800f491c92e40058b2e2942001c2550bd20a5a000c0051dbe04ec76b8001000e000c76e925b1dc2080412b40038016000c00080071dc603dc1238078800b000c000800d04923b840028ed902f6443a002c13b1dae0b1c0038005001638bc06681350cf900160058e2f0296000405e80128007000400380f11dc6090c77082471de209148ad8ede800304ec76b8007019a002c71780010176018c00180251e65000e000800b0056001c07b80051dd23b6c00a8ee702763b5c71780691dbe000c34586ad1bbe2964836843b0a2e00443c4400582763b5c00583d907ae0012001cedb00d23b7c09d8ed7001638bc01580071dc6000400a8ee7019a019c00780031dca41ac6c2851708763f44841878880d33b740058e2f00563b8c00380cd018a3c94345868f00d201b477040698002005477385331421018e0158ee300164804717402b800202ec09d8ed7000e03340058e2f01ea3bac012d0d5002a3b9c0058e2f07a20f4c7778ef10a7e01aa00ac13b1dae002c1e783dd07b63bac002cef1002a3bba000c0011dbe0014009c1e902763b5c00380cd018a002c71781df03ca3b740fc8ee301ea03c42998eeb1db63b9c0158012800b04ec76b806900ee001c03480630d161a3c09d8ed703063b640008edf000a009477180cd018a002c717800d00de3b840368edc80df443c0cb90cc80db06ac107406980023b7c0028007019a002c7178053097100166bc8d77010602047708ed9035e0bcc8648e012391000609d8ed723063b740d480010d16377c16381d08003460c00380cd001638bc033806300020012031c00702763b5c0bf8edb1e66061c77780cd001638bc616806f1dca47a41c28ee71ae23bb2002c0631dc6460c09d8ed7000e03340058e2f00a61d5c8a386ed159a1a2c33f8005087601bc0e9835b0a2e069a031c13b1dae001c066800b1c5e03c476d817f0b59009609d8ed7000e03c476d817f01ea3bac066800b1c5e014c3ab86ed0d16000c01f806f06c63b941bd843b1b0a3b9a007c00b1c5e00fc00380cd0016019c7174007800e3b9c0058e2f001e3b7c0318ed700c243d477080250d16377c679406380d20ca2012c06900da3bac0038ee7001638bc012800f1dbe07cc03a806280d301b477580071dce01840058e2f004a003c76f81f3096243d477080690a2e201c6ef868b010a11346b68eec810b003c76f80071dce018487a8ee100d2021476b8183030e3b647778089089e11243bc80ca80d302140368eeb000e3b9c0058e2f004a003c76f80691dae061c77784491dda41ac086406980da3bac03480071dce003c76f80250962002c717844d08a63bb4777838509a241b410d8ee90e760fc410b9106810b021477080071dce018487a408580da3bac03480071dce00940078edf048a002c71781f30962014c041917d228e145c1c581d500eb00fc1c091f080db03e40038ee7001638bc012800f1dbe07cc25880750a2e41ac772803f00da2bcc399406d800e3b9c03a851706da0c4c0368ee91de2018487a8ee10aca01a46bc8d77072a0e9c2f5840480ef05fc76d407580da3ba477880071dce018403a90f51dc215940078edf035a01a40128245001638bc0f9800d100e1b3436a8a0f0d461c3c10985af05ca174c20283a7072e053c0574075800e3b9c0348061004a003c76f8245001638bc0f984b100ea45f49114075804a003c76f8245096201b47748085001638bc0298069000e3b9c0f9851720d63b9401f86ec80db001c773832300d201840058e2f004a003c76f81f3096243d4770836b20da145c036880722f23b946ef803f0d161cdc1c18eed089a439476b81871ddd01a60038ee700d201d477883d923dd01d60038ee700c201a477883d91dd243d46e78a5880d3001c773806100d21ca2003c00d000e02ec03b4007801a35a4003800f0211001e0078edf00ea3bac06e800b1c5e00940f9824503ae377c34586d50e1e360405f84b101f23bc40a8837d1dda00340338007184e0d9c76d843b02863b5c0c38eef09ba44642e9865f0b6102fe006807780ee367c05f40dd8a3e01e205fc0dd07aa0f6c77480bf1ddd037603a8eeb004a003c76f8245096206c403c40bf80ea3bac0058e2f017e0ddc3c89203080502fe03a8eeb004a003c76f8245001638bc0f984b11e9601e607c8ef080ef00940078edf0016062a03ac025001e3b7c122800b1c5e07cc258921106f6) (ReplayFast.packedGroup 6 0x3184635840f0aed0cf619e880e8aeb16248a4433d817a009c2ba833d0a0212545618b91054616446978c7a8b2313b410582e902761c242ce875d18f244d42a781bf14d515de31e84ed0416359a2bac027017a15a632985418c42416a057c495015d0f4e1e99134804f02f40138c6318da150486b8b208a83194c5fa8c6d18ce43745608b8d0ca615042ba8c6a8a830a8c276820b02760ba4249859b0e12319456284b9081e3182013d15d004e006424a881f17220b54535849b094631d44ee883b05162ec2013c0c318da009c60d40c3892a31fc0618c1c8a6b165c051823c8a03125463b43d387a61d8a25cc2a30c621dca238c0191762307c2384261803235d42cd826123f616f21a8c02f25c10cf624a8bf6856b00645d8828b089d08be27c85bf0b05074e25c8ac4817b02f462e849518b502f624b80bc836f22a40e189188193006428040c385a62e42047c2cf162501862df8d7480bf0d0c218405d85e6056202dc8f71242009e16988c4804706dc71f4019867a00643ee820f08fa15da00cc7dd067a450c3ee8027067a188486980c90186008c00c805b00ba11f43e484d902621ef43ea83510fa215a42058f3b056e0ad46b5883b0a6a1514131808f046a02a414a87bb0b26153c11787e10fc61b940e9405d80b60cf483984ca80b71f7419e805b0c1e0064011802700ba45c4095826f0fa23cec32080610faa1f248b384651ecd0176327833c80b71f7419e805f00b6008c00c90af08fa04c43e487bd0faa1f441a8805d0b221edc2a08e55056e3a2a2c8c33d004e018402f805b040e153c2aa827f22ce1f843dd81c31fc1017619e87bd004e018402f805d00b6457c103855504fe1f843dd81c3190115e61bb8ff6865713bc19541d5807a075219ec33d0aee382c65645778fa212543ec433d8f6612643ec4315862a0cf22bac5891c4915ce0d0831086a345dc1a88b348ad3018402d8e4d1eca3d7c1bb8e52897b049c25e8e168a8307ec0fa8fcc8a7f038c159453d8b1e389229cc3771f8114de1ad859d1d9114d601390d3018600642a2917b1b4914ae2ce92c08a4f049c21c4511814602fa013c7c5004e1f9c16987c089ff102c31c84eb066e0e22013c0c9004e0c12270c4eb06b6141c8458df0804f1f048b285550fc241cc8b285550a9e1f24030805f00ba009c00c87dd228611f48b383550fa20cdc8b744dd83e239fa26ac2550ab513462c88e24898f16742eb44bf80a24b1225ec61d086512ee12c83f087c716841f185d688bb191c835845c87bf0f7c79f416182c205940b18f5082c300040b08f1287cb1a244ce43df9f36059c0b08efe87b303ac18843d38dca2dca19fc3d307be0f6481f42e785ce126c97742e79a0a12546654045875e01141b9831505ce1c5c19f43978c5e0f92040c081072d061628881851df60ebc7cb429781e20c3c14b44b989c648ec27044b188da25420bec4b102fa060c7be44b19e0e3dd20bfcd8b1cd205fc72b4491a3ce34e2233c4671281106e20d89eb093e328a22bc2f1238d07862f880f503c236d222ad0b71c124ae2229c2cf1159090e42f81171175020e0418243228d114607a8406848f11ac4904245848e0912227cbc30621112e30e8e16888713ac7a14441a1961864637443f87060dd472743cd810e08da181c30304a6487a1d5c9bf09322fc2067c0cf225d025e1d583cd012d10864a18861022e22f220dc49d094a281a201c9cb0946126c4e843fd9432454c6f783ca823703ec08d43f78402472411b43f381d601aa1f8c6110c12185c30e87208217042c0a143e58c6218ac5e243dd8cce18f45f643dba62e0e1a1ebc3ed07d2325a113c4f9044d0a660fc829883af0b340eb43d18c4a470a1e7c65715c905ae282816a813f141404f400381ea000a1dbd0ff08410ec63378fd4875b19546eb439f850e352a089c171022501fe03f8e468733104c830439787b62c5a1b3c3d318450d9632091da84cb09943af436185ba1d021afc31b064a10da072c0e51bf10ca690b905e81330bcc06290bf16d2040c04c406b80d62c041be837906ea3aea035c06b06520e0c1bf8ec2865340941c28eb680d701ac813432788fa1382191c25d03c90c5e1f085dc85cb4c5c82742ab8b2242ea14cc25705650a4e145847084f3168c84b42718b4631f48f5426f88fa10ca135c5972175097e33187a30bb5096e042835284af165c6df42558c8242ba127c6251b39092e31a840b08861d248fe406b80d640d2123c2471a9a16a46a942478b3e168c6a442459aa2355c2ce8d54844f16fc6fa85830b162a1a10dc4eb23d634946f8402b8b4600aa10cc82525a624e210bc45d02022e9a109c1d9040d0846289855a841f2cac84641f98b1236fa0c7c587031d07ce151878a83df1da46f841df8386417437a85fb0a11075e16888a6811305dc0448c1303e648c40eb81f304c219bc0bb817b0112077c26386230c4a196c3138b3303620f2a0efc1d702f605dc312865b0c4e040c3378261217e0bcc6d09213073d075e0f981d704c219bc0bb8c1302f6040c41e8089060e0bc426591b303de36fc32481df0c3e111c5e884e683e719bc263817b22ea304c337817702f620f40f980c30b362cd4852918f0b12101427384610fd107ce061866f0c4235ac0f7918f0a9e162c6da831083df19bc6bf80e30ba1077e8d08de50092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264227ac4f509ee00d2369c4a313c11b4600e80a88d9b104c22f46c7809210da01ac12900691b0e24a849b18051b0682a8432806b048401a46bd894612544fd46b1890202ba341cc53210e3152211cb2d059e108a33fc62b015e20ec23082630c9a0c5e332879b09521a1c18b90e68bff06742e7c28b0621170686781a08b6311dc6e845af87f2139a25cc02516b1113e97c8916885b2a7441d43a9814605da1cec20b0ed90e4649081358b5e0ea470581348557009c49141359222125448a40af833644cc33c408f8b82032a013c0af011e009c329925720e604d423e834a826b04d417c82aa836b06d410f42ab8ca6009c057808f0aae495c1ce862501c62a3c21686530556222c4548391059a12e45c84391838629545228a6b14d229bc53282a10c7a0e42216c5cf14d90e76093867f16b104d60478027151e14342ff85b1011e18fc05780270c4a194c152839d0a7e04d4227911b085a38aa2ffc0af0b62009c31292548b63023c1ce856d004e2a3c047456d89861a82286c6b111ed10e62618d5e873b009c353808e851f0a3c8564391841613b489883910ee214342b6408f9242016c17c808f073a057c05780270ca6093c1a5439d815e023c013839d0b62194c5c9824f0d790e7621c808f91be2464047839c8b630b3c454439d804e1894057845b0ca63674071839d122916b63858e04873b18946628b8f073a12e42d6849913b516b6151840f0b5a053448e84ed041617fa2d6c9d913c60e44276820b0ad912e624b8b8a873b125c55f408f804e1894057805b198a116c48c85b1073a038c04785ad16462a7c58f8b2511722c0c207913109da12e43b8439d8ca613443128d9d0336049c341839c8a7f0aac312853e8d7b12745c54439815e009c21c884c8bff474c2ff44398c4a194c09385c709a21974159858f0872120c20984371d6212fa35dc28b04f6032a35bc8c505aa21ba35ac7590eca4bea359c4130ce90ea61d4884c8cdb19b44ef849313b919b624f8916815f02bc1d4c499122902be057884c86970d2c252849f18bd0d2e4ef849d13b106de2cc90848193013c14d40af86960be40649073004e02bc1d4865306960324093866d0a82222c697831104c6237c48c891d036e0f4a336c0c90ca60d2c1d485410cd902be329802701920ea405784790a8234bc3598409123222a448988c5123a202444546b3804e03241d486530c4a197421b83c102f218fc0578d2f241e438430f90a30a9e1aa6354886e815f2d4405746a991521a8e16688c48753009c35483a9023e1a8c5a040f781ee199a351c0270d520ea4092834b0ca61894959865c87530d2c0cd86a28047008c7de83a9075e390a357d0bf02e91aa601380c9087211f4351467f9d621894907863f0ca6013c1a98af1058239e2336c1970d290326013834b019219b433f86a902ee047c85f46a9804e0d2c06481970c4a0cf434acdc50ccd19fe1a580c90136021c333466d8ca6189432e92a90cda10dc1e0869302f519b632986250cba19fc20b920f078219b233fc19b0a8a05d41e0919b086d0326329834b004e189432e80c90cfe1664354811f0d2a049432986250cba044c95946a98872120c32986250cba104c21b8e61097f42fc9634439886610e420b8415217e12fa34ac7cd16821a4e0cb86668cff0d2c3e684708cdb10dc359843881930d2c01386930192183c1ce811f024a066c354866d21cd0e763298545086e266c53390e7018a19fa064c6950ca6189432e859903360e7408f8125019242fc215817720a2139a064d1330192194c17d8f8f0c3e39e489980c90d5e19bc8dd46af8336439c354d05116811a56093839da266194c17d867f07391a4e013834b0ca6189432e9215046a20ea1a5c8f7004e189434a834b05321aa435786928d531a5495a802686971aa41a546b38826120a34ac8f70d2a1ac645486af85962312354c0270d4f11f483946958696009c0938695254a466c05786a3922e127448746a18c7e357a34ac47d097912fe25f83528d272c9c24e8b1e86970d2c531468f9cf206aa33fc6250cba4aa433f85e30d072e240ba439d8b7a178c1ce80ca8cff10cc21b84db02f605d41e0804f1c2242fa1a5ce0b004d02be09384371b2a4bc41a586090579009e01382f9015d030e061884c8b6f069c15e4135826a38aa057c0af1221113e2db84c32459006600c844e8cfb006491d4679803242f209bc019026d16f600c85bc8cef00648d0467580324c1a06fc01901bd19ae00c912a80b3006402c428980320a22334c019183d199e00c8bb08cb700645e146198032386a306c0190fe9182600c8ad88c0b0064565460180322cca243c019090d17ee00c92308bd300648d145e7803243d22f2c0190d79178e00c8e188bc30064394415d803205722e8c019214d032e00c80ca806b006401a4501898619c2061c117115102be06180ae83a70064260847b03a5030e06180270a0218842e885db84ae07e40b545d1892a128462e45cf972a0b3459445c78c4e038a2dcc20b027516ce00c90e700b220ea19ec597210902f62c79084804f009c05e833d0ca6495a2d8d1370032163c1fc90e7214e19bc2f945af915216b616788c4811f023c5bb45a18ca613422c8c6530a7915de27c8b96867b02f4013833d17ea319c6318b8d0ad22b042bb92f918c915de15191431a5e) (ReplayFast.packedGroup 6 0x109a0dcc26107e602bc3e282c912f1005e1cb82610c9a1e5436f8017037219fc8eb833105da26e2198c9c50932301a176c7f10cca122c4ae41b9a3ae03fe3f088d4802f0e5c13089850c9a1e6c34387950ede1b7c1f1897913862d2c276832f066a0ce41988b59211a0a743c580ff002e268424c8aea802f06e400b40ff9392126460540179c1a082c70282ed091e0e4c07f8837002d0986236895511ca232c448894b129e0a8c105859f09da04ea0a4c07f0c960e4407e846b0906052413091d72515098613082c906af47b469e42c9872e19343ca905d10722512130ccd5093634c20a4c6070866049c0a440fd81fa192c1c8807f0396297413082c906ae122633f91d70912128c42e448993ea1264660435786ae2edc24a8bd286af18c4326879520ba1b7c3b78357094e20e46008ad70546082c70282ed091e331a1abccd5092a345a164c3f3105a1e5482e82c911a2235441c88c885930fcc416879508b20d5c1644459905a1e4c82b862b05a61a0a1f9c70f11b618c4326879506ae0b4c62c43578dbe417441c87d684c311cc3cb86f50e2223244718945041618c48f241cb8c9211dc209913d073210c4090821706d2072c1308300858b189c0e3867484c3189c71d85e8839744e40e3908c81fb192432580fd090a09840e591390f0d072e13082b301fa192c56881cb072109864f780fd94ba104c07e8d95024e2d643bc82bd25e2438496340fd80fe192c1c880fd029311648eb8a030926126450540fd8826192431384610fbe11d47b48e290d82233c44a896912ca25bc1978121042e167c1ab814918760da4244820b0bd2239a03fc0fd22720ad403f86530c96120c1308e250b3206043e8426180fe03f489c81450c960ad424180270fc618c432687950dbe0be408c82b50ca638942cc81810f923e2416282e9041b1b0c4714181a11a181c02f87e681fb01fc07e872f054a191417e8e3b0196194c31381ab004e192c84285990c020604106838f024e178c04d817a830312040c083f309cd0836013807f01fa1cbc10686310c9a1e6c343875d04c212f23aec2d311fe1264425472f85661f9237ecd9507571de41a18b5881fb01fc013820d01fa0eac2d6c8cd0813125446443ab8c6219343ca87d9092a239c4ae907d0fb62b82164c2d312ba125461840fd80fe03f431382c9071e3654093844b097a421421b859907820eec0bd84db0b790e3e4668499108d0d8e4da849917910b2603f80fd004e0834318864d0f361a1c1b18261071e18c4326879505a60b2427688ff093227344df840f03e509863138d95024e112c1309085086e136c2cc83c102f50d8e25e8363071f0b4c4ea849918850d8e318864d0f2a0b4c16484ed13860cbc218840903e60eaa164c9d3093230fa106c46d11960b4c47e40fd804e192c3f1848301fa072e3e886e90c6219343ca905d0dbe1d74945883920a61f5207ec4bd0fc901fe201913905f20ad434a828b0622065c4f784030c8a44e417d82f90d2a0a2c18885e50232065c099807f019a009c15a87e30876104c846829d0c360a9c15487e906d21df43db85430582072c217874d138211641c780fd0e5e1fd410585ad05d103f6318864d0f2a1e6c3c986df0d0e1bf417582e907c60b240c180fd041a0d8a3f4c0350581100e32286530fd2100c3fb8181054a38ec32282fd0982194c31390850b32180427285e5229506061528627030238aa3fbc2b313dd100e3f48ac70c8a192c2428403255e1e1e3bc803106d21e1a3fac999093e2ab23f4c4130c4e1fa46ca8127086e1de4329834325b51fa622d87e48fcf0a9c01a80dd0c111f963de89ce8fc711d42d347e185a6241a3eec2d315e91f6e36f90528fb318c432687950dbe1f5e91e88e320a631423eac2d317dd1f2637487c924a6082c36147c98f92082c5fd849317f91f46931849b16d91f3665e8cc88f934a3466647c599c2128c50b47c19552128c4cc47bd85a6211c24f88ce8f77259424f88588f6f0ec468547b38efa423235ec6bd1275171666e8ad320a62ffa2decd750b8a16f23d8c8d705aa22023d2c1431b36105c21947a38932257a3cec9bb1426267c82989c68f331824846446788ce25423c8c79113d227d23c8c4a3094a32423c7c78f13ee127c667478f8936128c50345fb8cce065c2fd475d85a62d9c625462d8c5a1d7203bc077095a33d2099c45702660af23c6c8db05a624323c4c789173e12845d54789893a126c5cd478788322e9a3bec61d05522e9a3bcd08d0582048c304477792021dc624d88fa8ecb1d94169876d9192128c42347658c96410425188fa8e2f26ac2518b7e8807100c16987171756127c4d745b7854e16da36ac6d5173612944d746d5894612844d644f78daa128c27b45b9854616e23aec62f0c622efa3abc2d312091d4624b849d1a090a46311858d210a0a423a7cbaf094626da3a5c2cf11a51d2646b82d312111d0623a896a8e7b0d1c15380348e77235c16788ba8d6718943594739894a12645ce473790d20b3c43347338c121cc601a82bc8e5f26d424f8bd48e534b5c6274727894626ea38bc4a313651c3e5f08c548e170b4c48146ed8dda2eb2384cbad094626d237ac47312751bb624a8bc88dd34c0c56746e7820a04b2372c4c109c91b76311859321091b6e13f883a82bb057427346d594e212944c944f78942)) (q (ReplayFast.packedGroup 6 0x6433383fb01ce3de4337912514b236141e2448b8ea232642498c9e88e722ac1cbc49711610b2616484a5072d116622c89a9092a269a22cc4a309322ce21e1d05d0ede20d41e185668807265c24c8a8487332edc25189bc86c72c6c92f43618c960a421a6c7cd197a1bca1a3ca9300fa08fa164c9a5092e26a2161c225080500363e9800d057a2dbc1a6860881ff164c7d0405b884e0af2012c0ff004a016c16188c908e62312161c05b004a1184161838e80b70b4c02d82c90049016e169834700b6212c5978137094a23e21a3c02508c20b0e25e8b2e80b70b4c02d42898512129424c89288513215424b884e83731164422405b9206016c0dc85b108b60cbc48688350eb20b54167905710da229c00b910d1209016e02d80248397071c3be41b9804a072c47b405b920211d447b4025804a016c16e88c280b7009402d411f890a2e9a050c07b14322834975405b8c960d8402d409f824a047c144405b85aa21b2012c02511aa009402d809f01420d1c1cc82c3165e005c1b1848b0f3606e4343848f0f810d8e1b181370e2d123e3a788c90a561c9a1ccc55305850d8e4d584a516f90d1e0128b2f00b60b0c050809f0eda1f4c2d88399068e1e62161c025165e005c050809f00b6122c3ca905d0eca16c4197883506c506e623b801507e10286012809f0f7a2e1424f89aa813f009402d8b2f002e0b0c701809f0142123c51b879b0f261a1c82b88c91c06129c2588495179e06e496044b19552125455540a1813e016c59782c31c06005c012848f146e1e4c82b8a5d096212840508ba3174246045d244b197662ebc8c08bb6894f380c2588b7e813f009402d8b2f0586027c70188c9094212545ce85910601027e02d8b2f0586129c70180250aa6027a253c62724aa168418042c3804a0b0c3e8448ba16e234a243d0bf191d027e04f86ec83732f3c2ce8bca804b1f8425c82d300b6121c0128b2f026e122c48484a723ae06e225cc48b0ec9090e1218940894f116c4e7448b85a6122a247c647094d122e31884870c9a1e4c82b8795004a016c59780170442122c24784b1186e443461744b1892a31048868c48891f191c24784a7898229746af448f8ede0acc24784a709362af4626813d17e5129e24d8728891f2aec6198c2f027a2fba245c2210b2a20ac80f8779068a2bd2244c3ed098d121e2a980258e1618c43268795004a417441c813488ab082c22a4025978e2cbc169863100b61c2c25c8467140a00942d8405b80b623543f0805b965e005c243805b1192423446588d3053a102c87e448785a64a8402d864d0f2a4a845978017090e2dfc5c08b87081613bc3c5829d2119121e3ab84ef11f623f420581f314ba23721f8c739135a125c4d8405b80b60b0e7058b2e80b70fc41c7864b00b618b432687930f361dac1698757120e23f4277835b0a4a0b0c340840f11fd119e325904088b31264458413798de20a427a8d06801b204c09b80110c360032225c371064a10c2213c61d0fcd0a3e2c7828e87bb195c29f42ef85f21a5215dc62f07b909c63198270844308845ac429784a60a5a11ec2ef0975034e32c823f057608f2031c0d300c5065606b81948807036438c43f3a1d63ca209bc7d3026d0cae31c832a87e3005c597439789322cc21c9c0511b450ce66cd8bcd0285029e160812914ba09fc1cb80a6859323ec23988f684433654302401794ba005c325839104420b0413f8275072e0b0413f82750f9e1524053834f1b4620ec24283f084eb013402483f7040d029e13f82c11c1604a419c83f721f6029a110c01705920e4c050407f8c92186c03f86088143165c160908d054e09d46d180a1047e088411e42758a6a1444110c27504410e5e34b91c906710b26164854907260d3c846861b0c3a1d94413877906d20e8419642c9872e0e4c3258481002e15241a78391104e0b243b283f1a11a186c30e82c10ef2048c1f88338859309d416443978726192c2408265002e15241a7908d0c361874160854d07220e5c3268765104e1e6c3bc81230d0e0fc419c82630e921e342ee856b07d224ba1f8c54d07ee14cc101832d076a01aa1c9c017058204a41c9833907c709d417f439383ba0bfa19cd08d040e286483a8237018a0fc2198c61b0c2217342a142c985921e2416987710b4d0b262438764855b0cdc19a8924802f15242a6801684c3129449341cb88da23f20dcc9d7094a309207ec4fd0e61005e00b864b03722dac0e580fd08ce19343ca86df0e922974164849b09460984358879c81fb072c00b81b916d6192c1568a5d06620e4407e864d0f2a1b7c16484a3085a1e72198d1390c921e3c3bc836905db12143d942c98b8a2eca0e5ca5d0396005c0dc8b6b059219343ca86df0582049c3d1879c8397005c0dc8b6b0c9629741c881cb0e8219343ca86df04c2127c705879c8593192c2588390855b005c3a4426195de34e45ed9053181906e60dc9139056a005c4af849312d506e600b8261055a12540dc42618806005c1648a5d04c10b263138d95024e1de4225908525e21662130cfab04c219340dc879509321b7c3ce42618962009a0dcc8311889052671d82a51c56048435940fd88e6250203fc3690a85005e07e807f02922974325839104c2005c24081b9091209848eb88d504c2475c1cb864d0f2a1cfc82e845918a20cdc28385f90fd6) (ReplayFast.packedGroup 6 0x368c010836b00b20bbc2d54059a272153c240839100d6080402c45ab948235948dd453783ba032a269c54f0425123652c852d0b0505fe09c803d05c61c4473b82750a6e05fc26982c71cc90dfe1bf8e9907063fda1bfc38506fe3a4a1b2d04d1956338c2468d3e803700e431380e3003600e42b08393031d006e01c86550c4e083c84682c10726193c23f861d0c36368c0c7801b0042156c2d5819d011e0d922d5c0390726063c2ad82c11b460084107908d0c3618743278a5d0caa189c2d583648bef04e439381e1004607b453a849514e116ae2df90e2874729642968e2284eb3afc8c88ec6807f00fc1638ef8808b210425188728073011401c82751c4244ec16042758bc600e62db80450072042e146854d042500e652e8039041e09943a785b7043e1adc02282c10a36042c5838f9f03fa2192085c98d08ad00e63a785b7043e1adc02283090562120423f864b0a96154426f86ed05820e4c0f1869f0b1e177c2f68da3004200dc1b783a30072222c085822a80730b046d1803707260c2415881390bee00e42d5815104e91d5e7448fe306f63f7a3a8c05106a91ade02283110d6e42323a7c0450e930e7c11e908c8e83067430c46ed89021bb4846473f90de248416a88c48e5f4234361c2a704251a060f48309246a163c1a782490d021afe0fa82c722023e62124c2491d351a0673382c70a6d09267fc8381200107d60fa8c1505be1c0c34880cf1e420e04791419384920934754417f82fe1bfc38086ad0d7e064c34045ab83e207d42d541fd83fa07c40fa8eb283fb3a6c0fe8ff08cfb19f474d46b78c2e115e2f68e2480731c9c01c803f08ad15e666f8333195104e62bc81388bef423430886270c2e297430e81b506120ac4187810b0456226a022c5f70c4e011484682c10c2e02c6308861b00921b9a022c0450c9612040d585b70162005c16091391b46014480f859304262794187815c8cfb3fe41bb8ffe816301140d5864b0abe12041608da301620084028836b0cf91a0e06281a08cfb01ac35b453785be305437f8e5f181e39ba278c4f1058e3dec7b98d871ded14ae7d78fa51b0e3c52278c2df182a1c0c78b848f8d22033a22bcf211e56159479741ab8c96156400b856081ff24844c38953128625f431c840b06b613bc2ce880280b301648ed4045808a14ac4a140b1a11a184430b861d058213c43138da300360084028836b01fe3c0c188867d2249020629881aa808b02c42f180b10102156c02285c905f6172a085c48f00cf07f40fd81f51f8901162828309211a0a9c05881e3041e185c16082b1021608f4253847f1b464584010803700a201341b8845700ce0c3c878853704560114114802303da288229bc731091f036c39f406786e20e8c03380450452008c0f68a7914ca29ec29b8a7280cf1cc403344579e06137c18840459d063a3471b8e7b1d0e3a0428f804482c707ec0fa8faf1e2a3f2c7e38fa502c636c21d8ce851d1a159473e41e19d063a1c1b98e80807b1c943418039007a1b0a040c0b101021d0209cc72f1d31020652e908d054e3d14296852f0582368c0268051006e008400d8339041e11fc2a385170c2e0c2431382b108ae0ec43f980270cb6123c878831103c21d24011813910e207b404047498e4a1a0a3a0c2c11b460084846861b0c22185c30e80b10c4e0d9239fca6b092e29921b2d0b506c902060408e6d1d1e38e40498e728273396c7358e831d0a04e4745473986f63f2a398c1fb03ea3f3c7e185651f911cbe74983731d2916ae2d587299d6a1594750472781b61c960fa85798af20e041bd8ff48af315e47fe47199e3e0e0478e403b807600e400047119c7e39141b98e40810338e474c80d501011c2e7f387b51fd91bce7538ed50aca3b322d3c4510b4d1ace75583731d59020672e8e6d1d2a020474e42298e4a3a5a096cea304523a02058c20f0de60c2452e84cd03d20ac409684df062204cc1028201211a0b046d1810b006e0134359806785c61bfc3818ddf0d2215ec03380cf01623c2c77a91bd1e191ace38586bf0d6509d67518ec10aca3ae2096c2c1025a368c010804d211a185c13a85550e221c5e2cc8e248e2343c41e240db85c61c0c3488067019e036c79883771e591c3e1c083771f251a0e17187030d2215ec06786828d6705fc17186ff0d5a1a04359819381a2064a096c5550dea0d54018812d05811c2e38082e28deb014416046f388fe083a376c6171ad51b0e01f8f188d6738c471c8a951c651ac67698ecb0aca3a92341cf1306f63c42340ce591ce62a54734467f8b3249fc1e2462fa0ea04a416042bb92a6262c15d862d8b3e425a1d9c62d211a187430d82a722721fa419683b30741029628d85cf014918b621785131c5616641d28605885e016e1a1805a8bd325b423489528bc7283416045c5869210022d3c36f00d501e632080791732068487144b98c06423489682c080f3189c71d82a51c5603f425c407580f201d22d0c61b065903f630d84fb01f9159e277859d0b7114fe251849510a914ae25184951401114622891f3062101d667b8d41096601d203cd30900f201d227ec33708160e2227ac73d21191306053800d0ac112ee868832c801b458c217800c897310ac30f44a7a2c60e4e1c982c084eb09fc1608a5d04ea368a247c6412286189c329833d05f242341d2861d0c36))) (q (q (ReplayFast.packedGroup 6 0x1b0a034c06b0aba145c29981fd049205447ed8ebd2066406c8ac824d01b2366201fc91f121e0fac48b40238b06166200dc01b004618bc2f1828b07b1008e313802301c601e4011801b007e1bd40528813211a297416091390c220a9c0e3873d0c1a156403482070622089c04185c080d3156403482010516023c2a140b1898a025c4119044814b00fc00d82c1085e083a04bc0b112d60fa4495403f80f2008c00d803f00d242340c7861d0ab210c484682a7058204a489c87330c22187452e8655090638942c58083040e2904246832d0ae2150a041c5ff0a6d00fe03c81e90046195400d83090562192c2a78d2f211a2974160820f067244e430e861b054e04a423e84010e66134c1d68d6b04020a6c520836f06960cb40ad81390ae200fc16381e10326349c8da40798046189c07180230582006c03c85610d5613d40c7407980360b04094908d054e186c308861d14ba1954313820f00a610bc0c783ad1ad6156c056873300f2296429683f30b0501e630d861d065a15c490d403d8b82438a011c01b007a423416080ad0c2e0a9c0948e250e66008c1a1873d0b32042c160801b007a02b484680230e7a10bc10786171c4a04a415387330686166418d861b0c22187402980638bbe469a011c079211a185c712803d015a018c01182070bfe17b413d80830cce1732041c079003642340118063040e020c52c86171c4a17b430e843108fa186c30885430ab204dc1d040838106008c03182070036423430b8e250bda00f416081290c3a02b415387330c360cb433f854906dd020e0318023040e01e400d908d0c2e38942f6861d086211f401e80ad07c20ecc1b78017056a261c15d8a150932348a011c063003601e4846861d086211f430b8e25007a0ce40a6831109b6137c0528a5d0722189c84686171b3a174c16083110a361b2c153821f0c22133418482b10bbe15bc3ad8241012e020c02a802301c1025e05d80b3016e372c19f8cfb035a3f9482490152086408c112809680ab1cc40bf81f700a9053684686171c4a17b4052c0790036423430e843108fa158409b82888107029443f4063803601e4846861d0862185c153861114ba014c10083110426136c12e852f0add014e31390b4807315340ec4023804600e41638185111a213c494814d11c100e66fb805300721c64031870b019e0e041c58f851fd2061c041409183520b1c4308933113e024438c41a9830a27b45fc8ac919360536105814d1eed060e163815b96be1c3c0ad417d8de637dc16f86ff0e02377c3758723230e4012031cf871f523fac7f78f1f0306018a01cc039200503860be80238d62008c114819302fe038413986f107e905fe3948eae82fb0b7c0fa8703091e1c62056ce3b0749029646a82d5130501e601e801b211a297416083390c3a185c30882a7074a04a43998079014a10bc18d8e250bbe17b4188868320f615ba052d08d003601e401e8a5d054e087c30e843100360b04094908d0c2e093c05682a714ba0ce418486270562120c32585570a9615446b585eb03c617b4188836f0b82009c06d803f0456288424e8a2880f3006c84682a7058204a401e8a5d074a1ccc30b80790e7a0d0c38b4079a11a187400d84310036423415382c1025200f452e83a5043e185c19c83090c4e0ac4241864b0cba114403c8555014a134c1008599078a0a2c52c8667098a19b401f882304e901e6846801b054e0b04094803d14ba0e9439984830c4e185c32e84510c960c4c10f8339083e0c2415880790b3202b4282854706de078c1a58139007e078438881ed035206b40e486c50d921c0c38e82e1058e2d7c73283af068101e6846801b058204a401e86270c2e1974228813700f229641e2867f143901e600d8483026e156c52e908d054e0b04094803d074a1ccc8e3861d0c36189c30b865d08a2192c10f861106720c24158832d224a0ee403c81d1004e19bc01f813903c209d40f6817d061e08ac5128a290956289a0bec139007e07840f6817e82b74614731403f82721c9401f405980b2091a063c0c1018e0a5206dc13903e21c947568b0f06e63aaa01ec01b014e1d2401e80db041e157a06dc00d0ab500f600d908d0c2e1d24053803d00de036c0ad403d80360b043a4908d014e08e42ca859702b600f40b1c311022608f411b415b841e158201ed08d054e006c0538603050a09dc3a4803d011a2964333833080ab1cc41d8403d803608e452e8595007a009c54e403da11a006c11c80a714ba0c3c409815b0582120c325842f046604a42cb89ff054e180c3a484010672088c18482b1007a015406ac879092621da02ac1ed02c63a6471c8e8f1cba39b474b817d1ce606b406a80550126025a01ec30f06120b8c43f803d0a5a0ec4278852a807b00f40f042e385c60dac016866885c71c940f04239a11a0a9c52e8ba905c608f411c42e3a11a0b04094861b0c2e1d2405389ff18de15042b040db88fa1302058c3e707da24c202cc46b0bd100e674e83811ff5006e31380390caa006c84680b10581006e01c862701c6016400d80390aee16dc1c984d3031e156201fc2e30e061a440fa80db019e00fa2d5ce9506ea3a4a2bbc059003600e427c908d14ba0b0410386111b4614cc2978021009a16ac5438f390aed16ae2c5920680b3006c01c828d051609fc2db8393211a297416086110c36) (ReplayFast.packedGroup 6 0xf486e80170622044c11f858b02c5005e006803d21ba005c00d91430c4e0c3c05384a70ac100f600b908d054e184430e82c114ba003400d9143015a02ac188805315121b3c28d819d06b204cc2b09161031e42442af852d080a003400d85b1007a015427b40ab802e2974006801b04a60c3c14a90e301ea1b9200bc00d003602ac84686110c3a0b04188872f0d9e005c1ac40ab801a09ec89c82b500d1029e23b80fe807b0f143c8400d801a194c32b803c8123431c1db400d801a006c03cca8f13dd00d671d823b0749005e2998206801b27bc006801b0a7a005c01a80910abe0da403c40919c76029c1d2407981fa109c1e84035802e003429e801b227200d41b48078802f003400b853d0121029e2cb8cd0812304dc2b04017801a14f400b8035826e156200bc00d22720604302801b082601e407e832d0736005c504400d801a006c54789e48047190c6da80f10d9e438c337845e801b279400d8413006a031c83680a7001a09fc14580ab04f644e413180230802189c52e908d0c2204cc2ac820102a6471c7c78431031e118422686670696033446c8983048a06a404882c71d3d033651b879b0d0e106c2ee83ed07ae126442b40c793ca00d40068023003644e42ac82c1211a13d4094861b031e18241d0874c806b00340538023006a006c89c836900f209ec52e864904fe100431385490a52054c846834f072218747c7848515a246ec00b922506ca411c8169011207a15942bc407981fa0f4415387e8806b00d400d864905d900d60069139003603f41e882a9054e1fa401086490efa189c053827b0516008c160842f0e9a08040a886671c260cc2006c9e50046157c16080a70036008c09481490ac24234153801b001a0da401a87d30749003684681210252006c32484b908262e9c00680c700f1029e4f280a7058101e630482a900f1029e0a08627211a0a94153820703b2077406680a70b16421418340cd8046050484682a5040e04a489c86090c36184409081e90036104c200836903ba0e445d3842f0e9a0c24543812108262e9c21780cb019a0e842b18097161e402457c8fd903c2056e1bb8fdc8283056c1604079828201e20adc15b211a0a9c0908023003600d42af861b0c22104c1b48ba7085e15843a6818f0741056e06085728047008c14380ad0ba1008e16080230a96006c321855706221a0c0f285e50aa2189c2f58a8f0c96423430d815b23be1b9a0adc34f0612189c158861b054a1b9c18385c7074200dc2fb802682a3192433b854282671bd40e3410ba44a16d4836402388ae008a031c841093221da01cc37f0491008e00d810b090a104c18886830c4e297418386470046447c0d980388047081c00d8a5d021612141888683060e191c0a681a101822adc03184490b76008a031c41308be46cc2f9858d00c603f42ae410b862206840608683003629741838647029a042c37a813303960af2099c64717d6104c0908217058a1172085c01b06221a0c52e814d02662adc2f28627056237445688a8309a2038c7128391023201ac2ef810b0a9a473401981d90d01042e88f81fd021505363678bcd0281042e437886900b60b1c12440ff8bde139a070c5c7056502ee4ba8337128102de128914e816745a47af83771ec902c61c0837b202d02966f98e52810318dc31640798c2201fc1b491b30d99008e2af8a830ab9006e16080230036048c89d8a0d0b9e41d2034ca5d060d008e00d80230102020c23f819b00d238ac15e90e102e901a600d8069004601e4040808308fe048c41d82532266066c697877914ba42340198aa10c3a185c30d85351ad643848508177052a305c1e083b90a9e12ec27240839b2a18145ac40818582006c0918079010220ec0cd8a5d211a185c6b5829b21c205da040c01b0046382c23f40798046006c3138483033644cc41d8481024e2d640bd86f5218e1974302829a8047083c011405b9f32440473340599b2a049c02d4023804601a400d80af010201641a28ab30ef10166034801b015e0164040898d0ac244e40c080af1c4a162403c40818036008c0408513015e01645884081897a0d3a011c01b0a4e020c8548463131a008c8b080230036458c29380832152118c03480810e7e42342a4818f14ba0a7448e88df123603fc48f845511150206011801b010642a403480810a92169a040c0230036458c0568779010601ac19285272152118c19c898d00d20c2431382b10abe0204299853107460a9412481b5014a199c0cb831101ce1afc04b8ece814b42a40584083803602bc00d852708c62634034840122c2008e00d80af0036008c2938265131a38942c4806900f306ac0034023803601a4011819b21522f44202402380d21004313801b0a4e09944c6865d00d215642b0801b22721de427d803314ba0e440358a590a5a14cc103827f1482008a034c06900f2020c2a88069003601e40418e0b08fe0d3c41d90c724ad020e00d84810906049c2a28291009e02941a9831b010502966ca860481070a440938545009e0d4c1908b711ade3e7c70b86170c22018c85d407980d2006c03c90af0aa2182c3089257057a049c1a74079803612f400d829100d209941a7898d0a7901a6034801b16b211fc0cd883b1002115a034c6270036174c1848b59041e0994148898d1c4a17ac2f685df0b1e0e44034908d0a9a)) (q (ReplayFast.packedGroup 6 0x44cc2c482ef018a026c1fd90b90a8a016c02881fd87360d520fac16b242a07c604d82ee83c70bbc17c809b242902260cd923307f2163c89992350bc2026c0444141828203920bfc17f02a507761c782cf08b105fe2c783f902fe48d20e8c4a3160903c6078838f059e06e20e5c64b084507262c482f720b2166c147866b0bce15fa0e3c5e10bce43a20aec15d059e28e2029c403093e014a0dac3e1103106b652982db0e25037e2c2825901bd06ae2759288835345fc45641a190ee064e24b8870831f24b449d83331231008e1568022830f005c39d418588a623220c1c0ef08090606145827b1e4e032a0bfc2f923561d04710417d88661b0412d8430823b191408e40ab89d602aa02fc41500bd026689985b280bb026402e41639cf24502092c01d024a483a0a0d0bf0da24852072c19b1029027e072831080ab027c02a809f012e05020a4cb0b09362c1204fc149012e027c09b8025107644cc057826308c2058c46b817d11460ad48e7417d827215ac46a4163804a02bc230883b04c618c416788bb115222ac32683e92205002613f8008813f0d840a440118022027c639415d948e2c120aad1a5149628f20a9c73705aa0b6c4514151899e175a0a6d1131171052604b83f1059e0b220a0c2cf24f904e6325919e826f161c37b41338ef6033a093c5871c5901de03b85a300e9047627c85750239048e1a881b2823b194c27c861f16c608ba085c81101db0b7441940c78d6a44d2058c5c30195006e00b801b102102ae31d81cd1926470203cca7f09362a12034c4110ce5014e2498994808f233416888fe802f297400b854f008e025c0038047012e0b040938a08808f011c02986fd001a025c0aa4053812e01fa023c00d002e014c0768068802f29740238079001a005c8a192af0ef2008401982ff018a41d409b408381060244461408381620c2c0634079808e005c8a18078802f297400b8123008e0034029865320e618fc1b780831c4a1a84099811d08fe042c26c90bf0fde05dc3bc83c1077202ac8464133801a011c0298017024641cc041863f057a0aa423f810b0d5d048e01c8053008e18fc006813281632c3c05886b280b718041e3404780a6011c2c88016808f156436e801794ba014c0068653008e423430e8611054e005c0ec83e3040d011e32980470c4e04e402d40e397ba172a02dc09700b6382c2814047808e0504646404780a6016c31390850b160b0408e81230b0e038c006908d0c220a9c85f81d9008e05dc08590730ab1011e023829b040d0506705805b94ba016a053c35b014d016e02d8052826f076487b820680b705044f28141026e025c02d4141826e00345634137801a04dc2b6809724c904e62aa855725b504de01c80970d4e2d6a099d07308fa10e2094c585217504867828b0d0001047e24b89608217136c6af4109a43a139204bc00d0037006c01280530b16436a01fc097007d037e06f857c81ff131c86187fa816f13ac291401b94ba014c00680250c4e03c470a9085016e049c5ac8d95057a398400d40fd8952489a078c00d08ce126447f82d3119903b632285bf09f2062c562854305fe296412c822e81c331c455240598b120162066c895093e210a063ce771f760e0429c404f9bd205d200dc01b009e483a05bc7dd06c5006e154801b090d014e52e8052814f13ac290908b0a1100f6053849b0922479c01e8356814f029c66c8cd6815b37c46929180815718742d040a799ca336c6704091830604e2043c6550d4901fe430849912c101a60128b5a80b72a3c93240178c4e005c50c80ed018a004a00dc2a50c12042400d40598caa42ea02ac8c7093a233a029c00d0601012642b849d109d006e30d801b0c1100f62d18d32807314fc8d640318c6609e200dc39b0b01005e83a80490581004e11b823f0b161c82006c00d058244ec188800d1bb60b02006c00d0026066c400800d0036004c41d91432266174400b803100de1582018d13310761744129819b052a03d43728068802f0034009883b04a644cc2ff80ca802700340098617057a194c32b90e302e20242009c00d0036005c26880310442004c2ca91630fa6181c8468779063618446b5811e8063005c018808b010e08dc187803122460032018c00d003600f400b86270c861de401c8031004210642ad86750cee0da4152912508e2438c0cb85e0807b00f489c8560807b005c2b08039801a006c3bc908d04fe00cc01884191c1618440294017802e00348b082211919005e01e800d01c2005c92b800d2162006a00bc00d002e00f41888197015a17ec18383910bce178412e82c1001a0c440a685d30612189c158812702e22b4424285c70a7a17ac0fe834f00d600e402d810b058e05f446a403da11a005c056800d003600f42ad8311032e447c2f0807f00421de201ec03d054e0aa4308861d002e006c029c4d3040e047c2998558807b0a94154800d024e2d6402c84be806b0fb426b40239222243c19d8918802f189c6e4800d211a184430e82c102460474056877914ba382c00d8627002e00d405b855b00fe0da40114035815a2974145830f0cce438a00bc6110c3a014c08f400d8eea003401e8311029a005c01a801b0c4e3674846861d0c220d6409985b1236100f61878017050e189c0068d9d003602b401e91b080a70da42ac403d88ee057200bc2c1211a) (q (ReplayFast.packedGroup 6 0xf941e24005800a034a01ec0b517ad002e105859f05d204ec38685f50f5e421a003c2a1038644d410587590e0a0ba2002c005044627bc646800d011e00f42c4858f0b26002c051928b0f9203841a6807903860504003854f01660b9a01ec00d011e00f40a08006807b046403c800d011e32344f78005044634bc6b5854f25160acc3e486530aae155401e81f50699050616787d0823300340478005037a32344f782230282001c6978d6b05661f2408c8dd4828300340a040a3991a00144f785890b1e164c005928b01c20d341068267037e0f4a002c0d313de323437480050146001c044834c816b167c0a88ca481471ba44f78c8d01a634bc2a080050ad20d3400480790146152c070800d0369028e64680d313de34bc2a08569014643fc143803d016900262a785570b920022069c77701a60b2c3e840d3811e005c03c82d10fa1030e31b839c811b030c488408b88ca45b202bc06f0caa194c02b85490aa61724329865700120c0202bc0d300222ad438386170c26182c30a8595049a0d1c39a87fd00ae431c11f40578cae19548e487ff00ae022c111809d077a08c44c4897b03d602342cd85d506ce17cc545814f14b5034e86386968183094c065408d8bc20192008c623002243141d4810304ae42fa008c0a30b2a188c68f865c800b001405180110b2a188c32e86150c16184c30b80d3145a4234126802f16ea05e2002c08d018244cc89f84070009076e465887503b60b4400688fc849b188c28a86590c3d087e4a5894d124e24d44a8833707d200aa10ac8bb059624220edc875059a22ba0e7c42f16e907160ed8304837710a41aa40f9a18e008425a86550cae00cc55083ce80d30e440d7800d115201a44899143151e113a034c0690a9e02de46282cd10dd01a648f81af118a0a7c1668069016e246c43789170aaa11f401389191222248c275840b049902de462891b059a0c2405b82ab0aaa21ba05bc2cd016e21bc2aa8918816f13ac31e82cd053e12bc96585a31a3a0724126904b0f521d643bf840b07d60fbc3b48f9d2136176405b81c3038a073c10f4069849e41cc48f88c5059a0a7c21d87c71236248c3e5886f0b4608542aa87a70f56246482e868709d607247ce909b01f209341ae81bb038a102c034424fa15e183c839891f118a0b34127891b124621bc2aa843112320cbc0f7424f922206bc1278c85015e1b4a127c91f118a0a7c16690730816248c12684eb049e155424a8a6a849f06bc64180af0d7906be0d7850c849b18dc3b987a9230106be00b824d035e2912126c017049a0b44437424d802e06bc52f424b8eae44241c283791d05092607591d8848f05ec0bb81031ba502e605c85f2838f071c8f5424184822042122c68f06d5090600b9126847b0f143448d5884770bc415742398966092a119c94108ca25420b0ce3502c20dec2fe4085810a0dc2117c92312fe0d6c4aa422b8486351c2d1814a845341d48ca86c681c7038c9164121824217f41b9816182c23e8c0b08f091e8d083e257820e80230d24008422588ee0052110cafb23d5085e94b84cf23d503fe326879b0d0e03fa10ac913123e4b2c48d420f8c6a493c692923883ef13147b741ed8b4642620dacc8d011e2b6c9458597014607040da8c3c82bb21dc45882d711fd019e0ae806709ba39ea0aec1f703da07ec74840c782ba21940e08886810b02141af40b38b3a031a052c0b3014907d60e180c6815b13ac05641f1861e081a0f7c1d51f39078e2cf880d0cc5077e19a82e50885075668e8758839713ac1c441ad835a12220e4c4af0435071e3428f9c835b4afc19541979fae3f641bd81e0830b0fb440c417f9086128c447415d83864bda0a6c49f10a9050616d808e80f301e42498495150104e6439849510ed04d624f887881e341740ef92670d35037e0f78782817b022c1e64089801a013e078804f011220ec13f8152811344142498154809f03c40278153017a20ec0578b710bfe098c230873b027222ac0448477026a05041f482f901bd02260278089027349ac24b8154817b4414027927a811349240c2404f81e2013c05e8089015e0164230873b029a475c0f18138817b1894936824f017a28c40a9415596922332044c04f00b2022409c873b029a475c09a847522090226078804f0c4a176c0a982930d29013e078804f033602bc2308155011248cc0bf8c9d03590556078804f015e118441d826303ea1cec09c83171059037e8819218809f03c4027819707fe072c0aa858f042a083c333813920b21994254815d0392166c06f856e82bb04e4315814d026a41f40c2415581e2013c1ff8155032e162484e81c682ab1cec0e5814d02aa475c09c415581e2013c1ff8692809f03c40f8804f065e04e40e5882d0f2a41742878155056e023a0aac221011f4ba459d404f82aa03c40278589079207c409c873b02ba072c82c91f70b36075427c808f21d2017484f41d58e962d920aec0f103e2438a027c04f02ab38840aa404f809e04e439d81cb0c5620b43c99057210e0532027c505004e072c078830902be192c0a9804f090a07a410b8a19030a0cdc75e8f911f7e07547ed415582aa126c0ae4221859e077c258421f862a09b4377871a842f0be47f9404f8d9e013a0f8c2f903e23fca10ac58f2139083e305853a811f023c8748215019507d6078850503ea) (ReplayFast.packedGroup 6 0x64c09a88e90d4e041a0c6c017001a063400d4193892a238a0c6c8dd05a223020c3cd2f020d05e689a91150036005c0e18136826b124c473410b82162382094c54b11d9041e47981071181042e24b88e6820f0b3c16a8137002e006a076c2cd0aaa006a06ac08b01aa006c0e0859707fa165c3fe8d6a81ab022c2cb856901aa00246b540d58c42095c2b48300818705048c0408b8116030c8a188908187030c17a888e818711f42a7889911120a7c06187591f3a0cbc83340c38c7213ac33088928117006c166888880d701ac0d7800d0d5101ae1c8855700d1018e00b813680bf019c00dc045110a04e400d86a701a9014e2d4858f08fa0fe491783c309524942022c13900361884022801510f6014c18680b300be220468a887d04aa11f443c849d1a5e21c202fc0530caa04a409c40538272006c5478875002a21ec43f805f10d6018c2a58053011621f2031c015008a197c083813900362a3c43f805f10d601ac914862110f616642ed806280d7005443d84ed003621a4310825700d621c444091291a5621ba02fc01510f613b409c801b008a041c547887510d218dc02f886500d6220484387a703e6103c43b406b8a9634340c38287028a146487f405f90d2197c00d801510f6030c05a91290a9621f2022c139008a06843dc83aa808b011400680ed1106210402f8015093e21e423e84d480bf21a4006886f10822a3c2a5887510fa0d6c02f8885037e04d202fc6a7064605141b781a3031a3dfc1638fb68037220c00a801b10f500560bc88770326005436e8884802b035400a88750216220431a819910e2164c43783fd039a11f41a4805f0a8e0db443b887d00d612cc1f081ec839b0054439854710ea21bc232810b110221f41ad85a3047221da0ccc01510ea042c440863510de0fa40cc81ed0a8e21f20ccc4b310ed005606a810b110204e423b801508b621bc438888507d202e44418547006221f205cc64b02f1028600681368117068427586390a2e10ec310858f07f2022c193886f10e601141ad84fd1b7e0dbc050886b1c4a0a8409b408b87f2163c3dc84a900c6022c2d781cd0332221430c85690171022e23e887310de0cdc04587451f39073632f86210b1e36fc1fc90a9060506fe32f884108761294022887108fa0fe4206405387ba014a004c655001106ee18f81ba821f043c11d401b8c96006a0dcc91903531a8c0d4886e8357107c00241a98aa601a20c3ca11073d050627585a30f4e1ea43d5905d0ed21a1c7ce8df106e6175a050c0a1130104f621880048113061c3d8401b8112006a09bc059116a013e23986dd009d038600d809d88e6016445a859322d6013a02cc04f08e6016404e404f815605040708a8f009e22ec09b813d190e22ca09ec13707c203842658326826f22fc02788bb026e04f445a41378156219c02788bb117e04dc45b8a2304e104de09b92f3116504de32081a8815702ac09b854f116d04de05580e1151e22fc31988a9009e22ec09b88b307da2c740f64137815622a4070804f117622fc23e8137116a153c45b81ab0c1e190c21888af065e13820d5c0ab0353471407041918b4606ac95f85d6826f0384055847d1152013c45d88bf027a11041f488aa815722a407088bd026e22d405584730a92064411281a8815722f402788bb026e22d493e80ab037106a645b88af009e22ec45f88b114460884546404f809e27c402788ab115222fc08588b5035204dc45b88bd0c6613ac2218a8f0eb222bc3a9835b0aae149445181cd10cd06a645a81370a9622f209ec547006222da02cc137117a04f40d488b3000a4ac402c8137117a229c45c88a3037e22cc454849f108a15a40b58887114a325482987050efd06fe09b81a9117906f60b781b4826f192c09b41b58c96006a0d4c6a701c104f645486210f7e04f445b854f01c2219c0de81a911560cf44438267036a22cc1f685dd0f02417488a8d2f117106d617d847d0cb61804273413d8c7e06f409e88ab066a110c857876108c21cb424e893f1166450c457413d8c4204f40df8886827b06f40da8d2f1166088c45c813d114a127c1598844836b06f43df81d3115e45ac2c488b906561d9c82e8839036906fe1cb833d115506f645d809d0aae06a445541b58d4e22b20d4c0e10282127435388b2826f14140b7801a815722a43118593032202ac3cd8687026e38b445c859f0dba22fa09bc011110e4b042eb88a707da1b7445988bf026e066c25b88b8832322a4230846d03520054457408d811a052c1ad883e8217042c00685530aa20502085c5530aa2042a0bcc01b001a0502063ca9b146a286c0e18a4c8167031c059413d827a481424440dda0ee44ec06e416f811232ba0a8c3ed03d9053e10f89548283054c55388bc8037006c893413b9432091a08cc21511ad02fe1fd90b88157193431888a2809b0134081816f0255027645d804f9146013c89381d70aae219a027c8a3009e152c2a888b7116a0274131827d050e0a340f28887018e219c8e080ab039a1d8c36b85f103fe1ce4454409d809e155c0278551116a152c45b84eb114618ec43381cd02320a3c2cd85230ece41748e08887013a02fa08cc54b064601ec3ff9256809f22f40a9804f0aa622d2070d1af1159034e2f68d6a816b13bc2d485b88167225c45a81bd10f5028e0f28645229d023e0c8831080f3))))) (q (q (q (ReplayFast.packedGroup 6 0x9541a78d6f042644ec219402b806a01ec197802f03de3cd40458555129600ac0458555005e12cc4ac402b811600ac79a8555129500ae01a802f23d61ea43b487470056168c2e990af0c5201a4036835b01b237c2015c02f00f60cbc01a80a7008a071c07e802a808b234479a90af011a00d403d82551aba029c0dc802f0c1615542899153217602bc158812f03b60d6c7278f5503f60112053c0a70a0a00bc01a80d50185029e017807b065e00d479a80a681ab06e494388ce81873cd401a89131776041c2568bb8814f07bc0dc8bbd250e2f52045c08b018601ea045c5d309a900be839802f12de3cd483982550ba601ec6ae802f00d200d44aa835b08d21324411903880a30eec200402f81aa02bc79a825500f6357405382b1011a41cc04580511b3604ac017822f1f2a0b1c0ec8ffe81ab42bc30785d30c420ac403d80c320e202bc79a825520e60b6413786c1025600a433c80af056204ac014802f2276076435d8206818742bc3058ca0814f41cc46d407ba15e183c839807b0186029c5ef80af08620e62061c5d300d200d403d90af01aa4a1c06180dd215e182c307813d086202bc38f86d481bb183c5ea80af08621c22061c0c30069035603d80351e6a03540618bbc81ab3cd42aa81da814f133409e407ba15e183c09e82b104aa42bc01a82cd014e01ec046860f20e63cd4057843101a9036616385f9088903562e98069056204bc00d814501da0dbc10180d906b6252c0a78d150386035206ccf59058e3cf2053c08d215e183c12a90731e6a10c400280af025e0dbc16c808b845e3d9a03dc5d300d200d404690af0c1e09548398f35011601ec2d285a30b3a0dbc034807b01ba0364053851f028604047ae843f1ecd03661848a11029203641178d9b1c9d036610081291bda0df41bb80d920162be47ed41498ab6334c54b4129840237b406c81290706401c57c8fd68253403c57c8fde81bb01a418480dd014e2844117817d0292403c191820102523f7a0bece4f03b2007c0179154829328441c1837d200e0c8c1008fd702530b0c6f640dd858e147c7ca8e6307063e2a053c67d0b560e0c1be8ff4811709548398d6480f70dbc03d903b20660ddc76a407b80f640ac1be8ec080f70dd41c18ec8806b42bc307807b027a028412a8035014e155c06e80a70aa2155c19780a1011a095404580a104aa0b3446940dd95620b34515408b949e022c54840a784aa029c108807b215e182c85d8004814f00d4197807b0142023412a90731e6a155405380dd0926343a06ec0dd0d36124c57140dd8eb2415c06e81c315ba2ae457b40dd8ec61bec3ac905705720a7c5df8ab917c9029e5eb8d2d15da022e14f81c31c1d00d6197807b215e18a412a90731e6a022c2ab8555001e062409480351a6e34d40f183ad1a6500d6857860b00f6022c2ab81491e6a41cc12a800f01ba0234307817d006a0fb47b5846908de029a01acc8b006a244a0beccff006a353a0a4c541080100d624d8ab9095e1eb43aa8035123e11a40fb4035831200d42198c68806b11a401a41299a5a33f46a18d4512322ae425784690f5a1d5401a40dd8116155403d80a1056242bc3058255036209ac245408ba15e182c03782550ab642bc3058d0c80f7028415890af0c16183c057812900f609ac037817c80f701ec857860f025210c405780a10562095479a81490aaa35740be819101ba064c4b8808b0386092c0344193825242bc3078149015e0284158855502fa10c43058c56832342bc307812904de028415880af0862014409580290cf10526857860f025210c403d860b04aa1884108865c80f742bc3078129015e0284158860b0aa2495c0be40738aae01cc03d819d062104a605782550292095405781288293128c24a89fc825327cc24c8cbe811b064c04690af0c22045415e82550332052a053c433196502360a490af0c22045415e8f35011a029c0948557032629f41668b3682533cd4053808d029242bc3088115057a183c8398433025101f603e8249062104a659b8cb9025215541668a7c825332dc48980c31961029e04681150342155c2aa80a700d242bc30882bd0c1e09548398f3506b604a413784351166131458e8d5d08d240e2094c35b168e2d0c59e92870436064407e88b2814f0454857860f02520adc0d0855700d20454857860f086602bc2aa808d0c220af4314825520e6214411580a71e8106860468149215e184408a82bd0c1e10cc09b82cd10e5023604681a0822f0cdc270408d8346102c0d580af083e05248578611022a0af4314825520e63cd414f8117059a006c2ab855510b208ac04684eb1005068e0d580af1e6a068408b8852834342bc3088115057a04da0c6c2cd110105260d08149236e06840c9818c8343064c0ccc0af0009064e08a8b60829342bc08a860f086642bc3088115057a2c142518148831b06344d74149a15e184415e89a3015e05220c6d0af0c22045415e81d1022e23220c3c0af0049054630c80cb04a617ca09ac00d14ba43dc00680170582283402f8a5d031504a62198004821711e400241078c660542029c053026a23a2029c1870216063409b88e711de041c0c988f50932125442488e308fa11044758199038606844788053025106860bc905d0f02064c47a859f10324b041f090a911b9066606a8106830f061c085419391ce) (ReplayFast.packedGroup 6 0x9e030861e804b02e40328553004a001404b802500f6019405c8075004e152451b879b0f261a1c82b803d11720b3c5ec8be917ce085c5f1403d812e029c03a802700aa019405c85490692009403d8593011228dc3c990570f361a1c95d80ff007a25fa012c07b00ca01542c98075004e02e404b80250a920d2495d81370e760b3c46a80ff11a5009602a8075004a01942c98097004e077403ec0611b7e10b203dc06500aa01d404b8461088200140c381dc80ab0154032407780c2197203ac061024e019603e81b480c7018432e819b00e5013e24a800b801602bc47f40118b46097a005c00b002212744ab4011802200ac23e800b094224da005c00b125202840cd804f1c4201a2027c06100220284027865f085a176c94189588017001403080a100160a64494400b802200ac23c80a100d624a469780b700d2153c149855700ca1504005865f00ea01ec6818ceb1a2206b4687400b92c625640058bcf1812348468d80b515cd002e0358963001a018c03b80bb17962b8c68c8c05053e002a05dc14123d501de008802b08f2208a032c0a10c2a194c70e8963098a172483a898f00ee0192031c063161102de697871f0dba164c1a486150aaa10dc87180f902e24a8a057c13525ce0c24070406396ba2a8c45c8b150546002a02cc0470036005c02c4011800e02bc4668063008e00440068a3a815f011c0038329002e4a3a050c135014220bc07040a1814204d40aa40a7859e04da050c0070056028423e893709462152050c14d12ad02761c0806a81170dec0354067866e01aa030c6270c4618840de8006808b04d44054027813a009200ac65302460762009c2f90c7e01a4015801509b61884329806704fe0bec013847f088e1794009402780d2019c13f80150056018431f80a309b6155c2aa802721a2100431081350ca6028402280af08e5019e03080690aae155431081b6802b028c05380b7002a00ac8cc8bdd03ca48b40888dcd004e006c04580da802b028c053919917ba07946e68067002902de05380a3245a18843298ca1214a156a057c207006a0fdc15b81130149029e05180610aae038a051c54f00d1018609a8653014e191417d84f900c216fc17c80af0c4200ac2a780a32436112412240a38ca6089c5b180a2814f02dc04e80070056029c08540b780d202bc2aa85570056029c2308027007e49ec4b38965129224ac1ad833507b6110a057c09d000d022e09a808b1cf20db2053c2f9033a0eb434a40a1943203ac83a812520f1027603e80550dba01f203fc1350ca6058c878407d826a05ba034c01b008f04d40f48153026e01f40f492a7008e41cc1668069119211f4653406985f21f0c24d84a3119e211c41d921501ce199a023c069008e133416688c5000a0b342a888d1008e236c2a588d3151e232c10781df11aa231c32a925680d3011c166806911b6235c03f854711a207040c288d5093a34bc463407f80d2011c16688d711b6234c08384ad1199011e0f492a7059a011c467802b059a11f4204407d859a2362023c8cd059a02840234075826a197c03a807f00f9022e31f86530c42362203fc65f00ea194c3108dc90622197c03a855700fe0c8c8cc830f00ce21da03fc65f0a9601d203ec55702b9013e03a813500fa013c5ab407d80ea256407688cc80f701d46898555151604d403d8b5c80eb01d49738135013901d603f813500ea04dc16688cc80eb04d403a8b1914c22e0c14f80a680eb23344b18135126e01d414f82a300f901d603a849b12ae04e48a1854f0115029e03a8c290a9e310427f8c3922860012045c94709fe256a03fc08b00fd023623e802a8117258c329808b12ae09ac93c408b8d4e258a03fc07f12be18844b18893011a23fc134808b0d4e255a046c62100ea00ac23e847912ae251c045826710ee153c4ad81df035a24a4697895c811701d41f681c312c617743c0905d0dc203c40bc909b045a18744ae895b0412047203fc135026d01f617c8b1480f70b345e7407592c6009c09a81a91649004616d82cf1491001e5ad807b121601f44c18075026e01fc008889f011625dc0b5800681171c7c309896118de1d0a008c51100220a1c13f8560800f001c029407d823e24cc2c4865521761d7a03dc07524e204da03ac00d048101ce1e0817702f6040c0e74063859e018a036c3b509c90116007827f14ae081c109801f037606ca01ac19703c20e040ad402fa0f20c42015c00d026e00bc857860f086200ac01a891f1e6a08cc0158035008a247c2aa802f0562023403680af025e01ca036c02b006a01142aa802f20e63cd4036407381763d82036c91f00ea131405d9030808b00d40158881059a235a01ac02f215e183c79a806d006a10c410c403580da011401a81c10aae00bc158808d215e183c057843100e604bc7a98e4b070602da036c045006a070401782b1011a42bc307813d015e10c40978f56808b155c00d8551059a2342017c0450aa200bc2ab88d1059a21ea022c045005e00ac036855512e901b6015818c808b00ac46b402f805600bc46b90af0c16343479a82551aba155c03e802f0a0a0ac4857860b0c42031c191804500ce21bc2f5824a808b42bc30580d2805f0b3401780358aae006a017c29f006a13ac197808d005e1be4285402f80560b34440850503862274857860b0a8209fc00790af0c1e)) (q (ReplayFast.packedGroup 6 0x1c051802b0c9e19642178429001a0844149919500220c3c01240279112070c468402582f601cc06440118022084a011c6cb21c5007e00f881d12dd007e259801e804325e44688975010225ca00fc4ad1291007647e89011212072448140038006001200cc03d00c201aa00bc493001500565478006802301541034003800e005c008854f000602342ab8555026e005400c827f003a007a00cc015002e04dc04685550aae000c2a780110032007e35e801f00ce143c3b1876d0df6279a00fc941127a34544a24019802a006400b8137011a15542ab802b0006153c008801d075a002400780750b92137c1a786bd00463d8c7af88051eb5007635e81c302fd006e4b8889712e625e405a88d0802b00642aa80170aae00ac230847b011a000c2a7819b003601f42a28175013600540368dff21ce02642cc800b07c2160c27480a512ea25c401889788033155400b8557011a000c0f48309099a04bc909875102be066c00d813b10760a4c03e8201002a017c2cc8dff020601342b18131006e0064011818e8033006471f8ea31cea3a4c09680d10d3900660ca8fb91f62290c7874011812200440348017004a155c00e8069002e024400880250056137c0ce867b0a9e155400c401d80d2004404880070a9e000c00b8d47029618cc71083110456090c1318784802304542a2819b2266006c0ba80a109ca03a4008801f145e430400e80a90c02094c54983ce803f045401c80110336023c2a24011814245c4519801108f6001a008c1150a8a066c05084e501d2006c03b83bf0152008400e801f002e0f848b88461007205d4048810f1076001c131854f0006002c2aa864f083a009c27480a512ea25c40088978814b008c28387610e5a01ac24a822f128200c449e40a1822a01a404dca3300ee001c00b801b0a8a00ac23d8293002a136450c80a914ce030a047c31100ee039c11a808e812302340034083968a101a035c38700d501e61c6806a80cb0dcc035406386ee01aa030c35b00d50046319801080bf006c072405d808e304202cc2cb00b1016e1878ae88013194c0044057808e15ea025c557000d008e2828022807b0fb403540398066001a01ac639100500ce2ab8068805b194c02a81d88053000c0034025804a1082003c025000d0056015806b0cb202340cd913300c620ec09d801504a6180200dc6db00d100660018069015611f4873802c802b139409f847b08fa000c00c801500520daa00ac047002a006c0d38017015615542ab854f014a00b60a58d471ee2090c15b8d14805311ec23e800300660056023801b0aaa155c2a790d1002a076404840198032028c868401988f611f40018047003615542ab854f002a0244100883b038a076200ac8db1196234c46888c9022e235a001c63f20e611f423d806b0006017426d8019005200b401a80a3014200540a2883b010500d6839805d08f64344016802901aa14cc02f402da0e6002c0348181005900a66db804b20e6286423e800b026a00a4097883b005900a6839847d001600e42a2802c803341cc00c847d00e20d3a00cd07300ba136c001847d00521fbc00c80c504a600f401a9197232a03dc02b4035807a006412980c520e611f400187ef00ba136c23d802900e200d40a883cb133a028c02d403584a6031431f858905fa05640308135025e01ac03c823d00420dac06980b3006900f600c8253018a41cc23e80030fde017426d847b026a019401e85930b1e04ec06980b880cb41cc02e84db026a01cc01e4019a0e611f400187ef00ba136c31f81350ca6032c00c809b016201cc91483c7084a0c740328173017643848cd84f3004d01963a881cf09e60192058c09b078a05ec05f92130b1243c200cd07308fa000c3f7805d0196136c23d800b00e201a406a854f0162081400c802c816304d4097806b001618fc050832f057e055c09b801500fe05840738206814304d4097863f014a05148dc8015012101c62aa806880bb01a431f800320e611ec23e802900ae155c2a785ff002a01c48ca805d09c901c65ee922d05f200a41d28069000617fc0588dd920e611ec2ab90e708fa139414b801300f2034a02ec297040d015e839802d0015011646882cb1205000e83984d90c7e137c08480690a9e038c00180b70305000e83984d9245a00a402280f505de000a022d07308fa18fc23d80c700d100b624a80448053015c014828100d100a6839805701820284034802d08f60dac014814305061554202820508fa0d3c035820101220d8a02dc0d30ab5015e06c82370bce01a483980bd01b2037402b81d3046e03ac23e8135027604bc077806b0016153c1b7805d0242036a022c47d008a23ea02bc0ef00e211f402b8555069d015e062859700ae016c0fe842481bb02f40e9907308fa034a06dc49510a10366839847d017a074c0348a1901a503562a7836e81a718fc063c54f002a081a061c06b00420dac01a80a5056e11ca05cc06b03a618fc09a86530ab616f406584db027e0bec17e818b0172020a03fc853081e01fa05dc173217e466c13782be80ff211c429885910b60a7c31e81ca80c3018403f401580c2005205cc061048902de0308e14815f0184086408780c2021a053c0610bb50286030833c812f01840fc408980c20a6203dc0611f1d01d6030905a80cb0184082405580c206ca01ec0612109) (ReplayFast.packedGroup 5 0x47258e5100860f541758d7d01261e82013c2b71cb6046c71b4025804a39c415b8e48804b051420083a7008e00940008f4d1e923d3c0678133004e0c641ea868b03861c544ba89710ace0e52012c047056e3c2c7d98f7b019e03ec34586ad2312130c7da40198146001a008c0690022001c00d808d019900460038557000e00bc00d854f011a0044018800700560054046801b00460cbc006813706923574214846100320be4012885910b6214c42b81c300c200f47ee4025800e00ac02980230692003409b80151aba10bc046803312ca252c4b8803d00c20092019c007054200ac011842f065e070c34d83df0eb2051c38282ea803300543dd80f10e5600cc01a895512fe00644b740358386127c68a89668067070c42d8d1510c500c642f849f12d5004600380230056295c2a78429003602343278011005a14741034011800e023400a8823000e00ac01184290c9e295c04680150992263c2a7830f002100be003801b0a9e008c046802f0d06295c2aa8d6f03ce07c2017c0070056006c00a80230a9e3574217808d1c4200fc02480250916018413040259eca3cc40b38fc08047001c0119193003602340174023800e028c015864f001a023400a800b00d2155401184c3026e009417c867100a6166c1508032804b001c04680150aae10048f9800f0aaa00340124023800e01a42aa800b014600ac327800d011a005401182f9026e014c15080330b361402011c0070016028c00d800d011a00540428022804b34bc09b849312ca25bc4b5889512d2070c4678adf02d9008e262801f0045006e0348007006242ec0af808d002a0c240f485570526155400d8a190452464c83a800b19122e2404482f905e6100426282370b32158c00f803f20263cdc36c90208037001c015864f0aaa028c006808d002a04dc00d82f900a60a8401286710b36002c019c49312ce2524030840f12ca13ac01a4025800e38f4015401b8016001c015864f0aae00c485d80a3004a023400a84c5003e006c30e8417085602bc019808900460efc907402380463afc76880651d8d008e011809d011640a2019c401007e3b44011d02f00c640da00dc007011a005400f84c50aae028c012801b0112100401f8ed1205e018c1b790368037001c0128437011a00ac0068015003e131409b81450c9e00c405180230022001c029802b0c9e1554149855704c609ec13f820100b601ec40a8087003600cc0e1889b113a2d5445040339fa63e9c7e6805d1f0500c60038025011a005430a8653001601a421b84c505261e7c0184025800e023400a80251ad6474400584c500d20a4c8ca8031803e263a012c0070066))) (q (q (ReplayFast.packedGroup 4 0x1a42a789050232005447e8061002641cc00787a5121a006681a8f93087a412a009c001000e04d4034854f120a005447e8061118618ec09b8013002213ac14f847d0c9e0074486836f028a3e4c16385251ffa1d9c371802c802701c4003401180020112007c0151aba112a006c00111f6003c1658b43167e003459e400f97662ebc5d6800d80c202b2004d143000d000e000800711f604d48a18816800301a400180070002006c0118009232e039c01587ed078248a40628a19003210a403483070c9e00b41034009800e0004011801b001235ac1358235013d000600380150056008c00c842f065e006c006808d00020094008800904d601bc7588069001e004c264800b02ae04dc01f801f00fe3db479b81651f590026003800900d1009614386b88023001c011808d00a247cc4008d6a8003001c015800d0032008c046801100d2087402580512452014c00a814508020e9c2e29063003647cc09b80471b0a0f842178309004a009c01d80570d1a1a6400082b715fe01040ac8efe8003001c00c802b004610bc00883e1043a00546c2808d001a01a402585c520c610041d3814500a248a4029813723e60094013803b00ae1a3434c80d7000205a404a4027800e00ac006813705424254011842f065e107c230830900f21cac36f80271c9e) (ReplayFast.packedGroup 3 0x4a003c02b0996001a010c04b0ca203cc011803307c2005c025802b014e025c01040238056008a01ccbc505962d4a01bc2cb169d00d60188137007a00b2000c001010500ce000819e8063000408c4007864e001a017c001168900b6000929e805741cc00340279e6a001a012c00111f9008e0008300803f0004481401d8002243200dc001120900662a78006802f1554003401588fa001a009c0010349003e00380690aae00040038135026e01a408c854f00260b2c46985ad002a232c030801720e6003c3d2801911b5005e0008007026a04dc00982cb0b5a11f400b929e80270004009804f11f5004e0038001026a)) (q (ReplayFast.packedGroup 2 0x1c0078001002e001427180190952004c09a81370022016446d904b11a5004e09a804b0061001e09a804b07c2001427380348007001c00980670005001e012894d000e004c7ce81d5007100360068944802700945de82cb1699001e0128037178100160138007000a0084015840c800f00840158007005e) (q (ReplayFast.packedGroup 1 0x12c00b80010032002400a8029026a000c027800c800301a40138001004a004c0038017003200ac00d801f003a018427585a301be175a000c04b0056) (ReplayFast.packedGroup 0 0x409a800b026e124c016400180d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30056 : (runProg 6 (evenMask 217) (s30056,get4 s30056 0) p30056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h82 h91 h94 h95 h100 h103 h109 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s30056 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4224 u109 109),Z7623,(R u1 Z4 1)⟩,⟨(R u116 Z1003 116),(R Z5034 u109 109),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5550,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2949 121),Z6492,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4765 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1220,Z5150,Z1220,Z1220⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5686 u100 100) u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3327,(R Z6798 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4831 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 (R (R Z1602 u79 79) u91 91) 95),(R Z5314 u91 91),(R u95 (R (R Z1602 u79 79) u91 91) 95),(R u95 (R (R Z1602 u79 79) u91 91) 95)⟩,⟨(R u121 Z2551 121),Z5815,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3583,Z6919,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4898 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1831,(R Z5434 u91 91),Z1831,Z1831⟩,⟨Z2770,(R Z6048 u82 82),Z2770,Z2770⟩,⟨Z3827,(R Z7207 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4500 u100 100),Z7724,(R u65 Z23 65)⟩,⟨Z1075,Z5062,Z1075,Z1075⟩,⟨(R u46 Z2137 46),(R Z5600 u109 109),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6660,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z292,(R (R Z4783 u12 12) u76 76),Z292,Z292⟩,⟨(R u57 Z1242 57),Z5198,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5734,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3384,Z6818,Z3384,Z3384⟩⟩,⟨⟨Z476,(R (R (R Z4847 u12 12) u76 76) u100 100),Z476,Z476⟩,⟨(R u65 Z1695 65),(R Z5353 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),(R Z5832 u109 109),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3644,Z6974,Z3644,Z3644⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4936,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z5459 u91 91),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨Z2828,Z6204,Z2828,Z2828⟩,⟨Z3875,Z7300,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4733 u12 12) u76 76),Z7836,(R u1 Z40 1)⟩,⟨Z1129,Z5087,Z1129,Z1129⟩,⟨Z2207,(R Z5627 u109 109),Z2207,Z2207⟩,⟨(R u121 Z3046 121),Z6724,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R Z5248 u100 100),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2433,(R Z5764 u109 109),Z2433,Z2433⟩,⟨Z3472,Z6862,Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R Z4865 u12 12) u76 76),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1737,Z5378,Z1737,Z1737⟩,⟨Z2659,Z5851,Z2659,Z2659⟩,⟨Z3712,Z7055,Z3712,Z3712⟩⟩,⟨⟨Z879,(R Z4971 u109 109),Z879,Z879⟩,⟨Z1969,(R Z5478 u91 91),Z1969,Z1969⟩,⟨Z2864,Z6292,Z2864,Z2864⟩,⟨(R (R (R Z3990 u12 12) u76 76) u91 91),Z7469,(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4749 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5119 u109 109),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2242,(R Z5663 u100 100),Z2242,Z2242⟩,⟨(R (R Z3232 u61 61) u64 64),Z6756,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4815 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1416 28),(R Z5286 u109 109),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5785,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3528,Z6889,Z3528,Z3528⟩⟩,⟨⟨Z653,(R (R (R Z4881 u12 12) u76 76) u109 109),Z653,Z653⟩,⟨Z1788,(R Z5396 u109 109),Z1788,Z1788⟩,⟨(R u116 (R Z2718 u100 100) 116),Z5972,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,⟨Z3782,Z7148,Z3782,Z3782⟩⟩,⟨⟨Z966,(R Z4997 u100 100),Z966,Z966⟩,⟨Z2030,(R Z5498 u91 91),Z2030,Z2030⟩,⟨Z2907,Z6404,Z2907,Z2907⟩,⟨(R (R Z4026 u12 12) u76 76),(R Z7549 u82 82),(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4274,Z7662,(R u1 Z10 1)⟩,⟨Z1023,Z5040,Z1023,Z1023⟩,⟨Z2083,(R Z5563 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6516,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1224,(R Z5168 u109 109),Z1224,Z1224⟩,⟨(R u46 Z2297 46),(R Z5699 u100 100),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3341,(R Z6802 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4835 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,(R (R Z5319 u91 91) u109 109),Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5820 u109 109),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3593,Z6927,Z3593,Z3593⟩⟩,⟨⟨Z758,(R (R Z4902 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1841 u52 52),(R Z5441 u91 91),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u126 Z2806 126),Z6076,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3833,Z7234,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4524 u109 109),Z7800,(R u65 Z28 65)⟩,⟨Z1082,Z5066,Z1082,Z1082⟩,⟨Z2164,(R Z5609 u109 109),Z2164,Z2164⟩,⟨Z3018,Z6688,Z3018,Z3018⟩⟩,⟨⟨Z296,(R (R (R Z4787 u12 12) u76 76) u100 100),Z296,Z296⟩,⟨(R u121 Z1271 121),(R Z5212 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z5748,Z2401,Z2401⟩,⟨Z3390,Z6828,Z3390,Z3390⟩⟩,⟨⟨Z486,(R (R (R Z4851 u12 12) u76 76) u109 109),Z486,Z486⟩,⟨(R u65 Z1703 65),(R Z5357 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),(R Z5836 u109 109),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3651,Z6988,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R Z4944 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,(R (R Z5465 u91 91) u109 109),Z1925,Z1925⟩,⟨Z2836,Z6224,Z2836,Z2836⟩,⟨Z3883,Z7327,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4737 u12 12) u76 76),Z7847,(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R (R Z5094 u91 91) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,(R Z5631 u109 109),Z2220,Z2220⟩,⟨(R u121 Z3058 121),Z6733,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1367 u31 31),Z5266,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2452 u79 79) u103 103),Z5768,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3496,Z6868,Z3496,Z3496⟩⟩,⟨⟨Z602,(R (R Z4869 u12 12) u76 76),Z602,Z602⟩,⟨Z1755,(R Z5382 u109 109),Z1755,Z1755⟩,⟨(R u116 Z2696 116),Z5864,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3722,(R Z7068 u82 82),Z3722,Z3722⟩⟩,⟨⟨Z888,Z4978,Z888,Z888⟩,⟨(R Z1975 u110 110),(R (R Z5482 u91 91) u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2873,Z6324,Z2873,Z2873⟩,⟨(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7495 u82 82),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4753 u12 12) u76 76) u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1197,(R Z5129 u100 100),Z1197,Z1197⟩,⟨Z2247,(R Z5667 u100 100),Z2247,Z2247⟩,⟨Z3254,Z6764,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4819 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5290 u109 109),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2507,(R Z5789 u109 109),Z2507,Z2507⟩,⟨Z3546,Z6895,Z3546,Z3546⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4885 u12 12) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1805,Z5400,Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),Z5988,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3787,Z7158,Z3787,Z3787⟩⟩,⟨⟨Z970,Z5008,Z970,Z970⟩,⟨Z2042,(R Z5505 u91 91),Z2042,Z2042⟩,⟨Z2914,Z6428,Z2914,Z2914⟩,⟨(R (R Z4046 u12 12) u76 76),Z7570,(R (R Z4046 u12 12) u76 76),(R (R Z4046 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4362 u91 91),Z7678,(R u1 Z15 1)⟩,⟨Z1046,Z5050,Z1046,Z1046⟩,⟨(R u57 Z2099 57),Z5578,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2957 121),Z6604,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,(R (R Z4775 u12 12) u76 76),Z267,Z267⟩,⟨Z1229,Z5178,Z1229,Z1229⟩,⟨Z2310,Z5713,Z2310,Z2310⟩,⟨Z3355,Z6807,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5326 u91 91),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2587 116),(R Z5824 u109 109),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3616,Z6939,Z3616,Z3616⟩⟩,⟨⟨Z782,Z4910,Z782,Z782⟩,⟨Z1879,(R (R (R Z5446 u91 91) u100 100) u109 109),Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z6100,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3854,Z7268,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4624 u109 109),Z7812,(R u65 Z32 65)⟩,⟨Z1105,Z5071,Z1105,Z1105⟩,⟨(R Z2183 u110 110),Z5613,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3022 57),Z6714,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4791 u12 12) u76 76) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1288,(R Z5217 u91 91),Z1288,Z1288⟩,⟨Z2408,Z5755,Z2408,Z2408⟩,⟨Z3427,Z6834,Z3427,Z3427⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4856 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1715,(R Z5365 u109 109),Z1715,Z1715⟩,⟨(R u116 Z2647 116),Z5842,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3663,Z7017,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4958 u91 91) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,(R Z5469 u91 91),Z1951,Z1951⟩,⟨Z2850,Z6244,Z2850,Z2850⟩,⟨(R Z3927 u100 100),(R Z7403 u82 82),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4741 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R Z5100 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2232,Z5637,Z2232,Z2232⟩,⟨(R (R Z3120 u92 92) u128 128),Z6742,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1399 28),Z5273,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2459,Z5772,Z2459,Z2459⟩,⟨Z3503,Z6875,Z3503,Z3503⟩⟩,⟨⟨Z621,(R (R Z4873 u12 12) u76 76),Z621,Z621⟩,⟨(R Z1760 u100 100),Z5388,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2703 116),Z5868,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3756,Z7077,Z3756,Z3756⟩⟩,⟨⟨Z938,Z4984,Z938,Z938⟩,⟨(R u7 Z1986 7),(R (R Z5486 u91 91) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2877 u103 103),Z6348,(R Z2877 u103 103),(R Z2877 u103 103)⟩,⟨(R (R Z4010 u12 12) u76 76),(R Z7508 u82 82),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4757 u12 12) u76 76),Z179,Z179⟩,⟨Z1205,Z5138,Z1205,Z1205⟩,⟨Z2254,(R Z5673 u100 100),Z2254,Z2254⟩,⟨(R Z3258 u128 128),(R Z6779 u82 82),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4823 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u95 Z1485 95),Z5303,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u121 Z2535 121),(R Z5793 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,Z6900,Z3551,Z3551⟩⟩,⟨⟨Z689,(R (R Z4889 u12 12) u76 76),Z689,Z689⟩,⟨(R Z1817 u103 103),Z5414,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2748,Z6016,Z2748,Z2748⟩,⟨Z3805,Z7173,Z3805,Z3805⟩⟩,⟨⟨(R u28 Z975 28),Z5014,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2052,(R Z5513 u109 109),Z2052,Z2052⟩,⟨(R u116 Z2923 116),Z6448,(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨Z4121,Z7584,Z4121,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4462,Z7707,(R u65 Z19 65)⟩,⟨Z1070,Z5057,Z1070,Z1070⟩,⟨(R u121 Z2123 121),Z5585,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z6640,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,(R (R Z4779 u12 12) u76 76),Z287,Z287⟩,⟨Z1233,Z5191,Z1233,Z1233⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5727 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3373,Z6813,Z3373,Z3373⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5344 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,(R Z5828 u109 109),Z2625,Z2625⟩,⟨Z3635,(R Z6951 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z799,(R Z4922 u91 91),Z799,Z799⟩,⟨Z1897,(R (R Z5452 u91 91) u100 100),Z1897,Z1897⟩,⟨Z2821,(R Z6180 u82 82),Z2821,Z2821⟩,⟨Z3861,Z7283,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4668,Z7827,(R u1 Z36 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5078,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z2188 u110 110),(R Z5617 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3032 57),Z6718,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4795 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5234,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2423,Z5760,Z2423,Z2423⟩,⟨Z3449,Z6857,Z3449,Z3449⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4861 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1728,(R Z5374 u109 109),Z1728,Z1728⟩,⟨Z2655,Z5847,Z2655,Z2655⟩,⟨Z3690,Z7030,Z3690,Z3690⟩⟩,⟨⟨Z871,(R Z4962 u91 91),Z871,Z871⟩,⟨Z1960,(R (R Z5473 u91 91) u109 109),Z1960,Z1960⟩,⟨Z2855,Z6268,Z2855,Z2855⟩,⟨(R (R Z3980 u12 12) u76 76),Z7426,(R (R Z3980 u12 12) u76 76),(R (R Z3980 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4745 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5110,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2236,Z5649,Z2236,Z2236⟩,⟨(R u126 Z3197 126),Z6749,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1407 28),(R Z5277 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2485,Z5780,Z2485,Z2485⟩,⟨Z3517,Z6885,Z3517,Z3517⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R (R Z4877 u12 12) u76 76) u109 109),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1765,(R Z5392 u109 109),Z1765,Z1765⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5956,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3775,Z7100,Z3775,Z3775⟩⟩,⟨⟨Z943,(R Z4991 u100 100),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5490 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6376 u82 82),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7541 u82 82),(R (R (R Z4018 u12 12) u76 76) u109 109),(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4761 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1212,Z5143,Z1212,Z1212⟩,⟨Z2271,(R (R Z5682 u100 100) u109 109),Z2271,Z2271⟩,⟨Z3320,Z6788,Z3320,Z3320⟩⟩,⟨⟨Z387,(R (R Z4827 u12 12) u76 76),Z387,Z387⟩,⟨(R u95 Z1583 95),Z5307,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u121 Z2544 121),Z5800,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,Z6909,Z3568,Z3568⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4893 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1823,(R Z5426 u91 91),Z1823,Z1823⟩,⟨Z2764,Z6032,Z2764,Z2764⟩,⟨Z3823,Z7185,Z3823,Z3823⟩⟩,⟨⟨Z982,(R Z5029 u109 109),Z982,Z982⟩,⟨Z2070,Z5540,Z2070,Z2070⟩,⟨(R u57 Z2945 57),Z6472,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4176,Z7608,Z4176,Z4176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4236,Z7624,(R u1 Z5 1)⟩,⟨(R u116 Z1006 116),(R Z5035 u109 109),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5559 u109 109),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z2950 121),Z6504,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4766 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1221,Z5151,Z1221,Z1221⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5687 u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3328,(R Z6799 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4832 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 (R Z1603 u79 79) 95),(R (R Z5315 u91 91) u100 100),(R u95 (R Z1603 u79 79) 95),(R u95 (R Z1603 u79 79) 95)⟩,⟨Z2556,(R Z5817 u109 109),Z2556,Z2556⟩,⟨Z3585,Z6920,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4899 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,(R (R Z5435 u91 91) u109 109),Z1833,Z1833⟩,⟨Z2771,Z6052,Z2771,Z2771⟩,⟨Z3828,(R Z7212 u82 82),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4502 u100 100),Z7731,(R u65 Z25 65)⟩,⟨Z1076,Z5063,Z1076,Z1076⟩,⟨(R u46 Z2147 46),Z5601,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6664,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z293,(R (R (R Z4784 u12 12) u76 76) u91 91),Z293,Z293⟩,⟨(R u57 Z1248 57),(R Z5200 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5735,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3385,Z6821,Z3385,Z3385⟩⟩,⟨⟨Z483,(R (R (R Z4848 u12 12) u76 76) u100 100),Z483,Z483⟩,⟨(R u65 Z1698 65),(R Z5354 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),(R Z5833 u109 109),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3645,Z6977,Z3645,Z3645⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4937 u91 91),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1922 u109 109),(R Z5461 u91 91),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2830,Z6208,Z2830,Z2830⟩,⟨Z3880,Z7302,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4734 u12 12) u76 76),Z7841,(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5089 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R Z5628 u109 109),Z2210,Z2210⟩,⟨(R u121 Z3047 121),Z6725,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1343 28),(R (R Z5250 u100 100) u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z5765 u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3473,Z6864,Z3473,Z3473⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4866 u12 12) u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1743,Z5379,Z1743,Z1743⟩,⟨Z2665,Z5854,Z2665,Z2665⟩,⟨Z3713,Z7060,Z3713,Z3713⟩⟩,⟨⟨Z882,Z4972,Z882,Z882⟩,⟨(R Z1971 u110 110),(R Z5479 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2866,Z6300,Z2866,Z2866⟩,⟨(R (R (R Z3992 u12 12) u76 76) u91 91),(R Z7489 u82 82),(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4750 u12 12) u76 76),Z141,Z141⟩,⟨Z1182,Z5125,Z1182,Z1182⟩,⟨Z2243,(R (R Z5664 u100 100) u109 109),Z2243,Z2243⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6757,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4816 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5287 u109 109),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5786,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3530,Z6890,Z3530,Z3530⟩⟩,⟨⟨Z654,(R (R (R Z4882 u12 12) u76 76) u109 109),Z654,Z654⟩,⟨Z1789,Z5397,Z1789,Z1789⟩,⟨Z2719,(R Z5976 u82 82),Z2719,Z2719⟩,⟨Z3783,Z7151,Z3783,Z3783⟩⟩,⟨⟨(R Z967 u91 91),(R Z4998 u100 100),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2036,(R Z5499 u91 91),Z2036,Z2036⟩,⟨Z2908,Z6408,Z2908,Z2908⟩,⟨(R (R Z4030 u12 12) u76 76),(R Z7557 u82 82),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4306,Z7663,(R u1 Z12 1)⟩,⟨Z1032,Z5041,Z1032,Z1032⟩,⟨(R u57 Z2086 57),(R Z5565 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6520,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1225,(R Z5169 u109 109),Z1225,Z1225⟩,⟨(R u46 Z2299 46),(R Z5701 u100 100),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3351,(R Z6803 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4836 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1623 28),(R Z5320 u91 91),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5821 u109 109),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3594,(R Z6932 u82 82),Z3594,Z3594⟩⟩,⟨⟨Z762,(R (R Z4903 u12 12) u76 76),Z762,Z762⟩,⟨(R Z1843 u52 52),(R (R Z5443 u91 91) u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2807 126),Z6080,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3835,Z7265,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4560 u109 109),Z7802,(R u65 Z29 65)⟩,⟨Z1088,Z5068,Z1088,Z1088⟩,⟨Z2166,Z5610,Z2166,Z2166⟩,⟨(R u57 Z3019 57),Z6692,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z297,(R (R Z4788 u12 12) u76 76),Z297,Z297⟩,⟨(R u121 Z1279 121),(R (R Z5214 u91 91) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2402,Z5750,Z2402,Z2402⟩,⟨Z3415,Z6831,Z3415,Z3415⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4852 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5359 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2643 116),(R Z5837 u109 109),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3653,Z7010,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z817 1),(R Z4953 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R Z5466 u91 91),Z1928,Z1928⟩,⟨Z2837,Z6232,Z2837,Z2837⟩,⟨Z3884,Z7329,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4738 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R Z5095 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,Z5632,Z2222,Z2222⟩,⟨Z3071,(R Z6734 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R Z4804 u12 12) u76 76) u91 91),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u28 Z1395 28),Z5268,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),Z5769,(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨Z3498,Z6869,Z3498,Z3498⟩⟩,⟨⟨Z603,(R (R Z4870 u12 12) u76 76),Z603,Z603⟩,⟨Z1756,Z5383,Z1756,Z1756⟩,⟨(R u116 Z2697 116),Z5865,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3742,Z7074,Z3742,Z3742⟩⟩,⟨⟨Z917,Z4981,Z917,Z917⟩,⟨(R Z1976 u110 110),(R (R Z5483 u91 91) u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2874 u103 103),Z6328,(R Z2874 u103 103),(R Z2874 u103 103)⟩,⟨(R (R (R Z4003 u12 12) u76 76) u100 100),(R Z7496 u82 82),(R (R (R Z4003 u12 12) u76 76) u100 100),(R (R (R Z4003 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4754 u12 12) u76 76),Z164,Z164⟩,⟨Z1198,(R (R Z5130 u100 100) u109 109),Z1198,Z1198⟩,⟨Z2248,(R Z5668 u100 100),Z2248,Z2248⟩,⟨(R u95 Z3255 95),(R Z6765 u82 82),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4820 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5291 u109 109),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2509 57),(R Z5790 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z6896,Z3547,Z3547⟩⟩,⟨⟨Z679,(R (R Z4886 u12 12) u76 76),Z679,Z679⟩,⟨(R (R Z1813 u100 100) u103 103),Z5401,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6004,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3789,Z7163,Z3789,Z3789⟩⟩,⟨⟨Z971,Z5009,Z971,Z971⟩,⟨Z2044,(R Z5507 u91 91),Z2044,Z2044⟩,⟨(R u116 Z2916 116),Z6432,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z4056,Z7573,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4392 u109 109),Z7679,(R u1 Z16 1)⟩,⟨Z1049,Z5051,Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z5580,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2958 121),Z6612,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R (R (R Z4776 u12 12) u76 76) u109 109),Z268,Z268⟩,⟨Z1230,Z5184,Z1230,Z1230⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5715,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3357,Z6810,Z3357,Z3357⟩⟩,⟨⟨Z436,(R (R (R Z4840 u12 12) u76 76) u100 100),Z436,Z436⟩,⟨Z1659,(R Z5328 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2598 116),(R Z5825 u109 109),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3617,Z6941,Z3617,Z3617⟩⟩,⟨⟨(R Z783 u12 12),Z4911,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1893,(R (R Z5447 u91 91) u100 100),Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6124,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3858,Z7273,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4633 u109 109),Z7814,(R u65 Z33 65)⟩,⟨Z1106,Z5072,Z1106,Z1106⟩,⟨(R Z2185 u110 110),Z5614,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3029 57),Z6715,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4792 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1290 28),(R Z5218 u91 91),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2413,Z5756,Z2413,Z2413⟩,⟨Z3428,Z6835,Z3428,Z3428⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4857 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1723,Z5366,Z1723,Z1723⟩,⟨(R u116 Z2649 116),Z5843,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3665,Z7022,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z853 65),(R Z4959 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1953,(R Z5470 u91 91),Z1953,Z1953⟩,⟨Z2851,Z6248,Z2851,Z2851⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7404 u82 82),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4742 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5101 u91 91),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2233,Z5639,Z2233,Z2233⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6743,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1401 28),Z5274,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2463,Z5773,Z2463,Z2463⟩,⟨Z3505,Z6877,Z3505,Z3505⟩⟩,⟨⟨Z625,(R (R Z4874 u12 12) u76 76),Z625,Z625⟩,⟨(R Z1761 u100 100),Z5389,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2705 116),Z5869,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3757,(R Z7087 u82 82),Z3757,Z3757⟩⟩,⟨⟨Z940,Z4985,Z940,Z940⟩,⟨(R u7 Z1987 7),(R (R Z5487 u91 91) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,(R Z6352 u82 82),Z2878,Z2878⟩,⟨(R (R Z4012 u12 12) u76 76),(R Z7509 u82 82),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4758 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1207,Z5139,Z1207,Z1207⟩,⟨Z2256,(R Z5678 u100 100),Z2256,Z2256⟩,⟨Z3317,Z6780,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4824 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 Z1487 95),Z5304,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u121 Z2538 121),(R Z5795 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3563,Z6901,Z3563,Z3563⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4890 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1819,Z5415,Z1819,Z1819⟩,⟨Z2757,Z6020,Z2757,Z2757⟩,⟨Z3806,(R Z7174 u82 82),Z3806,Z3806⟩⟩,⟨⟨Z976,Z5016,Z976,Z976⟩,⟨Z2053,Z5514,Z2053,Z2053⟩,⟨(R Z2928 u128 128),Z6452,(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨Z4123,Z7587,Z4123,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4469 u100 100),Z7708,(R u65 Z20 65)⟩,⟨Z1072,(R Z5058 u91 91),Z1072,Z1072⟩,⟨(R u121 Z2125 121),(R Z5588 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z6644,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z288,(R (R Z4780 u12 12) u76 76),Z288,Z288⟩,⟨Z1234,(R Z5193 u91 91),Z1234,Z1234⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5730 u109 109),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3375,Z6814,Z3375,Z3375⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1689 65),Z5345,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,(R Z5829 u109 109),Z2626,Z2626⟩,⟨Z3639,(R Z6955 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z800,(R Z4929 u109 109),Z800,Z800⟩,⟨Z1903,(R Z5454 u91 91),Z1903,Z1903⟩,⟨Z2825,Z6184,Z2825,Z2825⟩,⟨Z3862,(R Z7293 u82 82),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4693,Z7829,(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),(R Z5080 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,Z5618,Z2189,Z2189⟩,⟨(R u57 Z3033 57),Z6719,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4796 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5237,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2425,(R Z5761 u109 109),Z2425,Z2425⟩,⟨Z3469,Z6858,Z3469,Z3469⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4862 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1729,Z5375,Z1729,Z1729⟩,⟨Z2656,Z5848,Z2656,Z2656⟩,⟨Z3691,Z7037,Z3691,Z3691⟩⟩,⟨⟨Z873,(R Z4963 u91 91),Z873,Z873⟩,⟨Z1962,(R Z5474 u91 91),Z1962,Z1962⟩,⟨Z2856,Z6272,Z2856,Z2856⟩,⟨(R (R Z3982 u12 12) u76 76),Z7461,(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4746 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z5112,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2238,(R Z5653 u100 100),Z2238,Z2238⟩,⟨(R u126 Z3204 126),(R Z6750 u82 82),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1409 28),Z5278,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2487,Z5782,Z2487,Z2487⟩,⟨Z3519,Z6886,Z3519,Z3519⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4878 u12 12) u76 76) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1773,(R Z5393 u109 109),Z1773,Z1773⟩,⟨(R u116 (R Z2715 u100 100) 116),Z5960,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,⟨Z3776,Z7120,Z3776,Z3776⟩⟩,⟨⟨Z944,(R Z4993 u100 100),Z944,Z944⟩,⟨(R u7 Z1995 7),(R Z5491 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6380 u82 82),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R (R (R Z4020 u12 12) u76 76) u109 109),(R Z7542 u82 82),(R (R (R Z4020 u12 12) u76 76) u109 109),(R (R (R Z4020 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4762 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1213,Z5145,Z1213,Z1213⟩,⟨Z2274,(R (R Z5683 u100 100) u109 109),Z2274,Z2274⟩,⟨Z3322,(R Z6793 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4828 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1588 95),Z5309,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u121 Z2547 121),Z5801,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z6911,Z3570,Z3570⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4895 u12 12) u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1825,(R Z5430 u91 91),Z1825,Z1825⟩,⟨Z2766,Z6036,Z2766,Z2766⟩,⟨Z3824,(R Z7188 u82 82),Z3824,Z3824⟩⟩,⟨⟨(R u28 Z984 28),(R Z5030 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2071,(R Z5543 u109 109),Z2071,Z2071⟩,⟨(R u57 Z2946 57),Z6476,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4216,Z7609,Z4216,Z4216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4240,Z7639,(R u1 Z6 1)⟩,⟨(R u116 Z1015 116),Z5038,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5561 u109 109),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2951 121),Z6508,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4767 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R Z5165 u109 109),Z1222,Z1222⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5688 u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3331,(R Z6800 u82 82),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4833 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 (R (R Z1604 u79 79) u91 91) 95),(R Z5317 u91 91),(R u95 (R (R Z1604 u79 79) u91 91) 95),(R u95 (R (R Z1604 u79 79) u91 91) 95)⟩,⟨Z2560,(R Z5818 u109 109),Z2560,Z2560⟩,⟨Z3589,Z6924,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4900 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1836,(R Z5436 u91 91),Z1836,Z1836⟩,⟨(R u126 Z2800 126),Z6056,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3829,Z7219,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4510 u100 100),Z7798,(R u65 Z26 65)⟩,⟨Z1077,Z5064,Z1077,Z1077⟩,⟨(R u46 Z2154 46),Z5607,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6672,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z294,(R (R Z4785 u12 12) u76 76),Z294,Z294⟩,⟨(R u121 Z1268 121),Z5201,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5736,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3386,Z6824,Z3386,Z3386⟩⟩,⟨⟨Z484,(R (R Z4849 u12 12) u76 76),Z484,Z484⟩,⟨(R u65 Z1700 65),(R (R Z5355 u100 100) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),(R Z5834 u109 109),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3647,Z6978,Z3647,Z3647⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4941,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z5463 u91 91),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨Z2832,Z6212,Z2832,Z2832⟩,⟨Z3881,(R Z7307 u82 82),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4735 u12 12) u76 76),Z7843,(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R (R Z5090 u91 91) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2215,(R Z5629 u109 109),Z2215,Z2215⟩,⟨(R u121 Z3055 121),Z6726,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1344 28),(R Z5253 u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5766 u109 109),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3493,Z6865,Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R (R Z4867 u12 12) u76 76),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1744,Z5380,Z1744,Z1744⟩,⟨(R u116 Z2693 116),Z5856,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3718,Z7061,Z3718,Z3718⟩⟩,⟨⟨Z884,Z4975,Z884,Z884⟩,⟨(R Z1972 u110 110),(R Z5480 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2869,Z6304,Z2869,Z2869⟩,⟨(R (R Z3998 u12 12) u76 76),(R Z7490 u82 82),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4751 u12 12) u76 76),Z160,Z160⟩,⟨Z1193,(R Z5127 u100 100),Z1193,Z1193⟩,⟨Z2244,(R Z5665 u100 100),Z2244,Z2244⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6759,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4817 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1447,(R Z5288 u109 109),Z1447,Z1447⟩,⟨(R (R Z2504 u110 110) u128 128),Z5787,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3534,Z6893,Z3534,Z3534⟩⟩,⟨⟨Z657,(R (R Z4883 u12 12) u76 76),Z657,Z657⟩,⟨Z1790,Z5398,Z1790,Z1790⟩,⟨Z2735,Z5980,Z2735,Z2735⟩,⟨Z3784,Z7153,Z3784,Z3784⟩⟩,⟨⟨(R Z968 u91 91),Z5002,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2038,(R Z5502 u91 91),Z2038,Z2038⟩,⟨(R u116 Z2910 116),Z6420,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R (R Z4031 u12 12) u76 76),(R Z7565 u82 82),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4308,Z7668,(R u1 Z13 1)⟩,⟨Z1038,Z5047,Z1038,Z1038⟩,⟨(R u57 Z2089 57),Z5569,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6524,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4773 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1226,(R Z5170 u109 109),Z1226,Z1226⟩,⟨(R u46 Z2300 46),(R Z5709 u109 109),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3352,(R Z6805 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4837 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5321 u91 91),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5822 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3596,Z6933,Z3596,Z3596⟩⟩,⟨⟨Z774,Z4904,Z774,Z774⟩,⟨(R Z1844 u52 52),(R (R Z5444 u91 91) u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2809 126),Z6084,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3837,Z7266,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4564,Z7808,(R u65 Z30 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5069,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2171,Z5611,Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z6708,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z298,(R (R Z4789 u12 12) u76 76),Z298,Z298⟩,⟨(R u121 Z1280 121),(R Z5215 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2404,(R Z5753 u109 109),Z2404,Z2404⟩,⟨Z3422,Z6832,Z3422,Z3422⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4853 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1706,(R Z5361 u100 100),Z1706,Z1706⟩,⟨(R u116 Z2645 116),Z5838,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3658,Z7011,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z823 1),(R Z4955 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R Z5467 u91 91),Z1931,Z1931⟩,⟨Z2839,Z6236,Z2839,Z2839⟩,⟨Z3885,Z7389,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R Z5096 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,Z5633,Z2224,Z2224⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6740,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R (R (R (R Z4805 u12 12) u76 76) u91 91) u109 109),Z334,Z334⟩,⟨(R u28 Z1396 28),(R Z5269 u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2454,Z5770,Z2454,Z2454⟩,⟨Z3500,Z6870,Z3500,Z3500⟩⟩,⟨⟨Z609,(R (R Z4871 u12 12) u76 76),Z609,Z609⟩,⟨Z1758,Z5384,Z1758,Z1758⟩,⟨(R u116 Z2699 116),Z5866,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3752,Z7075,Z3752,Z3752⟩⟩,⟨⟨Z926,Z4982,Z926,Z926⟩,⟨(R u7 Z1981 7),(R (R Z5484 u91 91) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2875 u103 103),Z6332,(R Z2875 u103 103),(R Z2875 u103 103)⟩,⟨(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7498 u82 82),(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4755 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1203,(R Z5132 u100 100),Z1203,Z1203⟩,⟨Z2250,(R Z5670 u100 100),Z2250,Z2250⟩,⟨(R u95 Z3256 95),Z6766,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4821 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5293,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z5791 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,Z6897,Z3548,Z3548⟩⟩,⟨⟨Z680,(R (R Z4887 u12 12) u76 76),Z680,Z680⟩,⟨(R (R Z1814 u100 100) u103 103),Z5402,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6008,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3801,Z7164,Z3801,Z3801⟩⟩,⟨⟨(R u28 Z972 28),Z5010,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2047,(R Z5508 u91 91),Z2047,Z2047⟩,⟨(R u116 Z2917 116),Z6436,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z4068,Z7582,Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4396,Z7686,(R u1 Z17 1)⟩,⟨Z1051,Z5052,Z1051,Z1051⟩,⟨(R u121 Z2117 121),Z5581,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),Z6632,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,(R (R Z4777 u12 12) u76 76),Z269,Z269⟩,⟨Z1231,Z5187,Z1231,Z1231⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5718,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3359,Z6811,Z3359,Z3359⟩⟩,⟨⟨Z440,(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z5332 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u82 82),(R Z5826 u109 109),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3620,(R Z6946 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R Z784 u12 12),(R Z4913 u109 109),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1894,(R (R Z5448 u91 91) u100 100),Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z6168,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,Z7274,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4644 u109 109),Z7823,(R u65 Z34 65)⟩,⟨Z1118,(R Z5073 u91 91),Z1118,Z1118⟩,⟨Z2186,Z5615,Z2186,Z2186⟩,⟨(R u57 Z3030 57),Z6716,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4793 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z1291 28),(R Z5227 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2417,Z5757,Z2417,Z2417⟩,⟨Z3443,Z6838,Z3443,Z3443⟩⟩,⟨⟨Z506,(R (R Z4859 u12 12) u76 76),Z506,Z506⟩,⟨Z1724,Z5371,Z1724,Z1724⟩,⟨Z2651,Z5844,Z2651,Z2651⟩,⟨Z3670,Z7026,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),(R Z4960 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,(R Z5471 u91 91),Z1954,Z1954⟩,⟨Z2852,Z6252,Z2852,Z2852⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7408 u82 82),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5103 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2234,Z5642,Z2234,Z2234⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6745,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4809 u12 12) u76 76) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1403 28),Z5275,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2472,Z5778,Z2472,Z2472⟩,⟨Z3506,Z6880,Z3506,Z3506⟩⟩,⟨⟨Z631,(R (R Z4875 u12 12) u76 76),Z631,Z631⟩,⟨(R Z1762 u100 100),(R Z5390 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2707 116),Z5871,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3762,(R Z7088 u82 82),Z3762,Z3762⟩⟩,⟨⟨Z941,Z4987,Z941,Z941⟩,⟨(R u7 Z1990 7),(R Z5488 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,(R Z6356 u82 82),Z2888,Z2888⟩,⟨(R (R Z4014 u12 12) u76 76),(R Z7518 u82 82),(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4759 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1209,(R Z5140 u109 109),Z1209,Z1209⟩,⟨Z2259,(R (R Z5680 u100 100) u109 109),Z2259,Z2259⟩,⟨Z3318,Z6785,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4825 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1498 u94 94),Z5305,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2541 121),Z5797,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z6902,Z3564,Z3564⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4891 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1820,Z5417,Z1820,Z1820⟩,⟨Z2758,Z6028,Z2758,Z2758⟩,⟨Z3818,Z7175,Z3818,Z3818⟩⟩,⟨⟨(R u28 Z978 28),Z5017,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2054,(R Z5522 u100 100),Z2054,Z2054⟩,⟨(R u57 Z2939 57),Z6464,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4171,Z7605,Z4171,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4474 u100 100),Z7713,(R u65 Z21 65)⟩,⟨Z1073,Z5059,Z1073,Z1073⟩,⟨(R Z2131 u109 109),(R (R Z5590 u100 100) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2963 121),Z6652,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,(R (R Z4781 u12 12) u76 76),Z289,Z289⟩,⟨Z1235,Z5194,Z1235,Z1235⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5731 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3378,Z6815,Z3378,Z3378⟩⟩,⟨⟨Z472,(R (R (R Z4845 u12 12) u76 76) u100 100),Z472,Z472⟩,⟨(R u65 Z1692 65),Z5350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2631,(R Z5830 u109 109),Z2631,Z2631⟩,⟨Z3641,Z6963,Z3641,Z3641⟩⟩,⟨⟨Z804,Z4932,Z804,Z804⟩,⟨(R (R Z1918 u103 103) u109 109),(R (R Z5456 u91 91) u109 109),(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,⟨Z2826,Z6188,Z2826,Z2826⟩,⟨Z3866,Z7294,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4709,Z7833,(R u1 Z38 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5081,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2196,(R Z5625 u109 109),Z2196,Z2196⟩,⟨(R u57 Z3034 57),Z6720,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4797 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5240,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2426,(R Z5762 u109 109),Z2426,Z2426⟩,⟨Z3470,Z6859,Z3470,Z3470⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4863 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1734,Z5376,Z1734,Z1734⟩,⟨Z2657,Z5849,Z2657,Z2657⟩,⟨Z3696,Z7046,Z3696,Z3696⟩⟩,⟨⟨Z875,(R Z4965 u91 91),Z875,Z875⟩,⟨Z1963,(R Z5475 u91 91),Z1963,Z1963⟩,⟨Z2860,Z6276,Z2860,Z2860⟩,⟨(R (R Z3986 u12 12) u76 76),Z7463,(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4747 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5114,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2239,(R (R Z5655 u100 100) u109 109),Z2239,Z2239⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6751,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4813 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1412 28),Z5280,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2489,Z5783,Z2489,Z2489⟩,⟨Z3521,(R Z6887 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z4879 u12 12) u76 76) u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1779,(R Z5394 u109 109),Z1779,Z1779⟩,⟨(R u116 (R Z2716 u100 100) 116),Z5964,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,⟨Z3778,Z7145,Z3778,Z3778⟩⟩,⟨⟨Z950,(R (R Z4994 u100 100) u109 109),Z950,Z950⟩,⟨(R u7 Z1996 7),(R Z5492 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6392 u82 82),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7547 u82 82),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4763 u12 12) u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1217,Z5148,Z1217,Z1217⟩,⟨Z2280,(R (R Z5684 u100 100) u109 109),Z2280,Z2280⟩,⟨Z3324,(R Z6794 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4829 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1594 95),Z5310,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u121 Z2548 121),Z5802,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z6912,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4896 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1827,(R Z5432 u91 91),Z1827,Z1827⟩,⟨Z2767,Z6040,Z2767,Z2767⟩,⟨Z3825,Z7189,Z3825,Z3825⟩⟩,⟨⟨(R u28 Z987 28),(R Z5031 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2072,Z5544,Z2072,Z2072⟩,⟨(R u57 Z2947 57),Z6480,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4221 u109 109),Z7613,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4252,Z7660,(R u1 Z7 1)⟩,⟨(R (R Z1017 u82 82) u92 92),Z5039,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5562 u109 109),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z2952 121),Z6512,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4768 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1223,(R Z5167 u109 109),Z1223,Z1223⟩,⟨(R u46 Z2296 46),(R Z5691 u100 100),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3335,(R Z6801 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4834 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R Z5318 u91 91),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5819 u109 109),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3591,Z6925,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4901 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1839 u52 52),(R Z5438 u91 91),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2803 126),Z6060,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3830,Z7222,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4516,Z7799,(R u65 Z27 65)⟩,⟨Z1079,(R Z5065 u109 109),Z1079,Z1079⟩,⟨(R Z2160 u58 58),Z5608,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6680,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z295,(R (R Z4786 u12 12) u76 76),Z295,Z295⟩,⟨(R u121 Z1270 121),Z5206,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2370 46),Z5737,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3388,Z6825,Z3388,Z3388⟩⟩,⟨⟨Z485,(R (R Z4850 u12 12) u76 76),Z485,Z485⟩,⟨(R u65 Z1701 65),(R Z5356 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2638 u52 52),(R Z5835 u109 109),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3649,Z6987,Z3649,Z3649⟩⟩,⟨⟨Z811,Z4942,Z811,Z811⟩,⟨Z1924,(R Z5464 u91 91),Z1924,Z1924⟩,⟨Z2833,Z6216,Z2833,Z2833⟩,⟨Z3882,(R Z7317 u82 82),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4736 u12 12) u76 76) u91 91),Z7845,(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R Z5092 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2216,(R Z5630 u109 109),Z2216,Z2216⟩,⟨(R u121 Z3056 121),Z6732,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1349 28),Z5264,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),(R Z5767 u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,⟨Z3495,Z6866,Z3495,Z3495⟩⟩,⟨⟨Z599,(R (R (R Z4868 u12 12) u76 76) u109 109),Z599,Z599⟩,⟨Z1746,Z5381,Z1746,Z1746⟩,⟨(R u116 Z2694 116),Z5863,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3719,Z7063,Z3719,Z3719⟩⟩,⟨⟨Z887,Z4976,Z887,Z887⟩,⟨(R Z1974 u110 110),(R (R Z5481 u91 91) u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2872 u103 103),Z6308,(R Z2872 u103 103),(R Z2872 u103 103)⟩,⟨(R (R (R Z4001 u12 12) u76 76) u100 100),(R Z7493 u82 82),(R (R (R Z4001 u12 12) u76 76) u100 100),(R (R (R Z4001 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4752 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1195,(R Z5128 u100 100),Z1195,Z1195⟩,⟨Z2245,(R Z5666 u100 100),Z2245,Z2245⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6760,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1464,(R Z5289 u109 109),Z1464,Z1464⟩,⟨(R (R Z2506 u110 110) u128 128),Z5788,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3545,Z6894,Z3545,Z3545⟩⟩,⟨⟨Z663,(R (R Z4884 u12 12) u76 76),Z663,Z663⟩,⟨Z1791,Z5399,Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z5984,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3786,Z7154,Z3786,Z3786⟩⟩,⟨⟨(R Z969 u91 91),Z5005,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2041,(R Z5503 u91 91),Z2041,Z2041⟩,⟨(R u116 Z2911 116),Z6424,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R (R Z4042 u12 12) u76 76),Z7567,(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4330 u91 91),Z7669,(R u1 Z14 1)⟩,⟨Z1044,Z5048,Z1044,Z1044⟩,⟨(R u57 Z2095 57),Z5577,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z6532,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,(R (R Z4774 u12 12) u76 76),Z247,Z247⟩,⟨Z1228,(R Z5171 u109 109),Z1228,Z1228⟩,⟨(R u46 Z2304 46),Z5710,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3353,Z6806,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1640 95),(R Z5325 u91 91),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5823 u109 109),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3613,Z6938,Z3613,Z3613⟩⟩,⟨⟨(R Z779 u12 12),Z4905,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1871,(R (R Z5445 u91 91) u100 100),Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z6092,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3841,Z7267,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4582,Z7809,(R u65 Z31 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5070,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2177,Z5612,Z2177,Z2177⟩,⟨(R u57 Z3021 57),Z6713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4790 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1282 u91 91),(R Z5216 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2407,Z5754,Z2407,Z2407⟩,⟨Z3425,Z6833,Z3425,Z3425⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4855 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1712,Z5363,Z1712,Z1712⟩,⟨(R u116 Z2646 116),Z5841,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3661,Z7015,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R Z4956 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R Z5468 u91 91),Z1937,Z1937⟩,⟨Z2848,(R Z6240 u82 82),Z2848,Z2848⟩,⟨Z3886,(R Z7398 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4740 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R Z5097 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2226,Z5635,Z2226,Z2226⟩,⟨(R u116 Z3105 116),Z6741,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1398 28),Z5270,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u46 Z2456 46),Z5771,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3501,Z6874,Z3501,Z3501⟩⟩,⟨⟨Z615,(R (R Z4872 u12 12) u76 76),Z615,Z615⟩,⟨(R Z1759 u100 100),Z5387,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2701 116),Z5867,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3754,Z7076,Z3754,Z3754⟩⟩,⟨⟨Z935,(R Z4983 u109 109),Z935,Z935⟩,⟨(R u7 Z1984 7),(R (R Z5485 u91 91) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2876 u103 103),Z6340,(R Z2876 u103 103),(R Z2876 u103 103)⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z7500 u82 82),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4756 u12 12) u76 76) u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1204,(R Z5134 u100 100),Z1204,Z1204⟩,⟨Z2253,(R (R Z5672 u100 100) u109 109),Z2253,Z2253⟩,⟨(R u95 Z3257 95),Z6767,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4822 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u95 Z1484 95),Z5295,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u57 Z2518 57),(R Z5792 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z6898,Z3550,Z3550⟩⟩,⟨⟨Z683,(R (R Z4888 u12 12) u76 76),Z683,Z683⟩,⟨(R (R Z1816 u100 100) u103 103),Z5413,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2746,Z6012,Z2746,Z2746⟩,⟨Z3803,Z7167,Z3803,Z3803⟩⟩,⟨⟨Z973,(R Z5013 u109 109),Z973,Z973⟩,⟨Z2050,Z5511,Z2050,Z2050⟩,⟨Z2920,Z6440,Z2920,Z2920⟩,⟨Z4116,Z7583,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4430,Z7705,(R u1 Z18 1)⟩,⟨Z1064,Z5053,Z1064,Z1064⟩,⟨(R u121 Z2119 121),Z5583,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),Z6636,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,(R (R Z4778 u12 12) u76 76),Z270,Z270⟩,⟨Z1232,Z5189,Z1232,Z1232⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5725 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3372,Z6812,Z3372,Z3372⟩⟩,⟨⟨Z459,(R (R (R Z4842 u12 12) u76 76) u100 100),Z459,Z459⟩,⟨(R u1 Z1666 1),Z5342,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z5827 u109 109),Z2613,Z2613⟩,⟨Z3632,(R Z6947 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z798,Z4914,Z798,Z798⟩,⟨Z1895,(R (R Z5450 u91 91) u100 100),Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6172,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,Z7278,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,(R Z4645 u109 109),Z7824,Z35⟩,⟨(R (R Z1123 u82 82) u94 94),Z5075,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z2187 u110 110),Z5616,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3031 57),(R Z6717 u82 82),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4794 u12 12) u76 76),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u28 Z1302 28),Z5230,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2418,Z5758,Z2418,Z2418⟩,⟨Z3446,Z6856,Z3446,Z3446⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4860 u12 12) u76 76) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1726,Z5373,Z1726,Z1726⟩,⟨Z2652,Z5846,Z2652,Z2652⟩,⟨Z3689,Z7028,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z856 65),(R Z4961 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1956,(R Z5472 u91 91),Z1956,Z1956⟩,⟨Z2853,Z6264,Z2853,Z2853⟩,⟨(R (R Z3978 u12 12) u76 76),Z7416,(R (R Z3978 u12 12) u76 76),(R (R Z3978 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4744 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5107 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2235,Z5643,Z2235,Z2235⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6748,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1405 28),Z5276,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2479 u64 64),Z5779,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3515,Z6884,Z3515,Z3515⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R (R Z4876 u12 12) u76 76) u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R Z1764 u100 100),(R Z5391 u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2710 116),Z5872,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3763,(R Z7091 u82 82),Z3763,Z3763⟩⟩,⟨⟨Z942,Z4990,Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z5489 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6360 u82 82),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4016 u12 12) u76 76),(R Z7539 u82 82),(R (R Z4016 u12 12) u76 76),(R (R Z4016 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4760 u12 12) u76 76) u109 109),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1210,Z5142,Z1210,Z1210⟩,⟨Z2269,(R (R Z5681 u100 100) u109 109),Z2269,Z2269⟩,⟨Z3319,Z6786,Z3319,Z3319⟩⟩,⟨⟨Z386,(R (R (R Z4826 u12 12) u76 76) u100 100),Z386,Z386⟩,⟨(R u95 Z1581 95),Z5306,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u121 Z2542 121),Z5799,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R Z6903 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4892 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1822,(R (R Z5419 u91 91) u100 100),Z1822,Z1822⟩,⟨Z2761,Z6030,Z2761,Z2761⟩,⟨Z3821,Z7176,Z3821,Z3821⟩⟩,⟨⟨(R u28 Z981 28),Z5018,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2055,(R (R Z5524 u100 100) u109 109),Z2055,Z2055⟩,⟨(R u57 Z2941 57),Z6468,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4172,Z7607,Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4484 u100 100) u109 109),Z7714,(R u65 Z22 65)⟩,⟨Z1074,(R Z5061 u100 100),Z1074,Z1074⟩,⟨Z2136,Z5598,Z2136,Z2136⟩,⟨(R u121 Z2964 121),Z6656,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z291,(R (R Z4782 u12 12) u76 76),Z291,Z291⟩,⟨(R u57 Z1239 57),(R Z5196 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5733,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3382,Z6817,Z3382,Z3382⟩⟩,⟨⟨Z473,(R (R (R Z4846 u12 12) u76 76) u100 100),Z473,Z473⟩,⟨(R u65 Z1694 65),(R Z5352 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z5831 u109 109),Z2632,Z2632⟩,⟨Z3642,Z6966,Z3642,Z3642⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4934,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5457 u91 91),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2827,Z6192,Z2827,Z2827⟩,⟨Z3868,Z7299,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4716,Z7834,(R u1 Z39 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5086,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2198,(R Z5626 u109 109),Z2198,Z2198⟩,⟨(R u121 Z3045 121),Z6723,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4798 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5247 u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2427,(R Z5763 u109 109),Z2427,Z2427⟩,⟨Z3471,Z6860,Z3471,Z3471⟩⟩,⟨⟨Z519,(R (R Z4864 u12 12) u76 76),Z519,Z519⟩,⟨Z1735,Z5377,Z1735,Z1735⟩,⟨Z2658,Z5850,Z2658,Z2658⟩,⟨Z3708,(R Z7054 u82 82),Z3708,Z3708⟩⟩,⟨⟨Z877,Z4966,Z877,Z877⟩,⟨Z1966,(R Z5476 u91 91),Z1966,Z1966⟩,⟨Z2862,Z6284,Z2862,Z2862⟩,⟨(R (R Z3988 u12 12) u76 76),Z7464,(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4748 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5115 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2241,(R Z5656 u100 100),Z2241,Z2241⟩,⟨Z3211,Z6752,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5285 u109 109),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2498,Z5784,Z2498,Z2498⟩,⟨Z3524,Z6888,Z3524,Z3524⟩⟩,⟨⟨Z652,(R (R (R Z4880 u12 12) u76 76) u109 109),Z652,Z652⟩,⟨Z1787,(R Z5395 u109 109),Z1787,Z1787⟩,⟨(R u116 (R Z2717 u100 100) 116),Z5968,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,⟨Z3780,Z7147,Z3780,Z3780⟩⟩,⟨⟨(R Z964 u91 91),(R Z4995 u100 100),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u7 Z1997 7),(R Z5493 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2905 116),(R Z6400 u82 82),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R (R Z4024 u12 12) u76 76),(R Z7548 u82 82),(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4764 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1219,(R Z5149 u109 109),Z1219,Z1219⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5685 u100 100) u109 109),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3326,(R Z6795 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u95 (R (R Z1600 u79 79) u91 91) 95),Z5311,(R u95 (R (R Z1600 u79 79) u91 91) 95),(R u95 (R (R Z1600 u79 79) u91 91) 95)⟩,⟨(R u121 Z2550 121),Z5808,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3581,(R Z6918 u82 82),Z3581,Z3581⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4897 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1829,(R Z5433 u91 91),Z1829,Z1829⟩,⟨Z2769,Z6044,Z2769,Z2769⟩,⟨Z3826,Z7195,Z3826,Z3826⟩⟩,⟨⟨(R Z993 u52 52),(R Z5032 u109 109),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2076,Z5548,Z2076,Z2076⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6484,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4222 u109 109),Z7614,(R Z4222 u109 109),(R Z4222 u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30056 ok30056)
