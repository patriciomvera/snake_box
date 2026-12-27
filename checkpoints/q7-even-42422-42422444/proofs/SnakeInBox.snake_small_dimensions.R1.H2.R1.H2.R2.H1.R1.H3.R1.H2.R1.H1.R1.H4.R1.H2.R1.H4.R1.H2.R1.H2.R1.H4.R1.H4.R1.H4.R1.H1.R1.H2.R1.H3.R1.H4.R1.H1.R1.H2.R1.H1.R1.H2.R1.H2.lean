import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s19420 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080987063388209192) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 7010483405318030360596) (lf 100617059360931) (lf 100617059360931)) (lf 103367511432038939215151126) (lf 3162439)) (node (node (lf 7527046280383705464964) (lf 9150404814656219037748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1532085) (lf 7674638256163890004000) (lf 1532085) (lf 1532085)) (lf 53332689952801) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 9150548930943806783542) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228358193) (lf 8781587032269226901566) (lf 4228358193) (lf 4228358193)) (lf 15906676909) (lf 1117021358502264839)) (node (node (lf 990879889489084564) (lf 9150639026026098540640) (lf 990879889489084564) (lf 990879889489084564)) (lf 44535388872717) (lf 210014640652382) (lf 6863008536317934354460))) (node (node (node (lf 1597587) (lf 7896017206044386557996) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 7010510428015306260502) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 123709622509781) (lf 3359063)) (node (node (lf 1433759) (lf 8634031088580233429044) (lf 1433759) (lf 1433759)) (node (lf 4228309031) (lf 909817289648717860) (lf 4228309031) (lf 4228309031)) (lf 9445746396616225063072) (lf 83572212170776)) (node (node (lf 7895918115861830975622) (lf 9150539925943575281722) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 55531042086981) (lf 1974385) (lf 1116976278524985368)) (node (node (lf 14966579355) (lf 5460866824533992112136) (lf 14966579355) (lf 14966579355)) (lf 6376005711) (lf 3260681) (lf 1080958476085461032))) (node (node (node (lf 13221666949) (lf 8486421102795223040044) (lf 13221666949) (lf 13221666949)) (node (lf 129754184655012) (lf 8191210135125922136086) (lf 129754184655012) (lf 129754184655012)) (lf 15101272217) (lf 3514795)) (node (node (lf 14026940557) (lf 8855464075059188760628) (lf 14026940557) (lf 14026940557)) (node (lf 8120606761) (lf 8191246172719034187814) (lf 8120606761) (lf 8120606761)) (lf 13208400242012121219142) (lf 123154362794024)) (node (node (lf 88520954929301) (lf 8855401042256591503444) (lf 88520954929301) (lf 88520954929301)) (lf 117111747289221) (lf 974965) (lf 8855256894083166552088)) (node (node (lf 1008894837821472912) (lf 6125057697579801018376) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 62127843418129) (lf 3391773) (lf 963870381587218472))) (node (node (node (lf 221195) (lf 8855446056262632734764) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 7969741122048971030554) (lf 16040452263) (lf 16040452263)) (lf 1826911) (lf 3375473)) (node (node (lf 46731190542357) (lf 8412634131997808754742) (lf 46731190542357) (lf 46731190542357)) (node (lf 499741) (lf 8191210149419573297200) (lf 499741) (lf 499741)) (lf 1630363545429098570) (lf 963870384875814966)) (node (node (lf 6862900449933387776138) (lf 9150593984532266614870) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1613961) (lf 974935) (lf 1026906483658653724)) (node (node (lf 125905692565667) (lf 8781623031379431981064) (lf 125905692565667) (lf 125905692565667)) (lf 12544308436063486623812) (lf 3522869) (lf 1117004865827602472)))) (node (node (node (node (lf 286739) (lf 1080989262411497512) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 8781505944386189901844) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 999917878962077846) (lf 3342663)) (node (node (lf 81605370723245044590002182) (lf 9150422829054728552500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499299) (lf 7674701306558673305632) (lf 1499299) (lf 1499299)) (lf 1585320401457250336) (lf 3416479)) (node (node (lf 47832447000599) (lf 8855446061760190873654) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259873) (lf 8781541999571487998020) (lf 4228259873) (lf 4228259873)) (lf 7584211051) (lf 774702701744554008)) (node (node (lf 2214846487) (lf 9150666050922397696102) (lf 2214846487) (lf 2214846487)) (lf 121510062301387) (lf 17249018097) (lf 8855256896282189807644))) (node (node (node (lf 2483101701) (lf 8633886968994110799916) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 792716001010860054) (lf 26941055131661) (lf 26941055131661)) (lf 15101272279) (lf 3359067)) (node (node (lf 1140957193) (lf 8412679166894570913844) (lf 1140957193) (lf 1140957193)) (node (lf 12819292327) (lf 7969786163542802956324) (lf 12819292327) (lf 12819292327)) (lf 1876069) (lf 837755301926486044)) (node (node (lf 1253401) (lf 8265105227498765598796) (lf 1253401) (lf 1253401)) (lf 13758931139) (lf 1657386792661942320) (lf 7896017195049270280216)) (node (node (lf 1318945) (lf 5534689829625983565832) (lf 1318945) (lf 1318945)) (lf 7449862223) (lf 3162383) (lf 918833285130780712))) (node (node (node (lf 319495) (lf 8265096202707324796972) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 7969930271034297679894) (lf 1433647) (lf 1433647)) (lf 5570650139) (lf 3457381)) (node (node (lf 14027071633) (lf 9150620987438333214772) (lf 14027071633) (lf 14027071633)) (node (lf 11511308763640348606488) (lf 972874282441244714) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 16175128805) (lf 131950455947304)) (node (node (lf 88520954912905) (lf 8855446078252865290324) (lf 88520954912905) (lf 88520954912905)) (lf 12027736546106338197510) (lf 974931) (lf 8855392002071987912728)) (node (node (lf 2886000675) (lf 7969741112153366380552) (lf 2886000675) (lf 2886000675)) (lf 15101206733) (lf 3195173) (lf 1053942375476805672))) (node (node (node (lf 1663115) (lf 9150611975841031946284) (lf 1663115) (lf 1663115)) (node (lf 62125695672361) (lf 7969786158045244817434) (lf 62125695672361) (lf 62125695672361)) (lf 778327) (lf 3482023)) (node (node (lf 99516071190675) (lf 9150503894947532996662) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 8781541988576371720240) (lf 1564735) (lf 1564735)) (lf 15973843179) (lf 1080963975187660854)) (node (node (lf 1286173) (lf 9150611998930776129622) (lf 1286173) (lf 1286173)) (lf 972891882010476680) (lf 7986667575) (lf 6715389547731715719196)) (node (node (lf 125905692565637) (lf 6493974566855176880140) (lf 125905692565637) (lf 125905692565637)) (lf 120960776315076) (lf 3391803) (lf 1035944469373550632)))) (node (node (node (node (lf 1204357) (lf 1117019159478976552) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 8781623037976501747732) (lf 3288670247) (lf 3288670247)) (lf 66526426882133) (lf 3244369)) (node (node (lf 1433745) (lf 8486421107193269551156) (lf 1433745) (lf 1433745)) (node (lf 837769598329962642) (lf 7674728328156437577760) (lf 837769598329962642) (lf 837769598329962642)) (lf 123709890896033) (lf 3539325)) (node (node (lf 84023517546408279848181766) (lf 8855464076158700388406) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1441185969645944864) (lf 8781587036667273412678) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 7449960495) (lf 918817891967893528)) (node (node (lf 4228112407) (lf 855760902866583564) (lf 4228112407) (lf 4228112407)) (lf 8707854109071898132676) (lf 3318163) (lf 8634040082585348653084))) (node (node (node (lf 4630814725) (lf 7527091331768779194412) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 7674638250666331865110) (lf 26941055082509) (lf 26941055082509)) (lf 14564384921) (lf 3490139)) (node (node (lf 3288473609) (lf 9150548929844295155764) (lf 3288473609) (lf 3288473609)) (node (lf 8120623157) (lf 7010555472807673069606) (lf 8120623157) (lf 8120623157)) (lf 1603345245796859940) (lf 1116978478823964700)) (node (node (lf 48930482233367) (lf 9150593979034708475980) (lf 48930482233367) (lf 48930482233367)) (lf 125908377182403) (lf 16175177937) (lf 8633886957998994522136)) (node (node (lf 6509830169) (lf 5903633718300100444168) (lf 6509830169) (lf 6509830169)) (lf 13893198023) (lf 3326223) (lf 1026919677798285352))) (node (node (node (lf 1368199) (lf 9150539918246993887276) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 8781623039076013375510) (lf 4228243499) (lf 4228243499)) (lf 190221015138330) (lf 3408231)) (node (node (lf 10134659219) (lf 7822257256844736544822) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371881811994) (lf 1071965570347876394) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1974503) (lf 837768496066019380)) (node (node (lf 972865490711134356) (lf 9150611997831264501844) (lf 972865490711134356) (lf 972865490711134356)) (lf 15503909063) (lf 958565) (lf 9150638986443679940632)) (node (node (lf 1351717) (lf 8191147077034557440008) (lf 1351717) (lf 1351717)) (lf 8855446076609906966672) (lf 3309863) (lf 1008908577555300392))) (node (node (node (lf 80999653353768227677749252) (lf 9150666019036560490540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 8781505947684724785178) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1008928926440472734) (lf 3424627)) (node (node (lf 99516339658901) (lf 8486457137089800208438) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228341815) (lf 8781532989073698357310) (lf 4228341815) (lf 4228341815)) (lf 16175177963) (lf 1008908580441292858)) (node (node (lf 18143888187405) (lf 8855491115348650704982) (lf 18143888187405) (lf 18143888187405)) (lf 129206375243971) (lf 17181909208) (lf 6862999529118679597084)) (node (node (lf 1026915284114751620) (lf 972854491231895564) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 990910679573102740) (lf 3408193) (lf 1008923970718318632)))) (node (node (node (node (lf 1597575) (lf 6715425585324827770924) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 7010483406417541988374) (lf 2751766537) (lf 2751766537)) (lf 66526963769429) (lf 3391829)) (node (node (lf 1695883) (lf 7896161325630509187124) (lf 1695883) (lf 1695883)) (node (lf 11363716799950764670996) (lf 8781587015776552484896) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 8302034753247350751392) (lf 3441023)) (node (node (lf 118209782161559) (lf 8855491097756464660534) (lf 118209782161559) (lf 118209782161559)) (node (lf 13624713411) (lf 8781623070961850581072) (lf 13624713411) (lf 13624713411)) (lf 1080995317913796814) (lf 1026904284635398168)) (node (node (lf 12819112095) (lf 999883787524096026) (lf 12819112095) (lf 12819112095)) (lf 8707854109071898083468) (lf 3383707) (lf 819749693805658152))) (node (node (node (lf 10000375941) (lf 8855256905078282829868) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 7231979443291280621590) (lf 97318390243469) (lf 97318390243469)) (lf 16711885013) (lf 3408225)) (node (node (lf 5436219409) (lf 8855446060660679245876) (lf 5436219409) (lf 5436219409)) (node (lf 8120623145) (lf 7231979452087373643814) (lf 8120623145) (lf 8120623145)) (lf 1892455) (lf 100064886702120)) (node (node (lf 1677893641) (lf 9150639015030982262860) (lf 1677893641) (lf 1677893641)) (lf 15369674949) (lf 17248952497) (lf 7527091320773662916632)) (node (node (lf 123705863938201) (lf 5903651732698609958920) (lf 123705863938201) (lf 123705863938201)) (lf 16040845519) (lf 3277079) (lf 1116991671687872552))) (node (node (node (lf 9739988966106397196292) (lf 9150548925446248644652) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702695) (lf 7010483408616565243930) (lf 11879702695) (lf 11879702695)) (lf 15101304989) (lf 3391851)) (node (node (lf 1237139) (lf 8855274924974350483510) (lf 1237139) (lf 1237139)) (node (lf 4094124077) (lf 1071975465952673834) (lf 4094124077) (lf 4094124077)) (lf 2040049) (lf 1116991672963498036)) (node (node (lf 1269787) (lf 9150639019429028773972) (lf 1269787) (lf 1269787)) (lf 1777863) (lf 8121147495) (lf 837755296490520604)) (node (node (lf 55528894341157) (lf 8191246156226359771144) (lf 55528894341157) (lf 55528894341157)) (lf 679955) (lf 3522861) (lf 1116994970222805032))) (node (node (node (lf 112711552835717) (lf 8412535051706494795828) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080961229026328720) (lf 7969741125347505913888) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 122609909481630) (lf 3424633)) (node (node (lf 117110136316053) (lf 8265105215404137693238) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015844192414) (lf 8781541996272953114686) (lf 105015844192414) (lf 105015844192414)) (lf 16175177957) (lf 1035945571099918422)) (node (node (lf 88521223348365) (lf 9150612004428334268512) (lf 88521223348365) (lf 88521223348365)) (lf 1053954476615417994) (lf 1941725) (lf 8486313007608072929308)) (node (node (lf 1368103) (lf 6493929535256949604372) (lf 1368103) (lf 1368103)) (lf 48934106488855) (lf 3178821) (lf 1117010363385823272))))) (node (node (node (node (node (lf 286725) (lf 1117015860944044072) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 7010555462912068419604) (lf 819750800901554310) (lf 819750800901554310)) (lf 122060287959238) (lf 3211591)) (node (node (lf 7527046286980976582794) (lf 8412553066105004310580) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482915) (lf 7969786161343779700768) (lf 1482915) (lf 1482915)) (lf 53332287299617) (lf 3219847)) (node (node (lf 7822230218758660702340) (lf 8412724203990356328502) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228358177) (lf 8191327250706466537534) (lf 4228358177) (lf 4228358177)) (lf 15906480301) (lf 1117024658312331376)) (node (node (lf 990879889489084556) (lf 9150666047623862812768) (lf 990879889489084556) (lf 990879889489084556)) (lf 1495239061920104516) (lf 210014640652350) (lf 7822239228152575868956))) (node (node (node (lf 1597603) (lf 8264952087519248678956) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 7969741119849947774998) (lf 1417261) (lf 1417261)) (lf 14564384981) (lf 3424599)) (node (node (lf 1695903) (lf 8855392017465150701620) (lf 1695903) (lf 1695903)) (node (lf 4228309015) (lf 972867685371428900) (lf 4228309015) (lf 4228309015)) (lf 6913040483) (lf 810731504870522904)) (node (node (lf 7896026202252887867526) (lf 8855473085556978401338) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11953940561512599404548) (lf 62129856716849) (lf 6641602569237720039448)) (node (node (lf 12819095703) (lf 5682227753418909384712) (lf 12819095703) (lf 12819095703)) (lf 7449747535) (lf 3293449) (lf 1116987273641295912))) (node (node (node (lf 13221798021) (lf 8633995055385167888428) (lf 13221798021) (lf 13221798021)) (node (lf 129754184654988) (lf 8781505945485701529622) (lf 129754184654988) (lf 129754184654988)) (lf 136904298930329) (lf 3375461)) (node (node (lf 10805715081) (lf 9150611980239078457396) (lf 10805715081) (lf 10805715081)) (node (lf 335897) (lf 7969930279830390702118) (lf 335897) (lf 335897)) (lf 13208400242012121219110) (lf 125353386082344)) (node (node (lf 84122774184073) (lf 9150548947436481200212) (lf 84122774184073) (lf 84122774184073)) (lf 125907840311429) (lf 958563) (lf 9150404799263056248856)) (node (node (lf 1008894837687255184) (lf 6493992579054663139336) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 12396716465226540220432) (lf 3440925) (lf 1008906378532012072))) (node (node (node (lf 352267) (lf 9150593961442522431532) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 855768595756826650) (lf 16040583343) (lf 16040583343)) (lf 6510338135) (lf 3408241)) (node (node (lf 46732801155093) (lf 8486421108292781178934) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074925) (lf 7969876242132420296752) (lf 4094074925) (lf 4094074925)) (lf 1630363545429098538) (lf 1008906381418037302)) (node (node (lf 711654513434574986) (lf 8486529212276024311894) (lf 711654513434574986) (lf 711654513434574986)) (lf 1777873) (lf 974903) (lf 1080949679992406044)) (node (node (lf 125906229436579) (lf 6051198665889813790732) (lf 125906229436579) (lf 125906229436579)) (lf 12544308436063486623764) (lf 3178809) (lf 963886874261880872)))) (node (node (node (node (lf 548883) (lf 1117018059967332392) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 8781541973183208931348) (lf 26940786663461) (lf 26940786663461)) (lf 122060220711062) (lf 3457357)) (node (node (lf 1187979) (lf 7896125296833490157620) (lf 1187979) (lf 1187979)) (node (lf 1499283) (lf 7969849211738563002400) (lf 1499283) (lf 1499283)) (lf 1585320401054597152) (lf 3441021)) (node (node (lf 84022336846697872777953286) (lf 9150593966940080570422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499761) (lf 8781587035567761784900) (lf 499761) (lf 499761)) (lf 7584211047) (lf 810731499300388888)) (node (node (lf 2080595991) (lf 9150666053121420951658) (lf 2080595991) (lf 2080595991)) (lf 114912724082829) (lf 17249018081) (lf 9150404801462079504412))) (node (node (node (lf 4630585349) (lf 8855247897879028072492) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898341) (lf 7010555464011580047382) (lf 33538124898341) (lf 33538124898341)) (lf 136904298930391) (lf 3391835)) (node (node (lf 2214731789) (lf 8486466143189543338036) (lf 2214731789) (lf 2214731789)) (node (lf 12282290327) (lf 8191147092427720228900) (lf 12282290327) (lf 12282290327)) (lf 1603345245797105732) (lf 1008892087766876188)) (node (node (lf 18143619768341) (lf 8634040108973627719756) (lf 18143619768341) (lf 18143619768341)) (lf 14295802051) (lf 202317723467824) (lf 8264952076524132401176)) (node (node (lf 2214830105) (lf 5682263782215928414216) (lf 2214830105) (lf 2214830105)) (lf 14027448523) (lf 3211535) (lf 954862082686615592))) (node (node (node (lf 581639) (lf 8412670155297269645356) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 8191291199919214952470) (lf 3288719399) (lf 3288719399)) (lf 190221820510282) (lf 3506533)) (node (node (lf 14027202705) (lf 8855491096656953032756) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 972881979022753834) (lf 1531963) (lf 1531963)) (lf 16711999717) (lf 136348502523944)) (node (node (lf 119307817394325) (lf 9150593983432754987092) (lf 119307817394325) (lf 119307817394325)) (lf 14430036163) (lf 811091) (lf 8634085116382599184408)) (node (node (lf 11208532131) (lf 8191102041038283653128) (lf 11208532131) (lf 11208532131)) (lf 16174948557) (lf 3309861) (lf 1080963973643681832))) (node (node (node (lf 1155085) (lf 9150620983040286703660) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 7453340374375221149722) (lf 7583703085) (lf 7583703085)) (lf 123710025162959) (lf 3506545)) (node (node (lf 117108257235091) (lf 7896161326730020814902) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341815) (lf 7969930285327948841008) (lf 4228341815) (lf 4228341815)) (lf 130857723322570) (lf 1080963975456096310)) (node (node (lf 18143888236565) (lf 8634112172065223917654) (lf 18143888236565) (lf 18143888236565)) (lf 1663051) (lf 2039929) (lf 6862963500321660567580)) (node (node (lf 125906229436549) (lf 7453223273088327909388) (lf 125906229436549) (lf 125906229436549)) (lf 120960776315028) (lf 3506491) (lf 1053958868151468072)))) (node (node (node (node (lf 1335429) (lf 1080992560946429992) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 6493947550754970746902) (lf 2751782921) (lf 2751782921)) (lf 66526963769431) (lf 3293521)) (node (node (lf 1695889) (lf 8633995059783214399540) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 7674737335355692335136) (lf 1482805) (lf 1482805)) (lf 123709622460577) (lf 3359103)) (node (node (lf 100615582834835) (lf 9150611981338590085174) (lf 100615582834835) (lf 100615582834835)) (node (lf 1597507) (lf 8191327255104513048646) (lf 1597507) (lf 1597507)) (lf 132507192090855) (lf 954846689523728408)) (node (node (lf 6375596055) (lf 855765300913094676) (lf 6375596055) (lf 6375596055)) (lf 8117504253868195217548) (lf 3350935) (lf 9150611967044938924060))) (node (node (node (lf 9463472261) (lf 7896026213243641315372) (lf 9463472261) (lf 9463472261)) (node (lf 11068316686594672508964) (lf 7969786155846221561878) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 136903762043033) (lf 3539291)) (node (node (lf 5435957257) (lf 8412724202890844700724) (lf 5435957257) (lf 5435957257)) (node (lf 450601) (lf 7969786164642314584102) (lf 450601) (lf 450601)) (lf 15906676901) (lf 98965106622504)) (node (node (lf 1677910025) (lf 8634112166567665778764) (lf 1677910025) (lf 1677910025)) (lf 14295867589) (lf 16175177905) (lf 8855247886883911794712)) (node (node (lf 88521357631641) (lf 7010438362724686807048) (lf 88521357631641) (lf 88521357631641)) (lf 14966972619) (lf 3162391) (lf 1035926877187244072))) (node (node (node (lf 1630343) (lf 8265105209906579554348) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 8781650060673777647638) (lf 4228243495) (lf 4228243495)) (lf 1558297153620230170) (lf 3424615)) (node (node (lf 10403094675) (lf 8264979114614571089974) (lf 10403094675) (lf 10403094675)) (node (lf 12752216218) (lf 972888576092618794) (lf 12752216218) (lf 12752216218)) (lf 2040039) (lf 1026919680415924276)) (node (node (lf 972861642219094152) (lf 8634112170965712289876) (lf 972861642219094152) (lf 972861642219094152)) (lf 8486466157489704943750) (lf 958549) (lf 774704900767809564)) (node (node (lf 29140078370853) (lf 8781442887394336833544) (lf 29140078370853) (lf 29140078370853)) (lf 5839167571) (lf 3408169) (lf 1026922976333217832))) (node (node (node (lf 81000833945388945089052676) (lf 7822239241346715402292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030849709) (lf 8781541976481743814682) (lf 132503030849709) (lf 132503030849709)) (lf 123160269340830) (lf 3252619)) (node (node (lf 117108525703317) (lf 8634031089679745056822) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911309471) (lf 7674737351848366751806) (lf 105015911309471) (lf 105015911309471)) (lf 15906726117) (lf 1116994971498381370)) (node (node (lf 10478020867438799912972) (lf 9150639020528540401750) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 927853687049044106) (lf 25502318652) (lf 7822230220953321111580)) (node (node (lf 1026919682161262724) (lf 7969786150348663422988) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1761367) (lf 3440961) (lf 1026938369496236072)))) (node (node (node (node (lf 1204363) (lf 6862999537914772619308) (lf 1204363) (lf 1204363)) (node (lf 3288670217) (lf 7674566193072293806102) (lf 3288670217) (lf 3288670217)) (lf 53332287332377) (lf 3424597)) (node (node (lf 1302663) (lf 8265096207105371308084) (lf 1302663) (lf 1302663)) (node (lf 12148056213) (lf 8781623044573571514400) (lf 12148056213) (lf 12148056213)) (lf 9445746397716005191840) (lf 3473791)) (node (node (lf 118209782145171) (lf 9150639002936354357302) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624729795) (lf 8781650096957661364312) (lf 13624729795) (lf 13624729795)) (lf 1080995317913796782) (lf 1035911484024356888)) (node (node (lf 14966595743) (lf 855780694075883568) (lf 14966595743) (lf 14966595743)) (lf 1695823) (lf 3178761) (lf 1008900880973791272))) (node (node (node (lf 11074117765) (lf 9150404810258172526636) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 7305766419586253045782) (lf 130304007577765) (lf 130304007577765)) (lf 14564368537) (lf 3440993)) (node (node (lf 9731940489) (lf 9150593965840568942644) (lf 9731940489) (lf 9731940489)) (node (lf 434217) (lf 7969849215037097885734) (lf 434217) (lf 434217)) (lf 61029808365639) (lf 112159246352424)) (node (node (lf 2214797321) (lf 9150666036628746534988) (lf 2214797321) (lf 2214797321)) (lf 14295801989) (lf 16174948529) (lf 8412535036313332006936)) (node (node (lf 123705863905425) (lf 7969687068957837836296) (lf 123705863905425) (lf 123705863905425)) (lf 1712209) (lf 3293463) (lf 837769590141796392))) (node (node (node (lf 10268844169) (lf 8412724198492798189612) (lf 10268844169) (lf 10268844169)) (node (lf 12819243183) (lf 7305631313796454940698) (lf 12819243183) (lf 12819243183)) (lf 14832804045) (lf 3441003)) (node (node (lf 1269907) (lf 9150422830154240180278) (lf 1269907) (lf 1269907)) (node (lf 4094124061) (lf 7231979457584931782704) (lf 4094124061) (lf 4094124061)) (lf 136355549855972) (lf 837769595577647158)) (node (node (lf 3959660571) (lf 9150666041026793046100) (lf 3959660571) (lf 3959660571)) (lf 1630345) (lf 8121147479) (lf 954848888546983964)) (node (node (lf 55528894275589) (lf 7969930263337716285448) (lf 55528894275589) (lf 55528894275589)) (lf 1744981) (lf 3309873) (lf 1026932871938015272))) (node (node (node (lf 112711552966797) (lf 8486322028001467220020) (lf 112711552966797) (lf 112711552966797)) (node (lf 131953275027600) (lf 7010555469509138186272) (lf 131953275027600) (lf 131953275027600)) (lf 1843297) (lf 3449251)) (node (node (lf 99516339626117) (lf 8412679167994082541622) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015844126878) (lf 7969903271426765963326) (lf 105015844126878) (lf 105015844126878)) (lf 16175177933) (lf 1080981567373705302)) (node (node (lf 121506840682645) (lf 8634112177562782056544) (lf 121506840682645) (lf 121506840682645)) (lf 1053955576127045770) (lf 17181802716) (lf 8633886960198017777692)) (node (node (lf 56628540153895) (lf 7010438369321756573716) (lf 56628540153895) (lf 56628540153895)) (lf 47834326425623) (lf 3195205) (lf 1026943867054456872))))) (node (node (node (node (node (lf 155659) (lf 1035953265466703912) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 7969786154746709934100) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 122060287959190) (lf 3227975)) (node (node (lf 7527046286980775231620) (lf 8486340042399976734772) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482899) (lf 8191147090228696973344) (lf 1482899) (lf 1482899)) (lf 1585320401457315920) (lf 3375485)) (node (node (lf 7822230220957683957892) (lf 8486511180285328752694) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516145) (lf 8781623061066245931070) (lf 516145) (lf 516145)) (lf 1957999) (lf 6641530511643681980440)) (node (node (lf 990878240020267148) (lf 9150639028225121796196) (lf 990878240020267148) (lf 990878240020267148)) (lf 1495239061920104460) (lf 210014640521278) (lf 8264961085922410414108))) (node (node (node (lf 7158066364012550996100) (lf 8412526040109193527340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 8191102048734865047574) (lf 26941055131685) (lf 26941055131685)) (lf 136903762043093) (lf 3490135)) (node (node (lf 1695919) (lf 9150539922645040398388) (lf 1695919) (lf 1695919)) (node (lf 3691307031) (lf 999889283538305060) (lf 3691307031) (lf 3691307031)) (lf 7181475939) (lf 819738704125280280)) (node (node (lf 7896026205551489900678) (lf 8265096220299510841420) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11953940565910645915652) (lf 202317723713616) (lf 8855211858086892765208)) (node (node (lf 14966579351) (lf 5903588682303826657288) (lf 14966579351) (lf 14966579351)) (lf 6375989319) (lf 3244301) (lf 819754091852234792))) (node (node (node (lf 73735) (lf 8855355984270085161004) (lf 73735) (lf 73735)) (node (lf 129753983254668) (lf 8781532967083465801750) (lf 129753983254668) (lf 129753983254668)) (lf 16711884953) (lf 3391845)) (node (node (lf 11879456905) (lf 8634112153373526245428) (lf 11879456905) (lf 11879456905)) (node (lf 991273) (lf 8191327237512327004198) (lf 991273) (lf 991273)) (lf 16040911015) (lf 125353654517800)) (node (node (lf 119307280507029) (lf 8412724220483030745172) (lf 119307280507029) (lf 119307280507029)) (lf 125908377182341) (lf 958547) (lf 8412670144302153367576)) (node (node (lf 2617548835) (lf 7969732104954111623176) (lf 2617548835) (lf 2617548835)) (lf 12396716473473078771728) (lf 3490077) (lf 1026920777309929512))) (node (node (node (lf 1155211) (lf 8634103141776224976940) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 891797393312661530) (lf 1450033) (lf 1450033)) (lf 794719) (lf 3441009)) (node (node (lf 46732801187861) (lf 8633995060882726027318) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 8781532981377116962864) (lf 4094074909) (lf 4094074909)) (lf 1630361895557480490) (lf 1035927978913873974)) (node (node (lf 837755303000948874) (lf 8634103164865969160278) (lf 837755303000948874) (lf 837755303000948874)) (lf 1712265) (lf 7986798679) (lf 1116978477548240924)) (node (node (lf 99517413499013) (lf 6051225687487578062860) (lf 99517413499013) (lf 99517413499013)) (lf 12544308434414017740820) (lf 3277113) (lf 1008922871206674472)))) (node (node (node (node (lf 1106053) (lf 1053968763756265512) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 7969930269934786052116) (lf 2751782949) (lf 2751782949)) (lf 1777753) (lf 3490125)) (node (node (lf 1187975) (lf 8265060178308352278580) (lf 1187975) (lf 1187975)) (node (lf 1532067) (lf 8191210140623480274976) (lf 1532067) (lf 1532067)) (lf 123710025179297) (lf 3473789)) (node (node (lf 84023517438318590189256710) (lf 8486529194683838267446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499745) (lf 8781560015069509140550) (lf 499745) (lf 499745)) (lf 7449960551) (lf 819738698689347608)) (node (node (lf 4228112411) (lf 747674511809495052) (lf 4228112411) (lf 4228112411)) (lf 112713566560397) (lf 17248952545) (lf 9150422815860589019164))) (node (node (node (lf 4630618117) (lf 9150395803058917769260) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 7231916392896497319958) (lf 24741897609229) (lf 24741897609229)) (lf 123709622509721) (lf 3440987)) (node (node (lf 5435957261) (lf 8634040095779488186420) (lf 5435957261) (lf 5435957261)) (node (lf 104465886920854) (lf 7969849213937586257956) (lf 104465886920854) (lf 104465886920854)) (lf 1603345245797105700) (lf 1053928084040663068)) (node (node (lf 1677910037) (lf 8634085144969901506636) (lf 1677910037) (lf 1677910037)) (lf 15369543875) (lf 16175194289) (lf 8412526029114077249560)) (node (node (lf 53328528777241) (lf 5903624711100845686792) (lf 53328528777241) (lf 53328528777241)) (lf 14027448519) (lf 3244303) (lf 963869282075574312))) (node (node (node (lf 1122439) (lf 8634031084182186917932) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 8781587010278994346006) (lf 7449485359) (lf 7449485359)) (lf 190221820510234) (lf 3539301)) (node (node (lf 1543675923) (lf 9150639001836842729524) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1071961172301299754) (lf 34638576050203) (lf 34638576050203)) (lf 1892581) (lf 136348770959400)) (node (node (lf 720660063086346376) (lf 8634103163766457532500) (lf 720660063086346376) (lf 720660063086346376)) (lf 15503777987) (lf 1666396741098553426) (lf 8634112137980363456536)) (node (node (lf 1351843) (lf 7305703361494888349704) (lf 1351843) (lf 1351843)) (lf 132506252353741) (lf 3227943) (lf 1116992771199516712))) (node (node (node (lf 42334217707533) (lf 8855491092258906521644) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703081) (lf 7969849208440028119066) (lf 7583703081) (lf 7583703081)) (lf 123710025162911) (lf 3359091)) (node (node (lf 117108525670547) (lf 8265096208204882935862) (lf 117108525670547) (lf 117108525670547)) (node (lf 516155) (lf 8781623053369664536624) (lf 516155) (lf 516155)) (lf 15839617226) (lf 1116992772206690358)) (node (node (lf 18143888236557) (lf 8855473100950141190230) (lf 18143888236557) (lf 18143888236557)) (lf 7181279307) (lf 8121147481) (lf 9150359765465805717532)) (node (node (lf 810742502000967812) (lf 7969732107153134878732) (lf 810742502000967812) (lf 810742502000967812)) (lf 118761551593620) (lf 3522875) (lf 1080980466318344232)))) (node (node (node (node (lf 1597573) (lf 1117021358502264872) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 8781343815899115896854) (lf 3288670245) (lf 3288670245)) (lf 53332287348761) (lf 3342673)) (node (node (lf 1302667) (lf 8855355988668131672116) (lf 1302667) (lf 1302667)) (node (lf 4094074901) (lf 7969885240535582031904) (lf 4094074901) (lf 4094074901)) (lf 141302345375905) (lf 3383707)) (node (node (lf 118207768879251) (lf 8855473083357955145782) (lf 118207768879251) (lf 118207768879251)) (node (lf 4765294659) (lf 8781623065464292442182) (lf 4765294659) (lf 4765294659)) (lf 132507192090831) (lf 963853888912687128)) (node (node (lf 10805829787) (lf 855766400424722454) (lf 10805829787) (lf 10805829787)) (lf 8707854109071898132620) (lf 3449251) (lf 9150638988642703196188))) (node (node (node (lf 10000343173) (lf 8264961094718503436332) (lf 10000343173) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 8191147084731138834454) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 15101272277) (lf 3318163)) (node (node (lf 3288604689) (lf 8486511179185817124916) (lf 3288604689) (lf 3288604689)) (node (lf 450585) (lf 8191147093527231856678) (lf 450585) (lf 450585)) (lf 15369543845) (lf 98965375057960)) (node (node (lf 5972893719) (lf 8855473095452583051340) (lf 5972893719) (lf 5972893719)) (lf 15369609413) (lf 132507057660081) (lf 9150395792063801491480)) (node (node (lf 123705863954585) (lf 7969669054559328321544) (lf 123705863954585) (lf 123705863954585)) (lf 16040714443) (lf 3211543) (lf 1053941275965161512))) (node (node (node (lf 1122313) (lf 8634040091381441675308) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 6051252716781923729434) (lf 7449468967) (lf 7449468967)) (lf 15101305045) (lf 3457383)) (node (node (lf 1220755) (lf 8412553067204515938358) (lf 1220755) (lf 1220755)) (node (lf 499771) (lf 972891874627551274) (lf 499771) (lf 499771)) (lf 1974501) (lf 1035926879402246196)) (node (node (lf 972865490711134344) (lf 9150621005030519259220) (lf 972865490711134344) (lf 972865490711134344)) (lf 1630405) (lf 958517) (lf 810733698323644444)) (node (node (lf 55528357437477) (lf 7231979435594699227144) (lf 55528357437477) (lf 55528357437477)) (lf 696403) (lf 3309867) (lf 1035930175722176552))) (node (node (node (lf 95118293049477) (lf 7896026217641687826484) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 7969903251635556663322) (lf 97318457409680) (lf 97318457409680)) (lf 123160269275294) (lf 3375481)) (node (node (lf 99516071190661) (lf 8855392018564662329398) (lf 99516071190661) (lf 99516071190661)) (node (lf 860289795624386718) (lf 7969885257028256448574) (lf 860289795624386718) (lf 860289795624386718)) (lf 15906726093) (lf 1117004867103031372)) (node (node (lf 88521223397525) (lf 9150666042126304673878) (lf 88521223397525) (lf 88521223397525)) (lf 8634004080183119200394) (lf 2105581) (lf 8264952078723155656732)) (node (node (lf 8412526040113556504708) (lf 7969849200743446724620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 52232775721031) (lf 3522881) (lf 1035945568885194792)))) (node (node (node (node (lf 1335435) (lf 7527082324569524437036) (lf 1335435) (lf 1335435)) (node (lf 10920688686960707141640) (lf 7969714098252183502870) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 66526963769369) (lf 3473749)) (node (node (lf 1433735) (lf 8412670159695316156468) (lf 1433735) (lf 1433735)) (node (lf 12148048020) (lf 6494001601647080685604) (lf 12148048020) (lf 12148048020)) (lf 9445746397716005126304) (lf 3506559)) (node (node (lf 118209782210711) (lf 9150666024534118629430) (lf 118209782210711) (lf 118209782210711)) (lf 111063963566275) (lf 1080995317913600174) (lf 1053925882802274328)) (node (node (lf 10671579287) (lf 999895882152001584) (lf 10671579287) (lf 10671579287)) (lf 5436465227) (lf 3211529) (lf 1026915279751708712))) (node (node (node (lf 13221601413) (lf 8265060173910305767468) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 7674701301061115166742) (lf 130303739076749) (lf 130303739076749)) (lf 136903762026649) (lf 3473761)) (node (node (lf 10805715085) (lf 8486529193584326639668) (lf 10805715085) (lf 10805715085)) (node (lf 434201) (lf 8191210143922015158310) (lf 434201) (lf 434201)) (lf 61029808365607) (lf 116557292929064)) (node (node (lf 5972959257) (lf 8265105231896812109908) (lf 5972959257) (lf 5972959257)) (lf 15369543813) (lf 141303419117745) (lf 8486322012608304431128)) (node (node (lf 1008894837821505688) (lf 7010483398720960593928) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 62128917192783) (lf 3326231) (lf 918834384642424872))) (node (node (node (lf 684626317392527492) (lf 8486511174787770613804) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040468655) (lf 738675004102967322) (lf 16040468655) (lf 16040468655)) (lf 14832803997) (lf 3457387)) (node (node (lf 1220629) (lf 7822338321638029361206) (lf 1220629) (lf 1220629)) (node (lf 499765) (lf 7674701315354766327856) (lf 499765) (lf 499765)) (lf 61030076801099) (lf 918834388870463542)) (node (node (lf 85231410240267290920763402) (lf 8634085150467459645526) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1777861) (lf 8121147447) (lf 963856087935942684)) (node (node (lf 88253503491431971867082756) (lf 8191291192222633558024) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 48933972369477) (lf 3424565) (lf 1035940071326973992))) (node (node (node (lf 6346382602072256233604) (lf 8633895980591412068404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131953275011216) (lf 7231916398394055458848) (lf 131953275011216) (lf 131953275011216)) (lf 53332690018385) (lf 3473785)) (node (node (lf 117108525670533) (lf 8634040096878999814198) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015575691422) (lf 7969930293024530235454) (lf 105015575691422) (lf 105015575691422)) (lf 16175177901) (lf 1053965467436007520)) (node (node (lf 121506840682637) (lf 8855473106447699329120) (lf 121506840682637) (lf 121506840682637)) (lf 1679437) (lf 7986864223) (lf 8855247889082935050268)) (node (node (lf 88858040197222780681601030) (lf 6051225691885624573972) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 52232641372183) (lf 3227973) (lf 1035951066443415592))))) (node (node (node (node (node (lf 548875) (lf 1053967664244621352) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 7969849205141493235732) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 118761685827734) (lf 3260743)) (node (node (lf 139275) (lf 8855274923874838855732) (lf 139275) (lf 139275)) (node (lf 1532087) (lf 7305766425083811184672) (lf 1532087) (lf 1532087)) (lf 1585320401457315872) (lf 3391869)) (node (node (lf 1237015) (lf 8634085132875273601078) (lf 1237015) (lf 1237015)) (node (lf 516129) (lf 8781650082664010203198) (lf 516129) (lf 516129)) (lf 62129856929895) (lf 8412417942723020161048)) (node (node (lf 990879889489035404) (lf 9150639029324633423974) (lf 990879889489035404) (lf 990879889489035404)) (lf 1495237412451287052) (lf 210014103650366) (lf 8633895967397272535068))) (node (node (node (lf 872488965) (lf 8486313016404165951532) (lf 872488965) (lf 872488965)) (node (lf 33538393350187) (lf 8781397859094644441110) (lf 33538393350187) (lf 33538393350187)) (lf 119311441764505) (lf 3277145)) (node (node (lf 7600842271574581133446) (lf 8265105214304626065460) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7986405399) (lf 7453277329477995986980) (lf 7986405399) (lf 7986405399)) (lf 7181492323) (lf 1008889888475185176)) (node (node (lf 7896026205551422750854) (lf 9150539935839179931724) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11953940565911115702276) (lf 202317723713584) (lf 6715425574329711493144)) (node (node (lf 14966841503) (lf 7969624018563054534664) (lf 14966841503) (lf 14966841503)) (lf 7449731143) (lf 3293453) (lf 837768490630152232))) (node (node (node (lf 188423) (lf 7896161321232462676012) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 8781541974282720559126) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6375956507) (lf 3424613)) (node (node (lf 11879587985) (lf 8855473082258443518004) (lf 11879587985) (lf 11879587985)) (node (lf 991257) (lf 8781623047872106397734) (lf 991257) (lf 991257)) (lf 130857387475110) (lf 126452897726504)) (node (node (lf 119307817394327) (lf 8634085149367948017748) (lf 119307817394327) (lf 119307817394327)) (lf 12027664488512300269574) (lf 974947) (lf 8634031073187070640152)) (node (node (lf 2885984291) (lf 6494001586253917896712) (lf 2885984291) (lf 2885984291)) (lf 132505178595533) (lf 3522845) (lf 1035927976698888232))) (node (node (node (lf 1269899) (lf 8855464070661142249516) (lf 1269899) (lf 1269899)) (node (lf 3288703017) (lf 7305703371390492999706) (lf 3288703017) (lf 3288703017)) (lf 6510338135) (lf 3457393)) (node (node (lf 86321931657363) (lf 8855355989767643299894) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009373) (lf 7969885249331675054128) (lf 4094009373) (lf 4094009373)) (lf 130857723322570) (lf 1053942377691824182)) (node (node (lf 837756402512576650) (lf 8855464093750886432854) (lf 837756402512576650) (lf 837756402512576650)) (lf 1777801) (lf 7986798647) (lf 6641602571436743295004)) (node (node (lf 125906229502117) (lf 6051252709085342334988) (lf 125906229502117) (lf 125906229502117)) (lf 119311307415701) (lf 3359035) (lf 1026937269984591912)))) (node (node (node (node (lf 1138821) (lf 1080990361923141672) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 8781587009179482718228) (lf 22542605918217) (lf 22542605918217)) (lf 53332287348821) (lf 3178833)) (node (node (lf 1302673) (lf 8412634130898297126964) (lf 1302673) (lf 1302673)) (node (lf 1532051) (lf 8781505950983259668512) (lf 1532051) (lf 1532051)) (lf 141302345490593) (lf 3506557)) (node (node (lf 84023517546404981246148614) (lf 8634103147273783115830) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 401441) (lf 7969930297422576746566) (lf 401441) (lf 401441)) (lf 7449960527) (lf 837753097467265048)) (node (node (lf 6375596059) (lf 792710508083281932) (lf 6375596059) (lf 6375596059)) (lf 121509793849485) (lf 141303889133792) (lf 8412670146501176623132))) (node (node (node (lf 4630683653) (lf 6863008545114027376684) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 7305703369191469744150) (lf 33538393350181) (lf 33538393350181)) (lf 16711885015) (lf 3473755)) (node (node (lf 2214731785) (lf 8855401024664405458996) (lf 2214731785) (lf 2214731785)) (node (lf 450613) (lf 8191291207615796346916) (lf 450613) (lf 450613)) (lf 13134604253569890156580) (lf 1080949681804935196)) (node (node (lf 2214797335) (lf 8855446073854818779212) (lf 2214797335) (lf 2214797335)) (lf 117111747289283) (lf 141303419363505) (lf 8486313005409049673752)) (node (node (lf 6509830173) (lf 7010429355525432049672) (lf 6509830173) (lf 6509830173)) (lf 16040730831) (lf 3260687) (lf 1008905279020367912))) (node (node (node (lf 1237127) (lf 8855392013067104190508) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 8191327228716233981974) (lf 3154468903) (lf 3154468903)) (lf 190221820444698) (lf 3359079)) (node (node (lf 1812127763) (lf 9150666023434607001652) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371881812010) (lf 1071964470836232234) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 16712081639) (lf 819754097288069172)) (node (node (lf 7969714099905612644488) (lf 8855464092651374805076) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 14430101703) (lf 991349) (lf 8855491081263790243864)) (node (node (lf 1368227) (lf 7969786148149640167432) (lf 1368227) (lf 1368227)) (lf 16175079633) (lf 3260711) (lf 954865381221548072))) (node (node (node (lf 42334217805837) (lf 9150638997438796218412) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 8191210137324945391642) (lf 7583703057) (lf 7583703057)) (lf 123160269340878) (lf 3391859)) (node (node (lf 86321931657349) (lf 8412670160794827784246) (lf 86321931657349) (lf 86321931657349)) (node (lf 516151) (lf 7969876249829001691198) (lf 516151) (lf 516151)) (lf 15973834954) (lf 1116992772475125814)) (node (node (lf 15944730714125) (lf 9150621006130030886998) (lf 15944730714125) (lf 15944730714125)) (lf 113813212455107) (lf 1693419988264583256) (lf 6715425576528734748700)) (node (node (lf 1026919682631049378) (lf 8191093036038052151308) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 120960574849172) (lf 3350935) (lf 1117009263874179112)))) (node (node (node (node (lf 1204359) (lf 1117024657037197352) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 6493974572352735019030) (lf 26940786647049) (lf 26940786647049)) (lf 66526426882073) (lf 3375445)) (node (node (lf 1433739) (lf 9150503893848021368884) (lf 1433739) (lf 1433739)) (node (lf 3557072917) (lf 7969930276531855818784) (lf 3557072917) (lf 3557072917)) (lf 9445746397716005191888) (lf 3408255)) (node (node (lf 118208171548823) (lf 9150620988537844842550) (lf 118208171548823) (lf 118208171548823)) (node (lf 13356277955) (lf 8781650087062056714310) (lf 13356277955) (lf 13356277955)) (lf 132507192090799) (lf 1008889885857480728)) (node (node (lf 10805829783) (lf 855768599447978010) (lf 10805829783) (lf 10805829783)) (lf 8707854107422429315212) (lf 3482023) (lf 810742494416699432))) (node (node (node (lf 11074084997) (lf 8633895976193365557292) (lf 11074084997) (lf 11074084997)) (node (lf 11068316686594672459788) (lf 8781442895090918227990) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 123709622493337) (lf 3375457)) (node (node (lf 5436088337) (lf 8634085131775761973300) (lf 5436088337) (lf 5436088337)) (node (lf 991287) (lf 8781442903887011250214) (lf 991287) (lf 991287)) (lf 129757741613220) (lf 100064618266664)) (node (node (lf 2214797333) (lf 9150621000632472748108) (lf 2214797333) (lf 2214797333)) (lf 13758931077) (lf 17248952529) (lf 6863008534118911098904)) (node (node (lf 88521223381137) (lf 8191029983444245594120) (lf 88521223381137) (lf 88521223381137)) (lf 14966972615) (lf 3227927) (lf 1080962874132037672))) (node (node (node (lf 79790579942186610048679940) (lf 8855401020266358947884) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449600047) (lf 6493974574551758274586) (lf 7449600047) (lf 7449600047)) (lf 15101305037) (lf 3359083)) (node (node (lf 10403111059) (lf 8486340043499488362550) (lf 10403111059) (lf 10403111059)) (node (lf 4094124085) (lf 999913472794427434) (lf 4094124085) (lf 4094124085)) (lf 2040037) (lf 1116991672695062580)) (node (node (lf 972865490711117960) (lf 8855491114249139077204) (lf 972865490711117960) (lf 972865490711117960)) (lf 13356277897) (lf 991351) (lf 819740897712603164)) (node (node (lf 55528894308389) (lf 7969849198544423469064) (lf 55528894308389) (lf 55528894308389)) (lf 712787) (lf 3457325) (lf 1080966172666970152))) (node (node (node (lf 112710479093893) (lf 8264961099116549947444) (lf 112710479093893) (lf 112710479093893)) (node (lf 131953275027628) (lf 7010510433512864399392) (lf 131953275027628) (lf 131953275027628)) (lf 1008928926440472734) (lf 3408249)) (node (node (lf 117108257235077) (lf 9150539923744552026166) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015844192430) (lf 8191246185913173721150) (lf 105015844192430) (lf 105015844192430)) (lf 15906726061) (lf 1117009265149542484)) (node (node (lf 86322065875085) (lf 8634103170363527299168) (lf 86322065875085) (lf 86322065875085)) (lf 1053955576194228362) (lf 2105565) (lf 8412526031313100505116)) (node (node (lf 1026919682631049348) (lf 5903633724897170210836) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 52232775720983) (lf 3547567) (lf 1080981565829988392)))) (node (node (node (node (lf 1335443) (lf 7822230229749414133804) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 8191075027137100775446) (lf 58827831877675) (lf 58827831877675)) (lf 12691900407449987481624) (lf 3490133)) (node (node (lf 1695879) (lf 8486457135990288580660) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 7969741127546529169444) (lf 1499191) (lf 1499191)) (lf 9445746397715736690848) (lf 83571943735320)) (node (node (lf 6715326495144419672198) (lf 9150503897146556252218) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1613893) (lf 1080995317645164718) (lf 1080947480969150488)) (node (node (lf 12819095707) (lf 1071978764957499486) (lf 12819095707) (lf 12819095707)) (lf 5436465223) (lf 3227913) (lf 1035922479140667432))) (node (node (node (lf 11074183301) (lf 8412634126500250615852) (lf 11074183301) (lf 11074183301)) (node (lf 96768634421388) (lf 7969849206241004863510) (lf 96768634421388) (lf 96768634421388)) (lf 16711950553) (lf 3490145)) (node (node (lf 11879456909) (lf 8634103146174271488052) (lf 11879456909) (lf 11879456909)) (node (lf 991285) (lf 8781505954281794551846) (lf 991285) (lf 991285)) (lf 61029808136231) (lf 117656804573224)) (node (node (lf 5972893705) (lf 8634040113371674230868) (lf 5972893705) (lf 5972893705)) (lf 125908377247941) (lf 9445818464107209818288) (lf 8633895965198249279512)) (node (node (lf 1008894837821505680) (lf 7969714090555602108424) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 62128917192781) (lf 3195163) (lf 954863182198259752))) (node (node (node (lf 106507) (lf 8634085127377715462188) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 6493992588950267789338) (lf 12819226791) (lf 12819226791)) (lf 14832738461) (lf 3285391)) (node (node (lf 29139004497941) (lf 8265060179407863906358) (lf 29139004497941) (lf 29139004497941)) (node (lf 499757) (lf 7969849220534656024624) (lf 499757) (lf 499757)) (lf 61030076604459) (lf 954863185889493046)) (node (node (lf 102814874558611) (lf 8855446079352376918102) (lf 102814874558611) (lf 102814874558611)) (lf 14564237449) (lf 974951) (lf 1008892084880736284)) (node (node (lf 99517413499043) (lf 8191327221019652587528) (lf 99517413499043) (lf 99517413499043)) (lf 48933972254741) (lf 3506485) (lf 1080976068271767592))) (node (node (node (lf 7526974222789667537028) (lf 8855256909476329340980) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499317) (lf 7305703374689027883040) (lf 1499317) (lf 1499317)) (lf 53332690018337) (lf 3506553)) (node (node (lf 117110136348821) (lf 8855401025763917086774) (lf 117110136348821) (lf 117110136348821)) (node (lf 516157) (lf 8191291221909447508030) (lf 516157) (lf 516157)) (lf 15906676941) (lf 1117015862219309152)) (node (node (lf 720662262378037388) (lf 9150621011627589025888) (lf 720662262378037388) (lf 720662262378037388)) (lf 44535388921925) (lf 7449862207) (lf 9150395794262824747036)) (node (node (lf 88859811120685952352403462) (lf 6051252713483388846100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 103367511432038939215151174) (lf 3260741) (lf 1053965465221333032))))))
set_option maxRecDepth 524288 in
private def p19420 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ee60ce80d702c12ede2818396893f110424cc49f0aee12625dac0db050205825d9c0d3032a05d40b04bb189e613b25d7c429092d0576031825102b92eb622b83909757040c22e81828013032c0044073804e0e04001859f00e514be0d2811e84f3097413c84fb0a5e15ea5d4c4f509d914f60088b7a8a6b14f429a857a974f116c2bd4b3f85f62c7614382fc8a3b13b428e469588462dda348c31503fd1a3e28a80a68d130344093468789e213b2341c38100e514c629b85310af519ee318844a847b08f42bd41f1839a07c2338c2630a3d169e2d3805e8cd30c54038465f81a2047a2fac5f50ae5176e5a583468b730a942ed85b91711197627b8242895f025c17a41498186052401a8b7a83bf03d40ef4349818e2cfa095c1890255015e0228056868f1544257407180960d2202fc05f00e107fe0258346809301240ff410d808e0432087c047021d044602381108217011c085407380be01ca14cc55505310f962a983e487c7154c1f143e18aa60f8232bc2df163912c62a884b08957154425544ad8aa212b2329c67b0ce1191e33d86528c4719ec31146418cf6191a2fbc6890d0d170634485c08beb17dc2fa45ed8bee17b22f0c5f70bc117662fb85d88b8f17dc2e3463f8c8218fa318c6410c61189632086248c3f190430f460d8c8218322e2c6410b891956334865c8c9f19a432a460b8cd2182a324c6690c91153634a854c8c6b1a5432b46158d2a193a2f7c5ef0c29172e31a85ca8c4f197c31345e58cbe17922fdc6830bf5172634185c88ae71a442b9468d8d1e15ca343c6870ae519b634685728a9b19b42a645db8092176a5c4c0cf008e2e225b4c45d16d12e8e0288ba286e701a41b9408580ca0212040c0650101080e028820286eb01a41ba437980d20de2103c051040d0816028820484130144104411f809e047a092c04f0249049e027812680ff019403f407d80ca01f2041c0650105048e02781228243013c090416380ce058a0b0c06702c1059603381648b9f065c02781410b9d2e962c7857a8baf19a42eb4b938a0609021a9c05306a500060c582a5000104ae066812b02152e1e0288261098a08225c2c1cb03e1204e1a884068893112459a4673876e131a337c2ed11ad18261e784a08a5b0974296459b8b7e166a2edc24f17090dde0348376811302242ed810c86f701a41bd45fd901e143440945d1812609ea24ac481092916ee1ac840483fb1a24337854c80b30bb43dd40098a7609ea001c04500b1000602280010c6a17440fe800900062e1a000c0450b4616ec00045ab8ce617f22d4c5ef0c1114b6296827a82bb0b3404485ab02b9125604483c5092a16a22cfc59f0b492dfe1eb8463089917a60288b7e8443018c11045d58d1217a22d3c5d50c6a169a11cc065017e08e45c94ba384b2080a5d0c5730cee1a24343405d811e026c02e4b7f84b22dfa5cfc6970c571a2431546798cf619e25cec6250c821a7230cc6890c312e6e2b084670b092dce17882d08d0302f434045e796e6179a349c6950d2618822d8c0bb0b61173633985cc8b3f19cc2cf44938d2a179a064c0c90926070259ac54d0ae62cd43364b9996ea16125cbc54f16ea18825cacb290c852e4e01d807c8b630194019807c8b27182404485930b6116b62d68088972302241a485ad0c0b19cc3024b8f876611e25c6c0cf0b5d000602b800102152e2e0cc82fa80bb00d402e45af8b5e02222dbc6730b6d2e0e284871e8bb716dc33985ac8b5f16bc5a7810a8b2316442ed468180ca05e45c145b38d0216ca0cfc19f05f52e260c5810a96f7013402e4601811e2dea2dfc6810c0116ae2df86830b55173e068811e8b7316e432f85ce970f042c02b85b30d02166a5a3c069168d196634b81f78d1219620f7c1ef002607da0b3c06702cd2e160e481fc82cf035c0b34b83807201f25c0c05104be2dfe0e5820296fb1a6c333c5270b2f165c3334b7b81220bea595cb2b0add2de600a802303d90be6033816685ef0be405082f696ef0ccc22d83e88c7710942b841ad835a121a310c5570b09165631d859516ed166631085990cea15ba5bbc6790add2dae2b9848916d61a1a5bac69316e71664342c6850ae5186e30d85950d171a2c2b94b71839a00925b7c5630b092db6052847696d71a2431c4b69836e2d9e079818096cb109c5a4c45d01e60faa2eec57316921772338c6710a992d8e33d861a8bd718c432085ea96c3185c314c6950c512d7e31486950ce92d762a6862d0cf619c25adc6950c4115a633d85dc821315a420a810908012d6622d84ff067e0e425abc5810a4a2d5634986950cc12d4e2b784850cf219ec31d4b5180d20ec418d837a969f197c2dc4b4d8aa212c45a5c5730c8e2d2633d868a968f0ecc1bd4b45833611c25a1c46509112d0622b83988387023404d81be837b070c04781bc967f09ec307c0a1037d1256340860e83bf03a40ef80248923097428f4473892a12442bd446f88e6028c23741e383d6078c0124b3d88be15ea59dc36d1673112c59bc5730c522cd634a8684966719dc322c6890c892cc62b985d70cd21a32597c4570af52cb61b68450965719d4594c6950d252c9e59389490822257a593c41308322502592c26b0a550bae17582d5059d2c8e23183d708952c8615b82c50f86104c3e04b1f856e0b143e54b1d84d608ca2b7c54f0add) (ReplayFast.packedGroup 6 0x1344d443fb87f627742cf43fb93ba0fea353c3d307c10fee37c86a700a60144027804d13be293c5628b1304260eec029804d0d821afc1fd836909b2135c269831f0d921b0c36383bf09461aec25583330c96278c35e46f98d4e0eec029804f009a1be436089dd08121afc20786bd06d2136419986c9077e1aea37cc09d011a014402689dd0df6272c10d86f88df70274046804d042608444e884d904f51be626c827b1569000e18a80028dab09b437446cf8d9e07ec36a46a78d4e027404d805300a2013c02689dd08121be44ef89b71396276415283f9189e1b8237cc04f0d4e014c4ee8409013e027404680510ae21624269827b0a3e1be437d89cd0d8e084c10d8ab4939b014c0288b171582273428586c8962f014402784bf158a0fe451246fb80a6013c58d8b1707f2294a37cc6f90df627de2af8b5693bb027c04d8474936304d44d849a993ba27dc09b812f135127de02789dd009a26c409689ac93bb04ec09c813313ed1a9e353809b013e10bc23b804f009a0d8c525813313b91a9e22286a698a7303c31b46a798a21a94353840d05de2dbc34e863f0909314604e809b00a2013c627c2ad189b0a1c17d4c4b8a02079c25b46a38d460b0c15e86b28d471a8c15d869e98930144624821b04322a72624c051009a271c10a89c093a7084c4e949cd80a6013410882131399311e18c83728f1f073c1014049849e0122383c2c3057a1ee2317c66d0caa1382070c6550c5d037e07080df0e0e038c3c740df81be03943a240e18e5a1ddc070889c8243013c090801b014d31162ac856e988710e45bb4c41894a12aa61fc459093930f62328c3d0a96152427086590b0130f6232827d18752fc628484a517e2138261dc465089530e628384a709c130de281807b048530d61328526975719043324ad380ca14040f38244944f290c1508a2694eb0c845a64a718946154459a4a6f94820a9455e4a6b9832121a531c42f0ae1297e21f8570885710ac2b84a5d9652160a52cc54b053a03741f249e38c3e0f824cbc45f0729264e27684ef09e2147a37ec43b07d51bde28285828de703740c246dd88aa10841f546b993fe05b44f146b18d62074c0ec86c48d631ad40ea86d28d5f129425646ad86da112a355c41b07aa0f8a28ec0650036003c0338bab02fd0bd6032806713ca29741148a5e8563009c02b41478dba1ae40a382b10036025408f8127012e0bd428e86b10d561ac416d86ad0bda056c16846ad85b615ca355c06500ce154c2aa8991132e1bdc36c816f01f2264a28ec099012e02540458069086615c42ba858b0b1211d40df851d09d61bcc0ad86ab0d5e1ab42328509160d1bce034806714c629ac5368a6f14b229c423f84df0df91bc633685970a491b9e333866c8dc710cc2b846df8cda192425546dd85da0ac236dcb750b050b3e16c82ce8da3281c0b789f48d730adc16286b88d53119422644af94da2a2c0b689f4828f0ac400d8095023e049c0328067028e1aa436e84af0da215dc36d44af812a12ba36ec06500ce15e436dc1830b9e0612368c06916ca15ec368845f09da0adc03480670dbe1b8c36e86e708320db45698afb059a29d2368c06500ce11640dc81828d53006c04a811f028e019403386a90b9e06142bb85710dde0acc36646a98036025408f814700ca019c0bf818301e215dc2b886ef055e1b62158c01b012a047c03280670de21aa40a38c350b9e0ac437985710aee060a158c6f10d52006c04a811f186a03c436882b10db530d600d8095023e1bc435481470db6019403381850aee15c415b86f2828f01940338145028e05fa329c6530d3130ce2cb866c985f0f545e7cbcf0d15186e30d83e09743153c5d046f182d21b6c00d8095023e049c04b82f50132022c61786f3086615c42c581bf0de211d4618c1af05de11945464c2f856e1b6a616c259184930ae08c83e906aa101a167c21f0d0a124c1674c299646104c2318c278c5618e42434c2583960812246c48d08ed083e10781c503b9308e07a829c9843157c2c14c1f8336029a061c0c3006e2dea349c6930ce930761a580248b3f013c2cf4c1b894a0d1a33ec5970cf92e7e5cf844c8b3f014c204405f8b3e017a60cc63f0d19305e27a84e88113011c0444221838e08b4110427d8c621a7431786550a1213842a3858084ef09f40488276982b117c03d818698270c346024c119812119c30b8c0f965216025abc50b16ad30361518a229817128c2564c0987a6103c1f14c07898618543214bfd87a62ff2602c40f1807119c5cd8c01890e2ffe31f869c97fb103c5cd83e316c61a625fdc2ef16dd2fe622a83e897ef034c0b04bf58a12160a5f9c5c10c712fc6255865b8c82196a5f7c5890af52fb633685970a552fae232848697d3119c5cd8307090d2f9e30c86450956152c1f0445388d2114a5f2c33907d92f8e19c83f08c1316343044be18cda19542724bdf8cee2f325eec6770add2f6e21a83e897b3103424b4bd787c6187c33f856e97ab16342bd4bd38c7212125e8c119084e1012227c465089d2f3e5b183e2979b155c2b74bcb84da14aa5e4c0fd07dd2f1e209856e978b18d43424bc388320f8c1f080dd063e061c1cc81a90776122a5d0cba10add2f0616f866c977f03fc14e4bbd8cf2196a5ddc3d508a1166e03280bd014d00ae22c8186800700ac038859b0005)) (q (ReplayFast.packedGroup 6 0x170e169828d19da07ca02fcbd517de2d441b58d07050e017c3b985c30aaa31a44758775128a252c49e84a50aae0f5c59a48eb91d6068c20548eb85a60674205477592860bbc3c188f7193223aa2e1c8731136229423282f385de2e5a02fcd07050e2fbc5a8836b0aa60bcc2e182dd19861dd417481a308160f5402f84a5166a155c2b1890a8f0f0664169477585ba0b4c0ac8cd88b870a1c5f78b510b860ba40d1840b12e5170e5f780a306f60c645a8836b05a606741c5840b073231bc03585c3035e1e1a179cd0717de2d441b58c2905d2068c179840b18be1dd445d88a705c2341262fcc5f197530a62a98bef16a20dac169828702b233c40ce8c29081631f43ba88bb10ee229c170855705de33da63ec55318fa129466c8ccb0aae0f545ae8ca899b3154c66c868c9a0f341c169828d050e0bf4052827306f632541204d07851e058a682c469172d250e2aa82bf18da250a681c2bb0ec930c62328b988a6b30c43bf438b871614d41214d01894a33fe5a584ac8c5f1294317436386c60fea67ec06907d20fac18c80ed00490f9e034831907ce00940af818499f711a42254cf98ac233de2348b9899eb0dec1d58398980f01a40128101180d0f1e22d8015068201e41bd83c7073133ce05182fc8b2b16542434c6185ba3182678c195037e058c049802106f533be15f898499db004400a816301460dea5e4c45b06822f22675c54f0aa2230a66dc45b06662ddc1f7843b02012f4e3158bd2992f0b143d54be197c2325a00cc01919b533a60dc82bd0ea1339e2c5857a99cb18a416e868499c333842434ce3890e0f8c670c1a901ba305266fc8cf187a22ea66ec56305de160a66dc09f06f52f0e22f86770cfe186431f8bc297c30f5422f8ca90c5a18ac5b1863917852cae0dc8771858e1cc2272c2dd0ee1114610684c281c32cac2a1854509ca03842284b2b8d0a2f843148b2a99b318c45dd4cc787aa10646548cc70c591de6170877899af0b746654cd58576205a63fc65505d231fa669c2ef10f92d865918b611811334615b8876999f118c5354ccd850e1e4a62ec28718b9332e170877e999310342014cc796c60a541f14cc58a962f82661c2dd1983155465c4cbf835e05ca65ec4a30dbd32ee2a98cb9966e32a265bc1f7196b198c2924cb38abe142c2c0420b9816149c10584c29963134c46240cb819609ea657c2bb055e1f2a656c5090a1a231a655c2bb101532a61ea8c3a96bf0f5461d841916bd329e147802499470f546518bba994b2ca45cd4ca396c20f82650c7af058a22ea5afc55716bd23ce1e583988f230abc47945c38b861e423c3c7870f2930c623281af14d530a63bd88b7186221f22e1c2dd01ca05cc2e18b6318120afc15789008f231e546148790993f0aec15f8814993b0b143d84c9b858a1d525afcb5f0add18de3148636993306bc6144c97858a1eba64ac01503e512762c6849c99270aec4044c918576201a62bcc571199323e34481548beb17d41884c8d85761faa645c3cb07f5322628489a2990f187c33f8bcc990b10fc24b4c8389a62332636c46712d315845cc4793855e246a02fcc6d057e1e4c02f896892e725cc4ac82b711e525ce63782bf12e51e1e15b878692e71e5402f89728efb0b843be4c81973622b263fc69b0b05317e1708c5e98fb230c63dc2b710f131e615788fc98ef153c2a988a498eb0b143db4c73899a2312638c50b184131be15f898098db0afc4bc4c6b8a16268a634c2bf12b12ef65de8c4498cf1f9c16089508cb7196c2564c6585761f9a631c2e10eed1dce16e82e10ee53186170877a98bf1dfc15b876e98bb0adc43e4c5b894a2f8262cc419081e22c25efc5f717bd1dc617082d50ee1315e16287b482bb06340ae4001842600020c7c3a5031d13062af84c0982315846084c55884e30aa61ec50918791c1e1638706841f00a41074683815a1a0a246c19b0919114e1eb845280e702b40394bdb88aa2f6a37dc1a10df50fee22f83fa989f13dc274412b808e04aa60cc4f309cd10ae2c5842a962f13f427884fb1832024c58b4c1989e213ec1bb4c0786320fba595c54b08a12c5e040801506f12c4e1df8484958b075c2564ac18ac2160255ac42307d1277e2a8868493bb142429349d9886210224e8c1d51815273612c8208939719142e9401f803e00440f949b98396081a344c1250d12055a060c0c1010507260d384748093072402449b7807e04124d6c321183526ae17282e710591b463688a6c935311541f549a5818a09ea02fc0e517f9009e013805e90b72eac293484990b60c8442449a38aae2cac2c049a188322e8202fc0a900be015a057c13b015e015a37dc3b308e91be627a837109cd146e0d182fc8a331464052851a8d87128c605850b180d164e12c8204807b00f403e418f80c2012c1fa818f0b261a42360c2dd16691af622d83ee8d770f541f0448b9832122a303c45d07d50bae10f82ea8983142c260410d8a160bbc61040058c0e18145a785ad000a0432352c4a309551a8e2ab858087f7140c03d839882db0bb43104017802e26b44d0816d1355005e00b89a502de26e200bc17102d6268a006c3fb001a005c352859f888a0acc34f401787f609fc22286a2801b0fec04d808d002e003409481c10b3e1aec13f843902051aee15a82c30d6d05360d4814c8d4b1114352459f809e) (q (ReplayFast.packedGroup 6 0xe2463e839906f601dc1b74b17814a33ca53ac54f17bd058e02f82bf0c16058a0bac3ef02ea2c724f7c45b09f62f521f3c3e719f9278e17482d282c70ccc22d854f1a220fa200fc4fb06320e341bd8245014a028c00f8162925b116c27d833f071231f41cc837b014a024c051807d0022058a317c5690c820a643178346908713245e285368f230abc41d462f863e03741f7453799b225fa02fc05f0a6e228414387908a6f136429b461d88d219621c0c38113dd14de3178a7509f218721c4c4f9071214dc2bd462f925a017c42182dd162e15541b5862f0a1a278a58bc2bf108529d602f884306d60afc4a584650cb2278e268895486df01a41b78ca6925b017c633884380be229402f8c968ecf2ef466c465999b2196429f464b93c6192a305c2e105be1d9a2beccd11175017e02f857d190a017c2ba84fb06ee0eac2bc857d093a13f40528379002a13e401080a3162e0dac305892d02c6125c2068cef0aa606e4081818502b2328c5dd83210c62210c171868c925b2334650892c8c17182c02f8579162e13ec2be8377075612740528379002a0084051836b02c606e4081818502b2154c6728bba8c170dac02f84fd09f60ddc1bc80a5075615e42be8b1709f212740518a75094a0054010855302c606e41ea860b0206155c0c2815916ba2eea53ac8c3050e31ea2e1c2e303b22d322bec4d900be13ec27c84fd06d615f402f84fd09f60ddc1da8379014a008c5a885c30f2b0a1c06fc203098d017e26c80df00be2f64172858d14ea23343ca8ce9187d29d6172858d057e24b63bd8b2b187d15f65e0857d12ee217c53a892c8afb154c2be886f05c632e25f0cc9f18ad2f6602f836b178231bc6618bc1919a2d7c45b4b6181ba0a624d6c465155d017e26c805f0c3b16342bd845908ae316a172c3ab05c9182e41688c31a12225a2f9c6410be5170e1b585c30aa61874661860b12fd18761b582bf0b85182e16e8cf68b87154c2e18ca908ca2d7c31888c90d3a14fa2e1c823178222d202fc4d500bd14fe286855f0b010e3e1908be680bf017c1b5853f071d15f62a98ca9198e2cda29fc3d50aa60b7415f8cc9094a0f8631786850c52112c2be8b34871f154c1c7882d11760b7c65c438f87aa154c2ab8b5f1166208c25282df1669076e16f868c80bf037c1f081db057e0e3c1b5805f00f609140e88cab0b8632a20edc22305960dac15f8cc312f2076c49843e186d60f8402f853f00f6230c45d8245195207442e1c62d0c82306c18f8c8a8a7f0dac02f807b17c10f865a8836b0a7e230c44b88bb07aa0f84206840318b114fe5af88b3111a0f541f0840d0822100c45343e186420f8430e86490c1626b41c381d10a2301ac12240df89aa037a172c3cd06ed037e0b480df18c20b942e1851101ca2d441b5853f19222d842a98baf83b2169a5b0c0e510be2d8442a842f080514fe29f8d0506ed1446072855306d60afc43789850a220f543458cb912722d8c4c083e30b1a115c5ec45c382d231842a9836b19420f5434286291952112c45b84690b1a115c1e68baf11590b960b4805f18b509d60ac82d281bf05a4631805f01be0b942a9836b0b8630bc63e837b0a7e09d4264858d0d0a18a431a8cd9195225fa617c5c302d2318c02f80df05ca0394678858d08ae0f3424b840d0aa630ba682c45717dd33c617285531a261a1431a8cf106d63412689c36b09b233262a98cb912f1170e15f80df82d2170c631805f0aa60dac170868b0d0a2d8c31486351992037c1b58d1299930dac63e837b0a7e132466c88c8992b028c05281629287115c68b45c386d6170c63184d10aa60b8434286350c5218bc66c8ca9116a115c2c6894298c705a462dc37706f20294051802102c7058c58e45c38aa60dac2e182e10d161a145b1862909aa037e0b483d51952112c459846908ae0f342c688a9092e103421680df07c5170e0b485c309aa318a2e1c55316a20dac34286350b8613542a983d5167611a44548cc917bd170e4478cd90b852c7658e82d28b4f1a2c2b482988a230b9464a422187a615320edc2dd0642154c317866d18b61444324860b135a0e1c1c181db044202b42d34d1f88ce1602642c5790aea3212614c2b718511d1e15e87468e8b0af43a2461b8aa6186a68ec1190809346e1cc806b02e5341626c84d11a091e7615d879c97b30f345ec4d1989b2233268bc3cd092d34561a884029a270b842a9862f09a2143426c88c89287154c17089431a26143445a494385c2250a689c3cd092e34462068bde992b01bc64a48e5855e2392687c5551a1b0b8c6784d0b8076021253ac2e303b229d25e0ccd90caa2f02684c2df1a0f0c842a9868d0d16316c3068641070e08b44d64c958aa60c8464a4d0599b221aa67bc66d0caa3362642c3cf190914fe049853e9083133c4204cf183b2340263ec023002a31f213ac0a5012609d2676c2b710313366253850d09c132ee25286de994320a41738ca08a7f1624052827584ea14fa650c553105222fc4498321193301bc64ac68d0c1a0e1a63ec31918d307b425b4c5f855e242a614cc4510f525ce65082bf071d2516681877e928710642a98bde927b0abc47448eb85761f823bac2c50f5114fe1d583b50a7d170e2648890871f0aec40142738f720acc440405f89aa017c1c78243048a09cc2e18b1d01460dec3b9c1cd1929) (ReplayFast.packedGroup 6 0xde2421c06705a514760458095038214723cac79515fe120c546479588fe11f4544476795162bf42408b028ea30a34653474d80ce01940c2474b8382060a380c2bf055e0af43a146fb8302061405e81c08de70afc311c2af05761f321cbccf5072d13e627c8c6889931424351444f86da30f21f3c46317a62c8a0bac0471719006619c82bf02ea006416e83e708ca1554342868d165218a431f844f099201b429f836d0c4619ee28485810b0e152417482750899188e49d84cb126913262aa868d0c7e1a14594868b0c46119422e84c9196619ec1df8b6b090a103409e83f101e61d44265874c8cf724e426589328993119422e898b0ad225c41eb8287123204241f4843d0e9d113e22e8b590776121420683e887cf11942aa845d0992113c1f382dd0d0a2ca433d806d0a7e0db449b467b8aaa1a14594865588ca2fec143891a8c3b1174079843b07e1113e27c8bee82eb0ce430e82bf089e006422e867b0caa0b8c4308863107a15a41b681748cab155422e86f30a1219b43428655165218a411a89310ad224a42348ac0846b14241b6823509c20ba42a582d302b22cb2379c92f13060db42b4868512be18a41ec467b8aaa0b745ac83bb0cf61424378467b88ba260c2b484cb12be25f42348b750a7d187615f89810672217c171855508ba15a44ae84690d0a2ca45fd8287120d15a621283e888a7142c292444f80320f9c22e84f917de113c22982bf10c5114e27c8bef08a60db415f89308a630afc62f445385c613e45f78555057e210a227c45d09f22fbc63743e788ba14c45ac401980320ecc37d8475034e0b4a00cc29300310eae27f8b3c86f313fc13ec45f1749006600c836b0aaa0b74036c6850c520f9a00fc4670826268a00cc06d003e00620bac85307ae11a413e844a803300645a8845d0aaa0dac227886105ba05d41bc8023002a33f433686850756109432a8b290c520a1c1c5417589fe15ec2c781750996214c30e885c871708d4174827507150eae15783aa889f0dac17185550d0a18a45a882af075605d414388f907b30f5c67d43ab857e0a1c485438b85de114c47c42358a1213842a3858281c71554345866d0ad2175c14c823500d61bca036c2dd06d601b4071838b19821554426894d05c607641b5868b0d0a11941cdc6410c52112c2a584ac8717038c4bb82bf1302217c0ec82e30aaa1a2c3208c0b07150b962858526835b0efc5f640e3803e01b407182bf0aaa0dac16e81ad05ba15543428b291972256426582e4870309ac29342e582ba254a0d6ccb912ad038e5a8855506d6251c42f83d505c60b94345895d16c60afc4c08403081a10cc1f180e30e9505de146802481bf119c0d6406d803e0dac5a882bf00da0f641bb837901260eac011801503ea02041cd838102ea0b742aa876702ee0f5c4b2885501be24aa1cdc55507350f66199845b003e0afc03683ef01ba310c2aa886f130a0b8c5d7439b90be2604171817505ca25721c5c4d312f501b6036833f06320de2036cb5106d60e2c33d837707360eac03643858d0a157c2858467181d01b62aa876705ba1a145948629164601b4265817512d605762328cb280db1a3430686850c5221bc3808939077e119461d844f070a2b5c2a483d900da01bc0ae8b988ecf1554436898b05c605d40bb83d712e119ee1c5845b07d210343b382e30cf51d9e21c886e8cf71554342862906d6119461d8a6b0a9214e61838b988717135c4c042e587ae1a34234867a81bf07641df89ac80bf00e403e401f80be006406f801f0716346400f82e5071622dc1bc831900be14d62a785570a6a318422e83ef01e61dc229ac46517320a1c669438b803e0afc26c8ccc870321bc4c2893903b2170c2328381155d0b9600f805f05ca0e2c24ecc5d11990e2e02f801f193e0b9627d845b17dd007e26c801e82eb1094201401f80be006400f80df88aa1634172849d092e10dc4f7837706f2029405180230042005418c8175180d007e00f837900460ddc1da80a501be2d441b587671176119432c879511910e26171876c803f037c3b388bb00be116c27d83890af6007c29c8c36803f13ec22d838b08ca332c3bf801f035e0fa41f78399081a0374035848717e605ca1c4c0df0ece22ec02f8535105a0b7c45d8465071233ac2fb869717f60a1c440453580be20b416f8b5106d624b467585350d0a10343148b23080622c24b0c46517f50e2614683888ecf037c1b5828705ba1554342862918be0f9e2328c3b089e15240ac89e317310f1e01c80bf00f90dbe234846512c1007e19f801e86830adc163872681bf0afc06f837906320054010802306ee0ed4052801916a2017c1b58c9508ba33f41f7840d01e61d9c3ca82c70e5d037e14680de82ef2cdc61d40df80be116c27d801901be0f1c0bb807b07ce23ca0bbc05f003213ec06f83c706de0dec0108cda82c70b143d640df80be0afc4f7845b09f600640b18389050e0f2c58e817719fa103406f417788b60d0206fc36b0ece155c252845b00322f2406f8177098d037e5e48557094a153c00c868b0cf20dbc1bd831901be30a258ec54f104a22cc43c84650aae0b7c1778b98898f0b7c413438d85be208a0bbc0df071a0f9a06fc45b09f62d441b5839907de05dc06f850509c231fc16940df898e037c12f82d2868301dc1a083988713116c27d8019067e)))) (q (q (ReplayFast.packedGroup 6 0x119416f8281118215542fb8697096500560068019002a0a040fa8b6504ea2094432884b05ba142407e427588ca0b7c13a8301917e15542fb869717f60eaa13ac2df04d6142407e889d0aaa1b9a0fac281001a00640fa88bf0aaa0b742c041f58032003414080150a1207d441282dd01fa1a5442541f58032142416f80fd0d2a1d1444e40fd8aa609d2006c45f12a600540fa8281001a03f446582af02ef0a1c48c40fd96ca11942a880fd02ee20ac16e85f70d2e2fec143883881fb15444518d0d109d0036140845f12a600540fa84650aa20034465886d0e9e0b8c0d88a6b08361a544ab400d88be254c00a81f505021474232800d0aa203f40bb8725105606c420d893882ef11942a882df03b617dc03682750c621a5c26f86a917f6056414380e310fd03f622f8953060210942b483eb01da03f419781768603228c15e874883eb1544140846503ea0c041cbc82905ba17dc34b8bfb072d0c060fa84650502154400a84a50a12151416e85e107aa0c0414388190ac607f2180c6630d2e149c18085868a8b15442fb86850d2e18a42a245e185ba1a5440f41f588ca0a042a8845f002a0b7c13585f70ae61a1434b85d90bc218a45fd85450b022d9432b86a902b20a1c43e81d9046e01ac0fa4657991a22822c0c46508be17dc34b8bfb0d162d8c3428629002a1a542c086a902b21e1c06e82870d561cfa2c0c74711411516232867a8a530b7c1c9c5510bee198c13589dc84eb11942fb86850d2e18a42c386a905d209d2113c4a50a4e089c117865b09c509e61b5826b05be15442b985d9046e01ac32b866d0c92306c26f831f072614a20facb610309005600a815908be254c00c827908ca07d44b38b7f0c621a74259cbfb050e24420fac279003200540ac8465106607d42a08545089a18c434e8bfb0b0214241d5c287121d09e600a815908be254c2a8827905020eac25986310d1a208616e885c89672dfc35480c912810eae1408551106e11941d5882105ba2dd425948378aa2117c16f84650bee1a1434b862916fe1aa4226854901921604284893e84f300540ac845f12a609e4232883310ae1c945bf81b1082a309a419c465075612cc34b862b0d52310c42344b397f60a1c41943ab8ac22dfc318869d17f616042848397850e20da147cc53090d09e62a8801502b2117c4a982df0bee1a1434b862903ea11945fd8b7f050e23fa0fac2df0d0a18a42fb869708ca2fec5bf844d0a921604284828711f9005600c845f12a607d400a846f0502119413c855505ba0a1c147839717320bbc48743978aaa119414785f717321a5c17785810a122442147c5610ac623ea13cc45f104a22a446088bf05be158413585090b021a5c2fb8553133a267c44e8b6904f107d614389e303e9038e0ec80e283eb11bc00a828f0aa2006416e839703ea25321cbc465173215842b1883283eb0a3c22f82dd0aa2251c14081d9051a07d42328aa500da17dc26f83aa851f0a1c4f18281072e11942a884b3051e0b7c5cc43978ac2158c43a428f894a154440c88210ac62fec1eb8652819303cc21e83ea802b0a04147845f0f0e032422f8b770206005403b833712920e5a3c3c1810f0e1bea064c45f087203243c3892c92bb0af415782bb0e19254e27d8bee89c71294271494d8d0a329463c44b3990212cc5ba49498aea15c24a3c0ef00ee061249dc1d50e150e4e1dd839292730b74535493783f6130a1bdc3330c39032622f892d0df60704064810302f2024c00a833706f60e4a49ac3b308e124ce314864292631544680492f880a101c1db8474925b06040c18039020524ae16287bc92530ad43e1492781460f42492c26b05be1b9a483c34b063914a613585290cc60b7c2fb401989ae0a0400c48f384d2149a35dc55705be14e453546a38c521132316c62d16c61aea33ec467196514de2848cdc846b249411a894889bb0cd41c844538bee1a5c2c043ab8d2e161a1c3c4530cfa311200cc019070e13741d58897117631dc41682df0cda165c26a88cf077e2c9226ec3ab070e006463b84dd0a6e119426a83790caa14243428b290d451956227881c8a6f228423284b308322e5c1838a6a89bb0e3445b888d0d1a1a143188b290c6a08d426a88b8870f0eac15f838688930efc479438785ba0e1c26e85550d0a2ca434686310a6e1aa414384488a6f1a1431a893106da133429b44dd8aaa1a14594865513011126224836d19510e1e00c890687070db41c1838708fa08b4662844a8893155449c88e900da158c232844909ba1602485c181030a02f404049078aaa252c4ac8851124e0b8c1ac48f38a121492354c3d50d5121be16e82df1059217e15b82c50f4913e6134823287570eac2c7833509f1213615d872089f3117c27f88f300ee0a3427c40198672006240ec2df10391b3e16f8820882f117420683f101e6105c45d88b1082a1cd22aec55d0ab621d229ac735056a220200cc4d708ba2ad400c44b385be20a21bcc895119621741acc36d00d9006642a80f308ba0fa407f8287051a00641bc84d5109a105c42f858f0af614742a780fd01da12cc1ac84cd179a09dc33b81f70bee217426388610a6a1b3c6244535804a0c741b58c390a69218616f879690bf0b1c39544178e521cac20b88a690bb0b7c4154729883a104c394485588ba0fba426c8cd112e0db466f437989aa) (ReplayFast.packedGroup 6 0xf4c1ff483380a601440278a43144212fc51d482985460a84512482383a20902105c4a30d2e1a6434d86450c8e165c105481b84fe07ca361c55f0d851ca627887288a5f01ec29740c988ba0322305c2dd0c151ffe2aa8cea8b5f011c2d74005808e00123d4c3df06491e9e01b8b708f4b15442fb4793886e26a23c8c1af090d1a4e3498bcc8f0f11945b7423180ce0194118474f812a025c59f8842817702ec04046098c122b7c1878a8a8e970bb45cc44438aae110a24dc46109351cde17687368e93065417c458185160be20afc02502be0b4a20bc417057e16023a3c1eb0c851d1647588968c5b18b46544233843e08ca39fc2d510351cd619883ee8e53144c274431993d62a9c1148aa08463022c04a874a845b01a418c4225844a2b244f9822d155108963948225046227c2394c9ed04522a8a392c2ef05da20ba341c2ed05a100b6016868281af067406b811e86330c6401247078a0a13a2380c8110576232237ec55518ed110e2b084428d9f097c10246c185b22dca000c13300010c5e18b864280b30bbc02c46bb91621aae15d87f88d470afc64b467b95be2ab41128aca8cb30a2432c42fb80a2027417d465b834a055232cc28b0049195e130820482c70afc0b14655857e0b143d34643850a0a0c01240ed88ba009407683ea8367061c0c281b305f118d603d89968c5f0464156462381e20a7230ec41911a118360dc84988c130c141838a828bc31784182830f1519178657083071509105e20b87071099160638382c50e1515f62be82b3056a1c822bec74305861f322aec2c7056e0b1438645458fde0aec452453f85de0bb446d453792ba1e9415a870a8a6b116467345318126028c0e0452f88be2eda0bfc1c102fd14763d482c5112d0bee027809b05f60ab2271c2d517d909ce245827289670acc43f42738c4609ca24ec8cf04da1ee2245c2bf10bd113e203852f0805110e2af896e882f1c1c39a43d98122023c17e43ab83b2075c3d14393837212821a0c4410c110bce3228cb482131a8c34240fd8b16110c2b8406d8b16297a00cc2ef16ea31c2006c06d003203f400683d912f103f607e806d00320a1c14083aa81fb01b4006801910d20a0446182e30aaa03f2036c06d050e00342988287050200342be806d82120afc084806d001a33320edc0f30df904260368281001a1272036c10900da0a1c00681db16ca1c045b2828705020d020edc41700da0a1c1408ced050201b4143848b083221cc23282df05e5042603682bf00da0a1c1408ced021201b41438281001a076c1c941098212105e15f806c821301b414382810aa2003422784650d7633b2036c06d02122d94143800d0e0201b40848b65050e0a0400685348213003408482870f22042416e806d08ba12942a881d90c5e1a2a084c287050204221cbc31f07d10e0e5ce8400868f03741cb41db894a104c2a88729082e1b3c1bd831f03b61a2c445860d0c6219041c183468917154423286ba872715741c9444f8826316444c4397863e0fc2084c06d001a1544466882d110222c416f81db08c60f5c3128b3b0212225c1bd87348457108c1f54227863e1872110c2b70f7d01b600c800d00da25442a9886912f20a0446182e301fb17dc34b828712c2244a071c2210c8501b6006806d10c60a0445d81d905c624c44c0406d850200342a8806d105a119416e85f70d2e2fec143883a80db00342278281050e08ac2a882df0d0a18a4354815907aa12941138b3508be01b407e856309be038c440422785be0e5c113444f801a252c22788a510a2343c4ac444f90a20b7c2a884650bee1a5c5fd827f11ed0f6614082bf11650eae15b82bf10f108ae3c988cc844f24f444b41f78aa207dc2fb86851a02198c31a8527044a138a0fbc2270cc619140fb86af0456138a1c9c2df174109e62b78b330d5d0036143800c846b22cc15d87fa801b08d4006801904f2240a1c6ca5d0cc109e611a800d00320a0415788b2846b003411a8281116e0aec3ff423585020e3413c800d00320d641d583590aa208d441e8849197508d62a883590d0a18d43148b29046a0e5c686888c846b136411a438d850200341ac838d104612942a8866d0c922b143cd438d8502003422f8953071a343c45c438d850200341ac8392871715841eb8469173e161213cc287001a1544140835904f20e2c34282af0c52237c47c836d07b10e2e43b88a705de33e213cc00d0502117c143827886b30b741c6427992a612942a882791046113c42942798aa20b7c1ac81db0d0a18c4594863504f20e2a227c56107ae1b021bcc6970c8a1aba13cc27903b214dc43b435992120abc45c4301884a0faa0bbcc010b09003600c800d02ee122c140846506f20c04232836d089e0d6432c8555117a133c460437988ca223c2aa85f70d2e2fec1bc448b85be20fc432844f09b2219a1bcc28711c107d616f882482ef00342a881f505020de4245835909b215442fb869708ca2fec0bb448b8916224c14388e4891711942a885f70d2e14fc24588411089122e26c85511a1a22521bcc2dd09b20de2181c303090d0eae2a8845d0ad20c7c65d439786da341a13ac5890ae107d62a8800d050211940fa839708ca154416f85f70d2e2fec13a828705761f2213ac2df04d606b444941f58a8a0b7432a4015877e122a006c01908be254c006801510ce)) (q (ReplayFast.packedGroup 6 0x1ec415e87188e5b0b0c15d872c81ef03ac07b8024911b157c44643bd93960ef2098c0b70261224e2b08d1e860710ec18144e789f6139a02ec14300b91ed62138868874b0fd41d247a788462f92169c1791301067627882d282cf06740b3477b809a1e9a341c2d50d0515f62ae857c8e63117c4a3463d840e081414f82490b5d137622b84ff07921372301c58d1285097e1b2836107f5082612f82088a330c8420c8872858f03e44b8422f88ba03cc21d8be2806300c45f041c584ca0eec295403189a6231401882c7116e157c11788ad09b210bc46585190a1611940e28b1a845f134c462855f00620b1c45b8467038a136446585190a1619f458d869d0872111431f88a1045e1cc21dec3bd001900c626c8030877b140c59e403191960b1c45b83bd08ca135c45f8cb10abe00c21dec2c7116e1054398840f1142180c44984d9058e22dc46583bf077a1a5c34e862b0c7e2dfc5a18159035206bc3bd845d16cd180e16388b7082a1cc420788a106f6318426c88cb077a1a5c26b89f289831a1424982d0883b119c1788b9887e715645d041c5858e07141f9846e877b0b1c45b867d19610c0e07b833b07d907164c588cb038a22fc26b88cd18e60b1c45b8cb30a161a6c4d18597081a1064450886d0d1e224a117c1b10836121a0e2c8ad119600c446287b5045e228416388b70d2a224c1df81c5060618e43318697091214ac184858486070b1c45b85510bee31845b28731083a320a117c2c7116e08bc26988cd17421a4c5e6867f0c7e0c0a117c2c7116e106464141c5858e22dc242863d0b2e2f2a018c551058e22dc659850b0416128c4fb84c10d2e1a6434d83bd0c8a191c2cb8c0b0956130c29380310d22071430185c90bee08bc0ee49f38f4a22fa105c50b041632ca4f8c553179d27be21b8455185527b619583e893d703cc0ab4771886e2d22084c15b0211199e1dd8bec858f0b1c2c58be0887f0c1433342c7858e23344f58770858f10fc4f58731058e15c446649eb81fa2f824f3c3bb093d159e251856693c710b420449dd990e1a9a4c5cd190ad62f824c3c987131214344c549878a12142c4c3488d894e1434261485b85ce01bc446464f84d2216a260c4a31966193c26042f38a120bcc620438d871a14923afc50b0ebd113e06381c081a3101c068844e85af0b5c14c44058a1610124e5c4f5167926c615d87a2935b13cc25b499f82322de44bc86588df70b8437d499d8c8e159a37bc5470dee13a24cbc41304f11dae1768b9a880b2df42c3411b880a100c08d8c1c862f0b7c16a876a817b014c18b4083817a020a4c9c03f007606121d6c46b09320eb420449858b1218ea4c0c0bd00ff00e403f496b83ce15e44b584b6902710c4409428f88ca0a3a31bc4870c6e112a42dc50b10b62742347c3bf0a49145e28b868e92fb15245e7497b93961aba4bcc03f006e054a1d9c0690766307a4bbc3c9168124d60d089348b030a1c2c0475f894614945d584aa842f085c3af4971884e0faa4b5c331068a190a4b3c2e719311d9e199876692cb140425b49618a0a214a4afc31f06d614ba4acc4f7189e09042828c3492af0b7c3d2495389ee13b231ac5030c69093605a824c8e6f0bbc39b45cd8aee061a024c5cd0091172e2f482448b47172c2d145ad839e0812126c24d0b5904c61cf818902620fe44a980070015254e098818907f20012334c39f0cd107fe1d182570b59001600281fe929b041c0a840578162015a2f7c5ef0b7912561d084948cdf0bbc337447d943611f450f475f8ebe26fc0998a1c8ebf04fc4d8461d8a7e0bb43af82ef0c39047608e84049293117c1c845998b3210024a0c40f0a8909460318250927f0104082408980ca23f4122400b8112001400581fe905320a4537493d836a12623afc2ed05de234a0d5c1b103561d7a06dc0db02c124e622c81b9068124de07f845d0e9924b6078874c921f0afc35a43e387a610441f1490386722ad247ec00f003a07ca47dc56b082d17d616a85f48db301942ba824484a309442d746b98d7227f20b7c9e714aa05bc4ff46cd8d9a0aec36c48f98132025c034899291d70e641ca831f06d62fc2472c0691761230e12280bf00fd1b9e2a786e6911b2cc411b488b91162292355c2bf0d55222e1908896869f0d3c203410f819a043a43ec2bb118521d62b182f105b61b6a1bcc37917e9159e2b38936895b0994256423385b208ca439cbe717b9021601c808490db116c19f83e890d3046420348678ab6118c5a943838ac20e0c2c2486587a615845cd8467081e0e0a42fc43707e11e5622e83e8817700cc05d46ad80820fa2289c3d70d59139e1e68bac85a7144c27342cd82b20b3416989208ecf116c1f846fb8aa617da02bc02900ad085e097813b027a26d202bc21700ad17461fc8b04823f1e543b3405d81a2017408f4491907e00dc0488b7a87631bec0cb818086a70ec418d835284bb09742e8849090bb30b425b485787520e8c242485389e613a2427c11902a9213607c829c909715445d0854719fd212607c843b07d9194e32985848c9f193c34d484786a21022422cc71172a302a2f5c4410c1912b62528649104612b2270ccb709c115ee021822c889b17ac2264195832a05820bec17d0af521060e78206907f072c10143a5874a1a4241ec39f07f21a4241bc36b09cd076e22e81da87ff) (q (ReplayFast.packedGroup 6 0xea40c983fd000a044404380b50b7a16dc54b85a9049900160058007000905d6030817484df2c041838a98832302dc53f40cd805e072c01b80cd06ce00bc038810706b6072c1028407014a0284367859306ca05240c884790931093602383a707f21a441268a9084a32a041838adc8263299c0988a56832311dc2f0410f8b520e92085c15b0715038e15b8798819b133414d81f2805f0d9c01782ab04de038c4dc80370396206c1b084d709aa09fc0e586571372206c42983ed130e2f84351850d0a1210444b6402f84de072c0718657137200dc102809116f6206c42984a902520924052829f0d9e164c038836106ca0d6c0878b1115d2282c57c8ad1161202e406683df005e0644128810b073a16d42fd8271064e0c4c1be8374821f0fe408782cd15e22b945678b0b032202e4031839f0015043e087811103222822166c3150b6a16f42fd85a904e220f450742ab80e2041c153c35b080d09be0e580e30cae26e401b820501222dec40d8853095204a414f859300e20d841b2835b09ae1354155898704de0a9a155c6570d9e2c645768b0514222b6458a839f0172064406680630c7909be36782ab059a0e9c0c88309141a2bac56a80cd00c609bc31e4309874e148c5648a0515c6018c066802f062a18f408583c10b6a17ec19142cd95fa148c56f42ab961e148c57342a7858a17f213cc26704da21c20efc5510aa62542025c3150095063e4ff82f881c7072c01b84cd03e6038c13f849081c700dc26681cb03e62e142628071020e0d840e881f909a60d9c268881b189e204c42480e282fb05f41fe83f715e905f657b83f91605038e083815103520a0402a8a25031e038c0a1c143056e0acc3fc40e381c605f446d87cd1236247416a826d0d5e17cc18840e38aa20a9c15b82b3102a1fbc25280e30d5d063e1518143060a05f43e6891b12f608720bec55b01b20b1420882790f91050e3e082c51201036616287be8097012c1d38b9080e3077c0a181cb00e208141b3835b01b211ec05280a1080e11da06cc1cb006e27f403889b90d9e077c13f81f309aa07b428082ab028611ec10280a10b26016c1b383650b1e03640df817d048503660c780d9023e0c2450f42ab89ae206a0efc071055626e20a1c07113720aac4fe8071137200dc0e581431036135432b885309521b3c2c9836706b60d94094836107da262c0ef8a2f146627e45168a37005e0c541ef83250bf217fc2df86270cd2107c16287ed0a0e1faa0efc0b903be16ac30883c5060a290a0efc30503bd09c61ef802f0649077e4fd8a3b147e28e401783150f51050e0e580710d9e164c4fe81490286077c11ec307061e28aa0efca17060a28620c7c461031e11fc23e418f847a2922038c07102c3072c01b89f281b7156c4cb40d99462285c2418a3280e3036401b84cd170a088c0e581f3098a134c4fe84d109720d9c1ad836506c201342f4820317020a0404b80a1014a0924409884901b6052407480f103be05841898071135e0e6a038c461093e284c0c7861d00e208f62408a1c81b700dc0e5836113fa13340f98203012e212406c8813049202845c284c5170217a426984d109720d6c11e82810446016c1b38365006e0134321831302a2036c0dc8a130c3a0c1451940db837e036c23d8071031e28f2038c071145615fc51b418f8afe2932038c0b900e2291c5288a15031e291211ec03703960d844fe84cd03e62124026803713fa03642668b85098a313c26984b906ce0d6c1b28361059a11ec0e582030492029404b8b8103e60a042f48b85044605443218313063a0ddc4e58457047a123c5258a3514a601c605c83a30a460f1430886130c0a16440388271147624d6162853e859b072c4fe80d90406028402d8367059a06fc0a8439b88e2293c5258a351302294a166c1cb0406025c5c08037099a07cc2f480d9098a134c4fe84d106ce0d6c1b28361009a05440dc8643063a204c1cd8935059a284e51e8a2b147e260452142cd860a28cc50989f9145228b459083df05990e6e5208305146903660e58037099a07cc5c284c509a60d9c1ad8361009a206c1408203028e03643218c4f01420294093831d080611841cd825f06ed0e6e1b581d11436289417085510d160e6c3424a25944a244c16287c4944b0adc159880a9437286c15982c50f15286e3ab82b70ec927fe010864293fb124401b8b7b012230940e589f3899a206a4e5c50312ed26de20884190fe10e761cf83a3073a2c324d7c479093d262e51883051479260e40b826b0f4526062918946878b0e8c29183c484a3064412840af843202ba24bc4a10336125a49fc9b7127e12da1dac953076a313a4a3cb27130625d4207895a826304c45344943826604b44d7413993f604e44d9444d8fa21fc43e187e505e211a422648cd88d2229a465c28104fe0bda462c75105ed0fd63e187cd08321efa1c9c5790aea0e4a1cac3f507ee28ea01ec395007a0e423b3c43b0ecd17562af84650b0917262a88cba85a3175416841058862046406ac15101aa04120eec5c903b922fe19a89ac8c6718cc2f68682823b11b408e48b780ca08fa082c11902a2213c01a8104889b056c1ea844d05a10ac604b8658815302a415848ad857e3272450ccd5119d21f643e880a8e671ccc38f82bd0f6d1cce15d82c30e651dd615f87748b7716ec205472d8e5a) (ReplayFast.packedGroup 6 0x104021829c81c3115c2c68603079a139c24b8b8e80570adc01582c50f9100ae15b82210056122c0be854f163e125423f85f70cc61a5c198402b8aba050c070817d09160da401581b901e211640c084dd079201c42f58b4700420a0417c43318aae14245fa826f860a149a110c4d502fb15ac512855d091605f415b84c71262074414086230b92153c3428493094a088413783dd0ada1532110c78311a2087e0ad86828287122c2ab817d0ad60f145d082c5044210440a1417d81c2157424580f90f25038615b80e102fa106419840e18aba0384245821f068a036615b80d8843f0adc10f8331858a1f0a10fc2b70916087c1e280d90ad61064512826f92622e840e88549053a03744f8421f89161314070c2b701c205f42b582c507e905f60be821f17420b142ac84cd074d087e0be82b70aba122c28b8369076103860be82b70aba11f4245826f06620a04241850d0f0a237c41a88d306da056c10f80e08a1b03e420987a70ad6050a241c47d14e9005600a830f17d911f60be82b70aba08bc23f826f090505f60be856b144905f624582b702fa0b1428685170ad624c40e8829d01ba0fd415b8ba108fa1efa0bec2b70aba122c28685170ad621340be8a248a2f0a04240450d89160adc2ae84c7058a188c0e889310f89131e24583c585aa0b1414083c4876300341d8434581f20d12262c55d01f21d9a255c4ab0a960f92256c41102d5059e1e98bc2805710b40dc845901e200ac0c080bb029e0a040b3408989fa0222250c2e11435126623083bb0bd50da60f3862284df03e4137415f8552057a1a9c4ff0882133419a84dd079225dc1a985b106d10ff61fe88990826226a24acad318960cb419e81e2868b0cfc35e426f84de2b4c6258735068a078a0e2c1c50663014449b8331046512461fd822d0c6907165df80f700a102360e2808c891f1154481448385c20b743b7448185c20b543c0447f85c20b7c3b442f1886e0bc20b7c41902dd082e2af820a88db104c433410f879a043a038c46d00e102be01480ae83bf153c0ef447d8a8225f2137cad304dd08ce11980fa88f703fc30343b3926e0eca23cc2dd10c111de16e82df103d07d616e81f4889b0b5416e8886886b142444944218aea090220fc0f90db90c5621a831488130f5c234810887fb106420888a686270b6c18943f185ba1de219dc33b007e0fc21fcc43b07d610ec4f6804c87a30adc3e143c5856e1eea1e0c2e105be1d4a1d9c05106760cac0f14117822e204a07dc29d01f6078a0d3c2b70761068e0d381a308110ec616f82d5105d0ea616e82df0e7d0e9e15b87c6874b140c5d343a1809a25c21cfc0590b05061e05d8186873b04644f1439b97ea17f42c14205840a0964120438f812202941e84375936e0dd21c5c04d0f250e0e32b84e8869f0b743d741bf88620d3a049c093014606fa0bbc2dd098d05361e9846707062ff40bb80dd020e0532076c32b01d90dfe15f88aa86ef06bc3ae43758fc6104c3f2432f88b60fac1f4832f00990bee12082fb04850c5e170831686cf1ab41f5432781de070a178c1b913d5034e069816485a30b6c178878702b60b4434b432588422fe2191c58d079a115c250431581fe26a2189c15b062504c6284813086271a142498b72861311640dc818102ce054217dc03b03e50b362a886de85730244307411182220612158c27b047d07160e283fa836701ec0d942458482091405fc0bf04f503de02181f081af035c1d8404d809a03da155c04d05610aa602688c484e301344cf426f809a25aa128c04d0765046e026811a849b013428b4249809a15ea0afc04d02bd08b6026822c846701343a340ed809a03b20f1c04d0c85070e0268658832701343a84191809a166a0c7c04d03c5029e02680a6804b0134012417d83a224c20b8c0f1030105be19085190a8e152432584aa82d70e3c5ee4007800e1aba0b0c50300f60912098c597095a149a003c0070c9904463a48186821f13ec5a040cd87a627c204fc37f089502762838030813705f4520408d80f6140c123405385de3012026c04d056e0b1462886b6809b013436582b305761bb436b828105f5014607f8854809b3144026404f854a2ac2026c4d309b2027404d809f0a3e023413d8051009a013c37286b70a161b544e98ab6809f134c26c809b009e013415a82af0566167c359869f02a6055402980f10856070a04dc6e905661b22029c09d013e147c04d82fd011a09ec029804f019a1b9437086b70a161b5451b8ae907f22bb2066c05305de0acc36386bf0a1620cc2e88af8817308444e140b582fa28fa043c551197901c6216893c805f00bc35c404786de0afc005402f82de05c40b589e48017119446640078bb208ca002c005049230940b0883e800b00141548b80800b0d94017814913fa0334230849f06b601c408389d902520d9c1b080370396013400284d3099a13140f980f901e209fc14085e90406025c050818f0016001c02382a315e5002e023800b010e12041b78a1b05720b84226408785462a1a023c3fd028500164fe835b00e203340c98365005e04a41b3814906c2072c2c989b9040a195c14f80a10b02001c1d0800b07fa001408880b9016e16f4541810f14f9002e00580b90321002e1d08193008e05d4539813114b6299429180630929001e094826f04a2001c1878a92800f))))) (q (q (q (ReplayFast.packedGroup 6 0x66c3178005109d01e613f88fb04fe05ac06d84a909920e6c2b58583085a046426d8167079e24e40b68071020a01e40dd82ab037e029a0b5c27f02c60cec20881f90d460f4c2ad84c901b615ac2b7816b0cee16d403c8551038607f41a68329094a0c741b88be080f301e419b89ca83f3036c2b584a909b624e40fc433b8992036c254833b076a11ac0b6433b88aa10dc3b9833b0385036e13f856b082e132425480db0b0610a426485830862059c2b589730d4610642ab8161023204140d4859508c216ea0b3c1190ee625e40e140db82ce13442b580db08520df416081670a420a7c0b189730d460dfc1e9856f0cee19d433f861916b618fc60484671346121c242840110ae04ac05b85ef0785036e21d8b7703b605b40b384a90ee607442b5837302c625cc06d8be086e71a1c627851506e5059e13f88fb095215ac26d816707370d44218886882cf09fc1cd846b0a060f8c03d82c10ad6058c4b986a30ab6059c2b743e3858215ac0b189730d46156c2b786770c320f8c53a846713460e7414a8c890bb600c21cdc39b02da09fc21483b581e611743a6828907f10e6e1da84a104fe13b4281856b03a2058c4b986a30ab60f4c2b7839b00f62f0a1cdc39b109512861da846b88762dda214c56b0b6a25cc0b786a2876b09fc2b581d109521dcc0b1897301b60ed45f042ab85560d2c20343058a160c141fec30b05fe149c5aa8c70823710a4053846b023503b6076879486eb0dc4012436386e20ca4483435d86ba0d8a160c37505820ff215bc2b709160a04250802b09ea155c2a884810bee1a5c1628707073d179e0ad86a88bc3084436145db8c1617462828c4e85a30b443eb45bf8a0a305a250c54f091605b40e884a10aba2d3418f8321109203622a7c2b7125512862b584a0862f0b8416e877682db153c15f814f193a0c5c13f816d05ba0b8464d44ad8ab612b22d4c583082d05b60b6854f84fe0c5a0b6c16d0ee90c1628585a9060a1b9a0b6c31704fe0c5c14382c5057e16fc18b856b0a9e17dc34b84170caa1d540b6846117a205f40b145bf862e15ac2a78a750bee103434b82bf058a105c32a84110d4605b408c854108c2211c3d945bd85da1bda18bc56b09420c5a2b3c50b0acd0c5e162848b050215ac02c802b0b521414627831688a3128c320864708a2302a126c4f1014209321b4c26906d11076385872f13a21c8a0a6c561029906ce2b0841c8317117c0d9410985b604220bac18b02e916d63ba8744876b254c1da83728b071ed418183b18696070a196c1d71055091623089e6829f13342ce856b082e0914117814e848b16742b5841707620cb40a78245081a16742b586a3082210644b981b9096e213c1b2839287630cb44b283b08ab30a1c2ac432d848a0cf4196859d0992070a1d8c59d076215661d48a7484030804102414f829e167447d414f829e09142ac859d0ad615b40fc8163082625ca2b6c42706720e9a2acc14f06722f6a264c2c5121d053e2ce814f048a10440fcc39b14e9053e0a7859d048a153c1d884e509aa17dc53a840d0ada07e21d8c287048907e634b86510ad607e420b439d85ba1df21cdc28709c90dfe2ad855906fd07e62b58be103f20ba41cd8583058232b20fcc62f1a3a0a1c0fc8461111a132431082ed1245053e2ce856b082e0e744d684f3048a16742da835d0b7a0a2c08c83b1127e024c0a745bd873a16f4276c2c506e90e762ce856b082e26b4122835509e616742df84ed073916fe2de84118d4610440b145bd935a0c7c2ce86a313ba058a2dac361096d16ae2138119125d16a62a785570db5168e1b58c188b3f055c0a98197024d09162ce848a84030804122459d892a09fc2ce89ad0055167613f859b0b3a0cb4119459d84fe0a042b58317117e00aa2cdc8e500550c5e2cd82c5143628942ae884d062e153c02c85570db6141406c802b056e1ef43cc832112ce0dac277459b858a00ac18b85998aae153c02c89610db5164e190859281bf105406f459386d6259a262c08f124d05fe032808b02fd04462c08111007613122c8c55b0b3109e613c8982871f13345c242b180ca022c04b82b081970e3c065458d8e3e0efc38845819326242a2bfc2b3122d15ee16a82e10eb115360ea840a8a8f0a0c1034541864232f21a1c4ff03c60d0c25b419f833e2e2c0c145238ac2157c4b145198aa2176a28bc96f12aa103c4bf450d85c20b543c6424d849a13a2261c4a3098513b623583b089cf2b6c1ef8a0283bb07742ce412d825a04dc09789fa825b28040968a1889bf196c64744c5898a0442027c23d061e013a263ca19054a29da09cc94302711316040808f05f108c64968230892f0a14088448385be0b843b642419186090221ec43d07d615dc2b8447f8946102a09fcafb1596137c5824133827e28fc09989d6827f04d409f89b288fb11f409d812f136511f650c81331379102e2a88cfe881329ec547852315110fd60f183e986e22ea21eec5510aa6253a1e2c32112cd03ee07d81e503c5051616c85e70d8102f620581450805010602080bc8763311c27643a787d215e425b436983aa216a198cb8710a5083e2d1820e84ab09541088213139d09564e4821b1565093e12782a5054228fa127cc0d1575012e25f804a8443093c12a8253159905f616d840882871a041124043843608641098a9c8083) (ReplayFast.packedGroup 6 0x225a080c03d001e019c0808103850e2222039c073119d0406007803d00ce22ec3bf81af093a154417685f480cf012404682bb00ce003c01e87ef001e00f466a89730aa20e040d8881107361aaa06dc2bb0b7a1f62033c067011a003c01e82dd12e6036c5b286ab01e6117466a855103a21a34318846316fe05640c081a902c22dac1df85b480cf0404143800f007a340c66b80668203003c01e8cd519ae0124039c55112e6163c1d285f70b6a198c34784490a0a313c5f040678aa21a34318866d0c9201cc0eb8ac500b6152c072894b00ce2482039c8030fde179c3ec4049801e00f403988cf0f7220b413481d5009103b60ea85510f4a19b45a685d7005901ce007803d075609e466a8049807a003c43789730aa224c43d28bed17c2198c1df85270b7e16d2016c6630ba609a427c852b046e00b403985a50092087204cc9ab07110236007841681171344464406788ca0422032c3fb0c6a0c7c1b5862c805f0dac59c401786660fec29783bb0409003e13f84d9011a12a447e82b1001e15c42ba84d30202070a007c44504fe01b407684a9011a23f4045800f16f60254032801b00ce026408181c102fe0dc40178219002d0266076808d013202542548121130a11d40984121811a03b4254808b0132025c04a812108e204c42678c4d069104c647e8097011601a403282b10e6609ec1bf86b105ea09a418c8447155503b604686b5057a1a82046c06d0119029e179895f09c1023613f84d909a6023405388b505761ff2053c0a70f5e05dc45c40a785760e04400408d814e03b422284d909a615c42ba8131041602341ed855109520724463826d036222ac0b5816702c20a1c4488885077e138a0e4c0a701da111426c84d30ae215d40e48130844f0c84191420b811a07241ed84a902ee082c0b5816702c20a1c44a844d066d082e2a8828f0363103c0d841c9857602361ed8551095207243d9880f05ba17dc19182270cc60c7c190816b02ce02343ee41c98aa207243db833b0a160ff42fb41c987b612a416e833707021f7c0e487f702d6059c0b041c985ba157c1e98a70826303b4269855102620aec0e4889f0b0622ac233856103b2076c1f841d989a62e6417682871109072609884d903b205dc0e441d981da136409882bb0b0607642338177115d076622285710aee082c0ec84d901920e720ecc551072e32f2098c0ed09a613642a881310f6e1eac3d9833b0b060cb42fb413181da134c26c85510262160c3f683670fd104c607684450ae215d426984d9014e15441a68373101e076423382dd0cda114c0988505189e20321b9c4d909a60d3416e856509b21544233832906e60a1c3eb437385ba1d2a1a6c5510fea0d9c3fb428f857622ba0e4c2bb114503b613f84d90e660eb4076817709a60d320d8c1c905fe304a0bbc55f0a1611443328527042a1782076c4d301da0eb43d583730e16106c0d884d90e6605dc2af850b051d0eb615d84d90e660e042698176870315441b3c2dd03f10d36161872e865b0b743d687b306160bfc233840483b3157c2b087f482ef1c6c15e87b2814f029c22285710aea134c26c81d904fe040608081770f4a198c498840b09460d3415d8031065a231a1a6c80d065a203a113c7fd0fea089c3f441d989b2134c13f81c383860a1c1d441c38f4a198c34b81c3057620ac19d882683871e840e1879e82ef11e4410864f02ed04062a881d5020207641a6432d8e0e0e02080c101065a1e82080c1d503b21eda053c0a704fe134c2a8810106fe0b0c15d82df16961072080c47902020af423f87b2820311fc38d40ed887215c42bb827f05120a2c1b383eb01da04021bfc2c305761c8a1b9c37305860aec39543738e2e0af43d7437185860aec38240a789b209fc0538733057a0b0c13f87970aa2134c1a6c7b30a1624921a4c5ad0559010e1a4804281731c4419087128087010c05c89c0869308541068219138d029e053870903ae1c8a16bc4f70692208c16b43498bbe17140b9806b0cb90cee331869703850cde2a88540865f15842348452865315441c243278aa232f446483238aa22d3434582970c822d8c255429585c60a54435886310b221c42858c10860b15442a0889685e30a1c145852f06e20c9c0c5426f8a161bc2123c6390d2e2fa2113c40f039108161b583e684030f4c59a41f98abe142c336843f0db5070e28581c2839315842338539199d070e1378c70837f22ec458876b1111047665e88c881b7089c5a6403d807a09fc26440a783b224ea03cc1d90b860d1c02d407183b2016e2a885a6807b09fc47d827f00f206fc06d81c300b6182c216811d08ae1a8c2a881c909f60f34301832307aa11840dd8b3906d600f202dc11d038606fc216811903720eb44278151006a0f2402d82ab00e2029a0e4c1bf057e0b143db83050736066a0e1c56b12e601e40df80db0d4610640e1411d895201e40df80db023207bc214816d085a06e41d6884f02a200d4155805b023a029a06dc69516ca27bc06d816c837f09fc0df841100f2070e162847914e906fe0df843b05120cba0dfc27f037e15ac0b185b5095a1a8a0c3c455037203cc0c382f0837f09fc03c84a903de076c0b6416791fa059a0cdc2bf058a1eca0c8c62f051208120b5c431020a059c15c809306920804123862f0332064206dcbd10f6a0edc21385ab0392)) (q (ReplayFast.packedGroup 6 0x116411781b90d4610441e98bd70ade037433a815702a22d6c05d81070b9a126c200403d805e019c016860b007a104453a403d800e22b4220833917f100c6033802d088200bc0848007115a0f241a9803d099a1834208819b08c231aa017c03100b600b4017842b10de105c49c842d023209c40dc8b6504f222840a886fd0a8a0f5406e868d0c3e0f9418f84b70cce0e4a017c03100b600b403380fd10de1aec01781870dfa151426680fd12720f4c234832f167214142d18986805f00b403380fd0062016c35d886f01061bf42a283d3079217ac26e8461005d020e22c80f3067e217a033c0e5005900c602d84cd00b6135402d802d01ca00c408c8103085a03f413b82791142019c04180d4806300b402d80e501fa047426a894501ce182c13b8279114200c41dd83530b6a030403780cc8063039c13c82770886251430583530b6a01bc220849f006211844f4898f0a71047602d802d01ca03f426a827704f222841a9808381ce06a44a2860b010616d4037898f0bee1a3442d85c502e60a5c19d88c881cb01b420b405b805a001c39680fd10f900b6016805b082e001c45680db12e6058c209855881b710c40338271029d00b602d800710fa135402d802d082e001c43e81030dfa019c2da886f12e609e40d688a080cf0cd427f843104e212da016c05b000e21f426a805b01b6001c43e829f099a151437e8417025221bc4b98067005a06c445840db80b6039c450827704f2001c43e886f12e6105c117843b007a25142da803100de0efc066c98f17d900c62d88083006100f621d886c805b110c06d868d0d0a1894594802d1312256c4ba89470402119c44984bb07fd00b63368597005a216401e896e805b0e1443589550a2e074c1e980cd01ca00b2033c8170ff2204403387b8821f0e142fb8947048d042615f8c74820715b4213827081db16cc09540e7936220b206dc2e3052a214202dc00701b6016c26b80e189b2023206dc00709ae08d202dc4d7000e016c007800703ea01cc15d84d30bee0cec45e4073800e036a02dc05b000e036c03982bb09a6160c45e80710a1619f45aa88f281b71ec42aa836709a62012046cc931181022e61988f280d7119c035407998ca2272039c79d104901c645482bb0fe501ae2428bff1965019e2aa838480b7135c003872c805b17dc2b9861b0bb200b2024c5550f6100f613482e4801f154c2aa889c800f09fc007803d0d9a001a018c08502ad001e003808d001e00f414f804900b624e4467806b00ce1dc4445803105aa040a018c551169a022c33681d10062165c4ac406b8f7224e4467817702d204a4416886f01d9016e007803d0092001c66b805b0f720234035882d00e22294084844109a223242af84a30c06118427e8551059a102c5cc831f03a20ba40c880e080e315445ed831f09a20472035c1d509a211fc464405b801e00f4024877f0f7202342a888cf02ee23241cd88b102fa040a024c00f007a001c024808d00b6076c2a280670b6a0b741134067888211640dc807b182a0f240c180e70c1a068414382f880b7003c01e8007011a24e422084a903de21bc1d589b104ee09e4554805b0a8a01c41ef85c280b70dec0c34049811a001c024803d001e340c66b80730a8a089c2da84570a06016c66a8341035203942a883230ae60c7c2e3806680b70f24072800f007a1544191805b0ae60c7c0eb85c712ee01ac1c08173102206a4183839b093e1aac230896880e7001c22a808d088200f40078cd713de1aac039805b068e2d32039c00f007a154468181d7050e05f43ec4049807a003c003808d088226c46818cd70092115403c406782e601ac08740498a8a03940384007850e01cc0078067000e023401e888905aa04c45b2804917c2022e49885c903a205844454049801e00f40338073011a04c45b288a511120b54003804901b60c140454131807a003c033888905aa06fc3d2869680e70a1c01e800f12e6019c444877f00e603bc45241099116134419340ef8bce056c3194073807a003c4b980670b5222241768cd70aa20422033c007011a019c0398287001e2f8401e82dd01de1aac5b28545044e24c42da810183a20582077c03d001e0b744b985510ac20aec3ec82ed186101ce1438067001e001c024808d007a0b740398b6501b616d4113854481b701ec22f80db0c0209340cf40db89fa18bc144828b05e20e0c0c5819d01de08b2039c00f12e6012401e85510d56158415d81010d2e1ca440884a307ae07f2033c287001e25cc01e8d0319ae012400384fd0aa2019c5f089310ae6074414b85c70a2232fa033c03d001e0124003806719ae13f4039406792e6340c66b855103ae0a5c3ec81af05da0b5c13285f4800f003c024803d01b61ee441681d510de019c003800d0816128c39488c8800f0754133888905da001c01884f10f4a102c090c6970ded042663688b081b70a1c007803d1362036c6878be082031dac3ec40db801e012401e886f09e200f400783ab00e71e94205869701b5019e45d85510efe26ac498868d081600c4318854b094623240ce836b18750126046800f007a012403388cf1176040403988a5007a003c3dc808d0aa205dc0d888c9073622c2039c00f007a22ec4678b65021222c401e800f119e22ec24e852b0cd618fc039830d08c61222039c03d001e01ca084c3bf06f6) (q (ReplayFast.packedGroup 6 0x2b7c4eb8b05016200ec0f28c4f03c600ac40a8021027e143c124831b15de000c57a403b827a09cc098828100b201fc2f48adf13722b2c071822913ea00ec1c7402980522b2c0e38adf0cf6077402b407f84e60384311813d02620a0402c815b0cf6073c101809101c608fc5c9807f0539038e07187a2827b04f4139814d02b70a0c5d1414d827a09cc0988281029a26e40b18219042a056a0a6c13d04e604c4140814d02b608540b184d102c9058e0708273155a058c29f859d1449059609e827302620a0441f800504c2275c29f802b163e313c134872482c7188c55682b70a7d056e1398131050203844e78adf000a14fc311859d056e28920a6c13d04e604c4140821b126a2b7a05fc9cd04b2133c05f857104ee15d42e5413d89a6210209bc4d3137104c614082f68207085c4ae81028257001c47682b30fc9049600382b31031048628585091019047615d800705661c9a053c4a500f623ac1dd80a682370b5419080ca81b3001c06c411982c2079c26b80fe816b02d440840df8aa20da205ac0070afd01960038a24802f20243fd87f3002e10d444985d1100d005e34e863f0d3219e440487f30ac21fec0328761002e2f1c40540658d3a18fc34b85c108ce0b8406f8791035e1c6420784890fce0eec1df87db0a061d9c199845b01ba346a00bc8090ff61fcc23380170fb62c4c20a840f0e32076c3f340178ff61fcc00b87e7081e046405a88090796019208cc4670232185c59485d11125005e1bd8719082a005a08cc3d3081e302435380dd063e305429781a906d618da05ac467100e310c21a87e70d2e1a741e9840f0c3218fc671407180e202d2007c551001d026604c89ab0efd044e06e81a91299043e28585631652185463882a10985041e07c843c820b079c2ce41038e4e0acc3854101800e122a07fc00704e503ce3d682af0f81039e17687d8811f023c072c12901c3001c2be408f835204a4003813d026e023c5bd8035025a0384503408f825e001c094808f018a0394070823c81cb04a4003812f027a04dc51f865f140d038621781250246023c29e40db800e0ada06acab904262752066c1011261026e2df809a81971e9409085188183030447b845d01fe0fbc18f8315177e08ac0e8890118360dbc4998512818302ec1b683d5094a154416a83e081770a0446d409b85ce022a046c1d50f9901e61a880d080e7232c0e681f280d702840354071872a026a035c08f04f5011e11d82768063113c0508030807b15442a987e68063031c13d402f89fe2cba016c3af0a3d002e1dc8672800f09fc0058007005a135c26486cc805b1b4c15d86c4802b1174481400b84fe001c005801501fa00f4220802d037213340178119054e213a017c00b002a03f4003803d005a08bc04185611272019c37e81b900e601e40188287005d00c62858411070e12644d1402d802a002c220802d000e03f401e8501099a011c08c806b064a00c425b810503d206d40dd82ab023501ae280833d066a01aa023c04700e101e6285826f048a114a038c00b002a03f45ed807100ce01cc14386fd09ca07e2038c00b002a03f400384d50079011e016800b002a03f40238007007a0cf4280806b896a0902023c00b002a03f4041800b002a03f4003803d088221b402d83d309aa13741b5846900ce01cc65986970c56112a01ec8ad10f90056072800b801601c408c802d008e14042188015096e07a401e401588620d54434400b80161334023400b80e2011c00584d7045e13544b9808300e602ec033801500d60ba402384d700e2002c117805b0176020c4b9802d04be053200ac02d008e023401880c109ae25cc038800b045e135403386fd017601cc280896503d2033442e82ad022601e42da80cb077e005417f8afc80f300941f484910a5e2f841dd8078819b011c016800b09ae25cc038822f09aa019c05d8073010630dc035408d808e135c4b98071001608bc26a806701760232060c04709ae25cc038800b045e135403380bb00e6020c016835d00d716d41df806a80f30dac28384a709c101c620b84d7008f002c016800700e222b411a872d10fa1b8c21984d301c215d402381670abe142c0b0819101820ba41df838c80e3001c03888ad09a621f2038c00b005a001c45682350e5a01c4023887d01c2142c33e84670d2e1a6c34e86190b2e18fc34780c106f601e42078ce1181103063ed82bb111d011e40282bb1179002e00584d5008d020e0b186ba808f002c266804680b71a8c2a2404780b600b40058501008e0464218828b10d2160c1ad893f02a5011e00584d7010602ec0234015877e005205dc9730582250435d40478016135c03980670a16020c02389a30dfa25cc35d8cd7021d023626b8073066a16d41df838700d61aea041c05b0016135c0338973087621b42da83bf00e6011c2218b5680e7066c38040678212228202dc41709ae002a01ec3b1080d00c628081e1096d002e003800b115a136443e400b805a001c00588ad0e5a21f4371857718aa15d4269816a8017001c456800b000e21f2005c007011a0a2c143800708de08d40b280310aaa1ddc005888302b62662018c00700e6134c03883170a4611941c282bb03b100be16a82dd111100b6003802f00ce00b406d88ac805b00b4003802f09aa22b2016c02f02c6156c00388ad00ce00b42208031007a) (ReplayFast.packedGroup 6 0xb54140870e80070b74001405f89ae038202bc52100ae1c54040805f0e2d0206290837d0b1a1d7c29080570e2a0c7c03fc5690aee298a02fc58b0c75015e02983d708d227dc65986970c8a18ac04f86a480a7004c02f87b68027001c3e5807f000e1f2c02e881700ae200422280130fee014c3f683b305020b443b1405385de014c5fe811310c901fe15a871e80fb001c5904075800e14da039c0070a9d019e0038a1a80c7001c37940618212233a027c307009d017e0038cae80af017c38f82b500ad017e07e881700bb001c58f4057800e1f2a009c4d709b220242a8829f00260ad438f84d3020e203c3f680570fbe150416a82810fad015e26c84d3101e10ac40082ef00ae1a5c2ea4057853e136400982b50e3e041c3f684d71012255c3d080570df61d8a02bca630aee0a04078807b092d01564b9805509a622d202ac97309b222e40038877021a1a6432384d71166159c3d7405180a2001c3e182af0f5d014600382b3057621da01cc067052600e440b404b8b220a8c3494047800e234c15987d0808b0274467403f894a146201dc5250de219942a1899c80730acc01840338a12117c28180a68063001c0728743110200c44898281000e236c24a883b0dde14fc17b8033068a23dc2a9803907d20b3c48d4039850a063c1a14033800e1f3424a883b04ce23a401988f7038a21343c581d11a1601bc4c8885a8067001c24a883b05b2154c167868512362ca427984e90a0a308426680b48063001c44080e50e8600c441d80bb000e00cc3c582db0aa200de3428493043d00d619080268067001c0788281050a00cc0c580070502236c31181d111d2030448d853f05aa046c06588f7063e0142019c50309ee23a4060891a8063001c3e6822300662474294891b006a1e2c0e2828111ee236c16c8030806b14a448d855101be026c4744033800e023414088db05b224c4205891b09461ca405a4031811a15440458b4d0a0a0c8460b88e8805f001c16187be8053001c16187bc804f15445a6868d059a074430f8a58801315ac0704005917e053a001c11d0e15000614080050006002402c8abb005e275c01485cf000204cc56f8031004d00a6140800900b2001401789d700062a2c09d802701e2038438686090052093a017c28100120164002800302920174545824f011e1c340788027800a000c140800900b22aec01389d700ba28fc0698a6d0b722b2a013c00500060a0400480591576009c56f80010c11009e140800900b20374002800304ca009c0d485cf1766093c51f8a6d09021d5c5c48311169e17c42d085c1015205ca013c055000a000c140800900b22aec1498a8b0066009c017856b0aba286c0aa8bb9095d009e4fa806b04ee2fdc11184af004d00be004828100b20014149800315762a2c01989f5015216842f2802f049e0b22017cbb904ea00ba019c239078e2ab4111820f015d0006058824b0b9e2ecc51f800114d900c6078817b01c200cc018858b0ae100ce2998bee8053197c13a806a80130014001802905020014001800902920174062803516f603c40198abb151628fc1068189155a08e41ad83610a5a2b2c4fa8af515de2c1411080630156012a019c0c5058a000c29f830709a629e4337835b0a5a2a5425f8a9a80130b0c1408005000600cc183873701d200dc2e780f1060e00dc0ca80390076272410c8009153d00ee1068213138a0026004853b0572011c2394039860e00dc063803b041a084c4e289bb047214b401c89a680770c1c01b80c705660b0c56189c914c2288c059804500c206345c485b70a5a07fc5634039831a018415982c304a6084c4f089b513b60e8c06780ad0b5d00de53c8213137d00ce55d821313ad00be0028a1b0a7e12ba014c25502921822002c1310009004609085fc801b134c38d400581fe1364006800501fe2c5c174800309a619c400880130046142c6388a9b0d36165c187852680471ecc15787c68023004415d80230a1603fc15984d310f5008e65784b2802732bc3db40118022096c4d24011958e0844576400d81fe135c002800d03320bf412d801101fe01cc048400d800a0f640cc82fd04b600445bd8263012e03fc17b800d09ae07bc11285b1010206e401782a8802300cc01b823f044a003602b82bb0249001607f82f700060014131825b04aa004c29b8029004600e4008859f0ae210ac2ba82b9007613a4006403b80ea090a01cc00504b600e400980ff0122135c0f9403985ee001412d800304aa004c0148537012e098c1ec81ed00ae089403e80810372057c017c6f90019008e07f8023005e07b40a18056805f00bc0f9823f17260b4a017c501048605e416982b90b1600ba014c00504b6004c07f85710aea00a426b82fa805303fc00280a10006096c12a8537191e15c42ba826302ae008c274842b00260bdc1ec81ed001a015c02f8224804700fc01c823f00fd004e011801d00260aa2002c2fd0a3606640aa81028007000c00284d30411001600180bf027a001401d829305020164556867b01221e6415a86090e1200a431189d70ea6073c2d8814904061b440508bb48077001400180bf027a00ec33d8057012310842b8403b827a0164146803a80ff089402bc797055e1e6201dc00309a6081a002c137000704f413980e102620a04094805900fe20fc0e589b90bd2001404b82610972)))) (q (q (ReplayFast.packedGroup 6 0x3fa002c007000a00cc211807901f2005600480fe800b002426d8009015200cc06e8423003601a4003804d067200540428099000a15542ee829903a20e9a002c09900aa0184015808d00ea001400f826900762fb40228331131900ce00480e1084600241f687a70dba001c1aa84db0806045c02c8474801300cc0044059814a1e3c00540338c7600cc2bb8ab5065601fc3a7828d0741010e3d882af0f8900ce2bb8ab50116006c26b807f03de136413b80c90c16001c269884106aa0d8402180bd0066014c02c84610d0a2ca42c38b6f0a161f1a03fc425000e01fa045c425000e041c004807f81a20d5403f4089811602d4056845d01061bf40448007012e02ca02ac0b100a90226041845f0b69020e22f80ab08ba02d4045808305da02da041c08b016a02b422e845f0112020c2a980b304fe025a05bc0b30aa6016a059c68516522e642a480b281171164232808a816b0b54057c0ad015d02ce2bc8b3b1672161c2828837004100960068024816302c40304095801a0252026c4d7009902c61df851c815f003404040ad850203fa055c00d00f9022e006808a80b7003400e4021801a0082002c00500b5007e002801e808b00140224039800a00e2018c005006102a600280b4814f00140734099800a026204fc0050a19027600284828137001413c4097800a14fa04ac005059102460028764811b0014440408b800a200a044c005123d021e00288da810700144904081800a1f6203ec0050fc101de00287f880eb00144164073800a1e8a015c0050f71009600287cc8043001440a401d8fde00162b580ff000a01cc003802b003a15ac032800d07820a042cc400580e6001c015801d0ad6019400288e501c2003411780d9020208cc0788281004a00845d8836b02222d7c22c83d080e700742b58065020a03fa00ec56b000e038400e82b70882040414080f1061101be0068929000501a662180e10ece03e407f405f801a016202ec00d00e9016e44081fb0f71015e00687f4806b0ee45a2402983c6009e0f28c22801b0acc15d800d058a00c2012c59d03d6001c2cd83f5005500360038027001a009c02b800709b200d400384d9004e00a426b891109a6245402b810701fa009441c83dd0946157c02d88ff0dd601743c480cd01f60d8c48c405d80ae1364013800701fa242408388f5050203bc46c405b800e041c47a83d31212103c0fe82468053015c014810709ae009c00384d309b2244448a88e711ea0cdc01ac2d505022362014c027000e003626c800c804f015c0038035004e00a439c810709a62374471855302ee142c4708925092a20c2013c4d7000e015c02e810709a6016c013890d00be07e2013c05d09a6001c0bb826d00ae041c478805b088a03f42b889050aea15dc02f802713be2fb418f862907760e441b58ca8806b135c01a805d89a60174003817705861cea02ec00705861cf201ac00700ae135c08384d300b6017c2fb805d03f200d4486405f80ae0a0426982d5000e23540bb88d680bb001c19d88f080b715442a988ee80af0aec00381011102134c43d84d910fe05dc26b8878809b0ce4025c84901c101062a98572804b0b7c02b401f912e1dfc037882c803b040401280070aae15ac01582b701c2007c140862301b20bdc142804b081a01f420c861d003a013434b858508c23454201854711f20d2c02080fb0ef603543cd404d8ad6038400382b70c46074432284b08097009406c855710e600762b58007056e0a0c142802b063e0c8403984f5003a0f2c13e4025800e0adc2b581db01c1007e2ab8025044615ac00380e1056e04a45b281c512e6020c2338413179a007c34986770cea19fc12b862b16b618fc5f5846d07ae2dfc42b80b70802012c0ba4025800e009402e856b056e088c25480e10aae01345d0805b0502188c078827701b20bdc30e80f704d6139a02dc56b12e6268402d404d8ad6163c15b822305c601341d4835908ee05bc1de881c804b088c26880250202013614081a6804b15ac070802b09e20adc3d28697004a0a0431181d1005615ac425840b0c3a1bda012c56b12e6016c0cd841907e5007622f84f512920e6403b80688037007400d80e0803b007400d8423000e298c2bb822b06aa034200ec01b156a15dc53180e08037006c55a85770c76212407f401b86560c0c012801d03c62d9434a801b060609042ba863b01fd0096040832b000e009436e838b083e03ac4218290804b2d9434a801b02da02041958339004a0b1c1d088430db213943718088804b006c1818b650d2a021a00dc0070102006c195830308460734012804d022a017c0a9401b8846007400d80951086051c497841f052102263ff88b701121bd438186ff04ca06b2043c57904810206211835503460cac181800705ee064c04b82fc80d301a41ba405f86ae0d7c203405789461532024c10f13bd00ce2a88048801b0b0c159874080130c042bb863a800701d4004871700be1c6400187a50d2e11945fd827f0e19002604580530012003402f871901021c745c1803303ee1c22004c00d010213d429a8008801b022c029805f0e321c44004808700ae0032043c00300be1c6405c80870019022e26c80088103022c0408720811709fc38685630006017c38c84d909a6014c38d89df0a160a04594839e8103017c06d87188013002439040038006) (q (ReplayFast.packedGroup 5 0xc4010800b0f8500a62858a268017002401087f10006041c09583d30ac6009c4ca8a210056118401a8b450ca6289c00584bd0ff9005600a8009001a00c40018107004e008414981a9006e0a94014840d02a2037407884d909a6004c01c87fd0a16013c12e8abe805300a4004403980722ff41bb4039835e1d6a01bc00d0f821f0c04a87bf0bc603b45fe40158042003401380150072002400a8029801a00c40018445049d00560048015001a00c40018107004e008400b84c70012008400680310006041c00b82a5004e024c15c8b4510520fdc26c84d30026147c02b850b157d005e3e087c3081e1efa00ac009001a00c40018027004203c431181d1006e10342b8897902a2054c1b084d709a615dc2c481b706b6004c0f88231002e00a418e801500e2211402b4037804200340138037007300cc3e140378042009c00682a508de007455e4031801a009c010812900de00c40978135056a00ce60187c0806304a40138031011e28640a480c3053900c6013802102520034099847d0a621234015c01d1481009e003828100bd009609c80c3025900860368008803f0a14091401d88d211943f8401b89ae002600d800901fd006e00d80fe80130ecc004401b801a0a0404080a70012001403b810b0121005612880a116d9002600f803900c6016c0048067015a154c1708015000e00340188097010221d400d85050156214c62784ef00ca164c03940158012019c02d80ad0042154c2848009013e17dc34b8cdd006e0052004c007001202ba00dc5630db6141428480268013009407f802b05aa0b2c17b8097003e02ac019800d01c2188c00e81d103ce0194190801b09ee0022019c2d5011200ca015c2d5059603fc17b8097003e02240158033813609dc4cd84c10bea056407081a902e100ae16a8089023201ec0ef84c102b2058414d8184804f305c010401f81fe0a4c00680e1006200742b182ef0aa6007c03982df004e01f402085ed0db61414015806700660a0404040338aa60bac01084f109d6214c1b583c500c900ae0398083015a188c07880810b0205640a24027801a007c039801d0aa60a4c01880e1004e02b404084d50c4607c40a281590e61009e006801d0aa60a4c0188067062602b4040401f801a00742a9829300620bbc07080ad09fa1354040806505aa006c00f831300cd007e22f807b01e206140ac84c08037009c2a9856300fa0c8436d850509d200240e88623048100560038086801300fc0104005800a135400484d1000900260048015084611ec00d809d0012005403280a909460b34004831f009500160048005091e136c0028033084600240038079083e) (ReplayFast.packedGroup 4 0x203434b85bc80230024013800d00160004001843304ea014c26b829d03a20014140803d108a1f4c3e282d500310006004828105ee002c002800d004e0084094801100de106c00081ab037a10bc54540018012002c2178009004204a4037800b000a004420d828105ee009c0008571053a15dc06b802480230ad4017400b8262002400680270042002c00a801709b2004c222801109ae007405080a3034a065c035851f023e10243e187fb0ffa0c34024401d80160a14093401186ca002400a84d9002e1114005801f0d120284016815701ea008426284df001a0a040a3802703c61be4008801d160d007e0048015088a002c0a082850b3d005e2698008802b007c005c0090016134c2a3400b801200340188003004e005401b8009001606a400a800d0062000c08380270042103400b815101ba03c426c84d3002600e43fe850b009e0974521400b8012008400680310006041c013800b0052005c01940298012009c018800d0006041c00a802900561f8c01a8037888a28fa01ac02713f610341ef815306c228e2015c009004e00c40068003020e00540058281132a21943e782d5036500a6004800b002a009c50c800d0062000c083802101e2052c04982b900022d1400b8a410012119c26c84d30026147c0148056801700540138a19001a))) (q (ReplayFast.packedGroup 3 0x2e00682af05ba002a00ec00d0085006628585270cc619843d28b2902ba0d3a004c4d90011005613a8008802711140044011801a001c079400b83f21f1a001c42b00110006003800900420034005800505020004001843304ea014c008812b008e154c16a80130ff6132c0fc87fc80270024010800d00220a0402382d500161f0c0008003086609d4029804909a61ff2008c009001a002c0008003086609d4140802709ae134c00880f1000a003401e80530af607e4002803d0f8e158c61840118012002c00680010006134c26b843304ea014c37185750502009c14e81d1002220143e387d50ac60b541bc87a50816) (q (ReplayFast.packedGroup 1 0x6c00e802100a2224c34d85970a4e00141858328800b00340114003800e00540018001002e006c0068053000a003c006801d00161ecc00c830b03f1) (ReplayFast.packedGroup 0 0x1800100260172001c0070012000400b80050006004400680530a16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19420 : (runProg 6 (evenMask 217) (s19420,get4 s19420 0) p19420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h45 h46 h54 h63 h64 h84 h85 h89 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19420 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5175 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,Z7073,Z954,Z954⟩,Z2212,Z3642⟩,⟨⟨Z296,Z5325,Z296,Z296⟩,⟨(R u121 (R u89 Z1268 89) 121),Z7439,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,Z2463,Z3866⟩,⟨⟨Z487,Z5479,Z487,Z487⟩,⟨(R u32 Z1608 32),Z7790,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u126 Z2816 126),Z4713⟩,⟨⟨(R Z701 u94 94),Z5848,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1937,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4952⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5199,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z7218,Z1044,Z1044⟩,Z2269,Z3716⟩,⟨⟨(R u71 Z330 71),Z5378,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1346 28),(R Z7506 u85 85),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2506,(R Z3980 u84 84)⟩,⟨⟨Z541,Z5549,Z541,Z541⟩,Z1729,Z2878,(R Z4766 u84 84)⟩,⟨⟨(R u71 Z746 71),Z6713,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1986 7),Z3355,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5263,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1124 u85 85) u94 94),Z7262,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,(R u100 Z2286 100),Z3763⟩,⟨⟨(R u71 Z364 71),Z5405,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1409 28),Z7615,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2634 u52 52),(R Z4162 u84 84)⟩,⟨⟨Z573,Z5758,Z573,Z573⟩,Z1756,(R u57 Z2933 57),Z4810⟩,⟨⟨(R Z809 u96 96),Z6793,(R Z809 u96 96),(R Z809 u96 96)⟩,Z2046,Z3452,(R Z5093 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5295,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z7328,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2401,Z3826⟩,⟨⟨Z453,Z5458,Z453,Z453⟩,⟨(R u62 (R u32 Z1516 32) 62),Z7702,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R (R Z2740 u54 54) u61 61),Z4334⟩,⟨⟨Z646,Z5800,Z646,Z646⟩,(R u116 (R u100 Z1860 100) 116),(R u63 (R u57 Z3030 57) 63),(R Z4915 u84 84)⟩,⟨⟨Z897,Z6880,Z897,Z897⟩,(R Z2157 u46 46),Z3570,(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5180 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),Z7144,(R Z968 u84 84),(R Z968 u84 84)⟩,(R Z2240 u123 123),Z3651⟩,⟨⟨(R u7 Z317 7),Z5338,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u89 Z1276 89) 121),Z7456,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,(R (R Z2478 u46 46) u64 64),Z3875⟩,⟨⟨Z503,Z5491,Z503,Z503⟩,⟨(R u32 Z1614 32),Z7802,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u63 Z2827 63),(R Z4751 u84 84)⟩,⟨⟨(R u7 Z710 7),Z5866,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1952,(R u126 Z3301 126),Z4963⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5204,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R Z7227 u85 85),Z1079,Z1079⟩,(R u100 Z2273 100),Z3733⟩,⟨⟨(R u7 Z335 7),Z5384,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u89 Z1378 89),Z7518,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2560,Z4068⟩,⟨⟨Z546,Z5718,Z546,Z546⟩,(R u100 Z1739 100),(R (R Z2902 u54 54) u64 64),Z4790⟩,⟨⟨Z758,Z6731,Z758,Z758⟩,(R u7 Z1997 7),Z3382,(R Z5077 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5270,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z7283,Z1129,Z1129⟩,(R u45 Z2313 45),Z3780⟩,⟨⟨(R u71 Z369 71),Z5410,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1418 28),(R Z7639 u85 85),(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R u116 Z2693 116),(R Z4178 u84 84)⟩,⟨⟨Z583,Z5771,Z583,Z583⟩,(R Z1788 u36 36),(R u57 Z2940 57),Z4865⟩,⟨⟨(R u1 Z823 1),Z6814,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u100 Z2067 100),Z3489,(R Z5098 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5301,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1195,Z7349,Z1195,Z1195⟩,(R u63 (R u45 Z2413 45) 63),Z3830⟩,⟨⟨Z469,Z5462,Z469,Z469⟩,⟨Z1553,Z7717,Z1553,Z1553⟩,(R (R (R Z2767 u85 85) u113 113) u125 125),Z4358⟩,⟨⟨Z652,Z5805,Z652,Z652⟩,(R u100 Z1866 100),(R u57 Z3034 57),Z4922⟩,⟨⟨Z909,Z6935,Z909,Z909⟩,(R (R Z2183 u105 105) u122 122),Z3591,(R Z5152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5185 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z975 28),Z7169,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2245,Z3691⟩,⟨⟨(R u71 Z321 71),Z5368,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u89 Z1282 89),Z7463,(R u89 Z1282 89),(R u89 Z1282 89)⟩,Z2495,Z3879⟩,⟨⟨Z518,Z5496,Z518,Z518⟩,⟨(R (R u32 Z1630 32) u64 64),Z7826,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u63 Z2840 63),(R Z4757 u84 84)⟩,⟨⟨(R u7 Z722 7),Z6065,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1971,Z3326,Z5025⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5211,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z7243,Z1088,Z1088⟩,(R u100 Z2277 100),Z3739⟩,⟨⟨(R u7 Z340 7),Z5388,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1398 28),Z7579,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2586 u52 52) u54 54),Z4116⟩,⟨⟨Z553,Z5736,Z553,Z553⟩,Z1746,(R u116 Z2916 116),Z4795⟩,⟨⟨(R u32 Z777 32),Z6749,(R u32 Z777 32),(R u32 Z777 32)⟩,(R u71 Z2016 71),Z3390,(R Z5082 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5275,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),Z7289,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3786⟩,⟨⟨(R u65 Z415 65),Z5421,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z7672 u85 85),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,(R u116 (R u100 Z2698 100) 116),Z4260⟩,⟨⟨(R Z595 u92 92),Z5777,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u100 Z1799 100),(R u62 (R u57 Z2970 57) 62),Z4899⟩,⟨⟨Z864,Z6836,Z864,Z864⟩,Z2080,Z3505,(R Z5108 u84 84)⟩⟩,⟨⟨⟨Z268,Z5310,Z268,Z268⟩,⟨Z1205,Z7369,Z1205,Z1205⟩,(R Z2449 u109 109),Z3837⟩,⟨⟨Z478,Z5468,Z478,Z478⟩,⟨(R u63 Z1566 63),Z7775,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 Z2800 126),Z4396⟩,⟨⟨Z663,Z5811,Z663,Z663⟩,Z1903,(R (R (R Z3120 u92 92) u122 122) u123 123),Z4938⟩,⟨⟨(R Z913 u84 84),(R Z6978 u85 85),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2188 u122 122),Z3615,(R Z5158 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5193,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z984 28),Z7193,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2254,Z3708⟩,⟨⟨(R u71 Z326 71),Z5373,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1313 u25 25),Z7482,(R Z1313 u25 25),(R Z1313 u25 25)⟩,Z2502,Z3883⟩,⟨⟨Z529,Z5503,Z529,Z529⟩,⟨(R u65 Z1692 65),Z7845,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2872 u127 127),(R Z4762 u84 84)⟩,⟨⟨(R u71 Z739 71),Z6281,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1976,Z3341,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5219,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z7257,Z1114,Z1114⟩,(R u100 Z2282 100),Z3759⟩,⟨⟨(R u7 Z344 7),Z5400,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1403 28),Z7597,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2613,(R Z4132 u84 84)⟩,⟨⟨(R u28 Z560 28),Z5748,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u100 Z1752 100),(R u116 Z2922 116),Z4802⟩,⟨⟨Z797,Z6764,Z797,Z797⟩,(R u71 Z2023 71),Z3427,(R Z5086 u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5283,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1161 71),Z7298,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2390 126),Z3803⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z5428,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R u62 Z1509 62),(R Z7684 u85 85),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u116 (R u100 Z2709 100) 116),Z4308⟩,⟨⟨Z599,Z5784,Z599,Z599⟩,(R u116 (R u100 Z1852 100) 116),(R u57 Z3020 57),(R Z4907 u84 84)⟩,⟨⟨Z882,Z6866,Z882,Z882⟩,(R u57 (R u45 Z2102 45) 57),Z3534,(R Z5113 u84 84)⟩⟩,⟨⟨⟨Z292,Z5321,Z292,Z292⟩,⟨(R Z1232 u96 96),Z7419,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R Z2453 u109 109) u127 127),Z3860⟩,⟨⟨Z482,Z5474,Z482,Z482⟩,⟨(R (R Z1602 u96 96) u127 127),Z7781,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u126 Z2809 126),Z4602⟩,⟨⟨Z689,Z5841,Z689,Z689⟩,(R Z1922 u109 109),(R u126 Z3207 126),Z4947⟩,⟨⟨Z917,Z7042,Z917,Z917⟩,Z2198,Z3632,(R Z5163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5176 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),Z7119,(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R Z2236 u105 105) u123 123),Z3644⟩,⟨⟨Z297,Z5334,Z297,Z297⟩,⟨(R u121 (R u89 Z1270 89) 121),Z7440,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,Z2472,Z3868⟩,⟨⟨Z490,Z5488,Z490,Z490⟩,⟨(R u32 Z1609 32),Z7791,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u126 Z2818 126),Z4724⟩,⟨⟨(R Z702 u94 94),Z5850,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1945 u46 46) u54 54),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4956⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5201,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z7223,Z1076,Z1076⟩,(R u100 Z2270 100),Z3719⟩,⟨⟨(R u71 Z331 71),Z5379,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1347 28),(R Z7508 u85 85),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u57 Z2509 57),Z3986⟩,⟨⟨Z543,Z5578,Z543,Z543⟩,(R Z1735 u36 36),Z2888,Z4768⟩,⟨⟨(R u71 Z748 71),Z6715,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1987 7),Z3357,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5264,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1126 u85 85) u94 94),Z7264,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,Z2287,Z3775⟩,⟨⟨(R u71 Z365 71),Z5406,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7623,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R Z2635 u52 52),(R Z4166 u84 84)⟩,⟨⟨Z574,Z5759,Z574,Z574⟩,Z1757,(R u57 Z2935 57),Z4811⟩,⟨⟨(R Z810 u96 96),Z6795,(R Z810 u96 96),(R Z810 u96 96)⟩,(R Z2053 u36 36),Z3454,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5296,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z7334 u85 85),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u45 Z2402 45),Z3827⟩,⟨⟨Z456,Z5459,Z456,Z456⟩,⟨(R u62 Z1518 62),Z7708,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2741 u54 54) u61 61),Z4344⟩,⟨⟨(R Z647 u109 109),Z5802,(R Z647 u109 109),(R Z647 u109 109)⟩,(R u116 (R u100 Z1861 100) 116),(R u63 (R u57 Z3031 57) 63),(R Z4918 u84 84)⟩,⟨⟨Z899,Z6887,Z899,Z899⟩,(R Z2159 u46 46),Z3581,(R Z5148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5181 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,Z7157,Z971,Z971⟩,(R (R Z2241 u105 105) u123 123),Z3675⟩,⟨⟨(R u71 Z318 71),Z5364,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u89 Z1277 89) 121),Z7457,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,(R (R Z2480 u46 46) u64 64),Z3876⟩,⟨⟨Z514,Z5492,Z514,Z514⟩,⟨(R u32 (R u28 Z1617 28) 32),Z7811,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R u63 Z2830 63),(R Z4752 u84 84)⟩,⟨⟨(R u7 Z716 7),Z5869,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1954,(R u126 Z3302 126),Z4964⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5205,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1081,Z7239,Z1081,Z1081⟩,Z2274,Z3735⟩,⟨⟨(R u7 Z336 7),Z5385,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u89 Z1381 89),Z7519,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R (R Z2581 u52 52) u54 54),Z4096⟩,⟨⟨Z547,Z5721,Z547,Z547⟩,(R u100 Z1740 100),(R (R (R Z2904 u52 52) u54 54) u64 64),Z4792⟩,⟨⟨(R u32 Z770 32),Z6732,(R u32 Z770 32),(R u32 Z770 32)⟩,(R u71 Z2007 71),Z3384,(R Z5078 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5271,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z7284,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R u45 Z2316 45) u46 46) u61 61),Z3782⟩,⟨⟨(R u71 Z370 71),Z5412,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R Z7656 u85 85),Z1447,Z1447⟩,(R u116 Z2694 116),(R Z4182 u84 84)⟩,⟨⟨Z585,Z5772,Z585,Z585⟩,(R u100 Z1793 100),(R u57 Z2945 57),Z4885⟩,⟨⟨(R u65 Z840 65),Z6815,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z2068 100),Z3495,(R Z5099 u84 84)⟩⟩,⟨⟨⟨Z247,Z5305,Z247,Z247⟩,⟨(R u32 Z1197 32),Z7364,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2432,Z3831⟩,⟨⟨Z470,Z5464,Z470,Z470⟩,⟨(R u32 Z1554 32),Z7723,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R Z2769 u85 85) u125 125),Z4360⟩,⟨⟨Z653,Z5807,Z653,Z653⟩,Z1871,Z3071,Z4923⟩,⟨⟨Z910,Z6953,Z910,Z910⟩,(R (R Z2185 u105 105) u122 122),Z3595,(R Z5153 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5187 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z978 28),Z7177,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2248,Z3694⟩,⟨⟨(R u71 Z322 71),Z5369,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,Z7469,Z1288,Z1288⟩,Z2498,Z3880⟩,⟨⟨Z522,Z5497,Z522,Z522⟩,⟨Z1659,Z7827,Z1659,Z1659⟩,Z2852,(R Z4758 u84 84)⟩,⟨⟨(R u7 Z723 7),Z6133,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1972,Z3328,Z5045⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5213,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1098 u54 54),Z7244,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2278,Z3741⟩,⟨⟨(R u7 Z341 7),Z5397,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7584,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u116 Z2599 116),(R Z4126 u84 84)⟩,⟨⟨(R u28 Z554 28),Z5743,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u100 Z1749 100),(R u116 Z2917 116),Z4796⟩,⟨⟨Z785,Z6755,Z785,Z785⟩,(R u71 Z2018 71),Z3422,(R Z5083 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5278,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z7291,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R u45 Z2321 45) u61 61),Z3787⟩,⟨⟨(R u65 Z418 65),Z5424,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R Z7674 u85 85),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,(R u116 (R u100 Z2700 100) 116),Z4292⟩,⟨⟨(R Z596 u92 92),Z5779,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1817,(R u62 (R u57 Z2971 57) 62),(R Z4904 u84 84)⟩,⟨⟨Z875,Z6838,Z875,Z875⟩,(R u57 Z2086 57),Z3509,(R Z5109 u84 84)⟩⟩,⟨⟨⟨Z269,Z5317,Z269,Z269⟩,⟨Z1212,Z7382,Z1212,Z1212⟩,(R (R Z2450 u109 109) u127 127),Z3854⟩,⟨⟨Z479,Z5469,Z479,Z479⟩,⟨Z1591,Z7777,Z1591,Z1591⟩,(R u126 Z2803 126),Z4416⟩,⟨⟨(R Z678 u46 46),Z5812,(R Z678 u46 46),(R Z678 u46 46)⟩,(R Z1919 u109 109),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z4942⟩,⟨⟨(R Z914 u84 84),Z6988,(R Z914 u84 84),(R Z914 u84 84)⟩,Z2189,Z3616,(R Z5159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5194,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z987 28),Z7197,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2255,Z3710⟩,⟨⟨(R u71 Z327 71),Z5375,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u89 Z1322 89),Z7485,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2503,Z3884⟩,⟨⟨Z535,Z5504,Z535,Z535⟩,⟨(R u65 Z1698 65),Z7850,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2873 u127 127),(R Z4763 u84 84)⟩,⟨⟨(R u71 Z740 71),Z6497,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1977,Z3351,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,Z7258,Z1115,Z1115⟩,(R u100 Z2283 100),Z3760⟩,⟨⟨(R u71 Z361 71),Z5401,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7601,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2625,(R Z4146 u84 84)⟩,⟨⟨(R u28 Z563 28),Z5750,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u100 Z1753 100),(R u116 Z2923 116),Z4807⟩,⟨⟨Z802,Z6775,Z802,Z802⟩,Z2030,Z3428,(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5292,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u71 Z1163 71),Z7300,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2391 126),Z3805⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z5429,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R u62 Z1510 62),Z7697,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u116 (R Z2714 u84 84) 116),Z4316⟩,⟨⟨(R u45 Z609 45),Z5786,(R u45 Z609 45),(R u45 Z609 45)⟩,(R u116 (R u100 Z1854 100) 116),(R u57 Z3021 57),(R Z4911 u84 84)⟩,⟨⟨Z884,Z6874,Z884,Z884⟩,Z2136,Z3550,(R Z5142 u84 84)⟩⟩,⟨⟨⟨Z293,Z5322,Z293,Z293⟩,⟨(R (R Z1233 u84 84) u96 96),Z7435,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2454,Z3861⟩,⟨⟨Z483,Z5475,Z483,Z483⟩,⟨(R (R Z1603 u96 96) u127 127),Z7783,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u126 Z2812 126),Z4610⟩,⟨⟨Z691,Z5843,Z691,Z691⟩,(R Z1923 u109 109),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z4948⟩,⟨⟨Z926,Z7044,Z926,Z926⟩,Z2204,Z3633,(R Z5172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5178 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z7124,(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R Z2238 u105 105) u123 123),Z3645⟩,⟨⟨Z298,Z5335,Z298,Z298⟩,⟨(R u121 (R u89 Z1271 89) 121),Z7441,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,(R (R Z2475 u46 46) u64 64),Z3873⟩,⟨⟨Z491,Z5489,Z491,Z491⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7793,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2825,Z4735⟩,⟨⟨(R Z703 u94 94),Z5858,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z1948 u46 46) u54 54),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4959⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5202,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,Z7224,Z1077,Z1077⟩,Z2271,Z3722⟩,⟨⟨(R u71 Z332 71),Z5380,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1349 28),(R Z7509 u85 85),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u57 Z2512 57),Z3990⟩,⟨⟨Z544,Z5710,Z544,Z544⟩,(R Z1736 u36 36),(R (R (R Z2899 u52 52) u54 54) u64 64),Z4781⟩,⟨⟨(R u71 Z749 71),Z6716,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1995 7),Z3375,(R Z5073 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5265,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1127 u85 85) u94 94),Z7271,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,(R u100 Z2288 100),Z3776⟩,⟨⟨(R u71 Z366 71),Z5408,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7627,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u116 Z2646 116),(R Z4168 u84 84)⟩,⟨⟨Z576,Z5768,Z576,Z576⟩,Z1758,(R u57 Z2936 57),Z4862⟩,⟨⟨(R u1 Z814 1),Z6802,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2055 u36 36),Z3456,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5299,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z7336 u85 85),Z1182,Z1182⟩,(R u63 (R u45 Z2404 45) 63),Z3828⟩,⟨⟨Z459,Z5460,Z459,Z459⟩,⟨(R u62 Z1519 62),Z7711,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2744 u54 54) u61 61),Z4350⟩,⟨⟨(R Z650 u109 109),Z5803,(R Z650 u109 109),(R Z650 u109 109)⟩,(R u116 (R u100 Z1863 100) 116),(R u57 Z3032 57),(R Z4919 u84 84)⟩,⟨⟨Z907,Z6918,Z907,Z907⟩,(R Z2161 u46 46),Z3585,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5183 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z972 28),Z7163,(R u28 Z972 28),(R u28 Z972 28)⟩,Z2242,Z3677⟩,⟨⟨(R u71 Z319 71),Z5366,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u89 Z1279 89) 121),Z7458,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,Z2487,Z3877⟩,⟨⟨Z515,Z5494,Z515,Z515⟩,⟨(R u32 (R u28 Z1618 28) 32),Z7822,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,(R u63 Z2836 63),(R Z4753 u84 84)⟩,⟨⟨(R u7 Z719 7),Z6049,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1957,(R u126 Z3304 126),Z4977⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5206,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z7240,Z1082,Z1082⟩,Z2275,Z3737⟩,⟨⟨(R u7 Z338 7),Z5386,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1392 u92 92) u123 123),Z7535,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R (R Z2582 u52 52) u54 54),Z4108⟩,⟨⟨(R u28 Z549 28),Z5734,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u100 Z1741 100),(R u116 Z2911 116),Z4793⟩,⟨⟨Z771,Z6733,Z771,Z771⟩,(R u71 Z2010 71),Z3385,(R Z5079 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5273,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),Z7286,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R u45 Z2318 45) u46 46) u61 61),Z3783⟩,⟨⟨(R u1 Z389 1),Z5413,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z7659 u85 85),Z1461,Z1461⟩,(R u116 (R u100 Z2695 100) 116),(R Z4184 u84 84)⟩,⟨⟨(R Z593 u92 92),Z5775,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u100 Z1794 100),(R (R u57 (R Z2948 u25 25) 57) u61 61),Z4894⟩,⟨⟨(R u89 (R u65 Z845 65) 89),Z6832,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,Z2070,Z3501,(R Z5100 u84 84)⟩⟩,⟨⟨⟨Z263,Z5307,Z263,Z263⟩,⟨(R u32 Z1200 32),Z7366,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2434,Z3833⟩,⟨⟨Z473,Z5466,Z473,Z473⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7729,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R (R (R Z2770 u85 85) u113 113) u125 125),Z4362⟩,⟨⟨Z654,Z5808,Z654,Z654⟩,(R u45 Z1879 45),(R u28 Z3081 28),Z4935⟩,⟨⟨(R Z911 u84 84),Z6955,(R Z911 u84 84),(R Z911 u84 84)⟩,(R (R Z2186 u105 105) u122 122),Z3596,(R Z5154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5188 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z981 28),Z7187,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2249,Z3696⟩,⟨⟨(R u71 Z324 71),Z5370,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1300 28),Z7470,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2500,Z3881⟩,⟨⟨Z523,Z5500,Z523,Z523⟩,⟨(R u1 Z1663 1),Z7829,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2854,(R Z4759 u84 84)⟩,⟨⟨(R u71 Z733 71),Z6197,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1974,Z3333,Z5052⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5215,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1101 u54 54),Z7245,(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u100 Z2279 100),Z3756⟩,⟨⟨(R u7 Z342 7),Z5398,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7585,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u116 Z2602 116),(R Z4128 u84 84)⟩,⟨⟨(R u28 Z556 28),Z5744,(R u28 Z556 28),(R u28 Z556 28)⟩,(R u100 Z1750 100),Z2920,Z4797⟩,⟨⟨Z791,Z6760,Z791,Z791⟩,(R u71 Z2019 71),Z3424,(R Z5084 u84 84)⟩⟩,⟨⟨⟨Z141,Z5281,Z141,Z141⟩,⟨(R u7 Z1148 7),Z7293,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2386 126),Z3789⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z5425,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z7678 u85 85),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R u116 (R u100 Z2704 100) 116),Z4294⟩,⟨⟨(R Z597 u92 92),Z5781,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u116 (R u100 Z1847 100) 116),(R u62 (R u57 Z2972 57) 62),(R Z4905 u84 84)⟩,⟨⟨Z877,Z6848,Z877,Z877⟩,(R u57 (R u45 Z2089 45) 57),Z3524,(R Z5110 u84 84)⟩⟩,⟨⟨⟨Z290,Z5318,Z290,Z290⟩,⟨(R (R Z1229 u84 84) u96 96),Z7384,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R (R Z2451 u109 109) u127 127),Z3858⟩,⟨⟨Z480,Z5470,Z480,Z480⟩,⟨(R Z1600 u96 96),Z7778,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u126 Z2806 126),Z4548⟩,⟨⟨Z679,Z5814,Z679,Z679⟩,Z1920,(R u126 Z3201 126),Z4945⟩,⟨⟨Z915,Z7005,Z915,Z915⟩,Z2194,Z3619,(R Z5160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5197,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z993 u52 52),Z7198,(R Z993 u52 52),(R Z993 u52 52)⟩,Z2261,Z3712⟩,⟨⟨(R u71 Z328 71),Z5376,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7490,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2504,Z3885⟩,⟨⟨Z538,Z5506,Z538,Z538⟩,(R (R Z1706 u105 105) u113 113),(R Z2875 u127 127),(R Z4764 u84 84)⟩,⟨⟨(R u71 Z742 71),Z6521,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1981 7),Z3352,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5261,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,Z7260,Z1121,Z1121⟩,Z2284,Z3761⟩,⟨⟨(R u71 Z362 71),Z5403,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7602,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2626,(R Z4150 u84 84)⟩,⟨⟨(R u28 Z565 28),Z5754,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u100 Z1754 100),Z2924,Z4808⟩,⟨⟨(R Z807 u96 96),Z6784,(R Z807 u96 96),(R Z807 u96 96)⟩,Z2038,Z3430,(R Z5091 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5293,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1165 71),(R Z7308 u85 85),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2393 126),Z3806⟩,⟨⟨Z440,Z5454,Z440,Z440⟩,⟨(R u62 (R u32 Z1513 32) 62),Z7700,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,Z2731,Z4328⟩,⟨⟨Z620,Z5798,Z620,Z620⟩,(R u116 (R u100 Z1858 100) 116),(R u57 Z3022 57),(R Z4912 u84 84)⟩,⟨⟨Z885,Z6875,Z885,Z885⟩,Z2138,Z3566,(R Z5143 u84 84)⟩⟩,⟨⟨⟨Z294,Z5323,Z294,Z294⟩,⟨(R (R Z1234 u84 84) u96 96),Z7436,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2459,Z3862⟩,⟨⟨Z484,Z5477,Z484,Z484⟩,⟨(R (R Z1604 u96 96) u127 127),Z7787,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u126 Z2813 126),Z4660⟩,⟨⟨Z693,Z5844,Z693,Z693⟩,Z1924,(R u63 Z3228 63),Z4949⟩,⟨⟨Z938,Z7054,Z938,Z938⟩,Z2207,Z3635,(R Z5173 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5179 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),Z7141,(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2239 u105 105) u123 123),Z3647⟩,⟨⟨(R u7 Z302 7),Z5337,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z7454,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,(R (R Z2477 u46 46) u64 64),Z3874⟩,⟨⟨Z493,Z5490,Z493,Z493⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7795,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2826,Z4745⟩,⟨⟨(R Z704 u94 94),Z5864,(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1949 u46 46) u54 54),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4962⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5203,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1078,Z7226,Z1078,Z1078⟩,Z2272,Z3729⟩,⟨⟨(R u71 Z333 71),Z5383,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1351 28),Z7516,(R u28 Z1351 28),(R u28 Z1351 28)⟩,(R u57 Z2518 57),Z4022⟩,⟨⟨Z545,Z5715,Z545,Z545⟩,(R Z1738 u36 36),(R (R (R Z2900 u52 52) u54 54) u64 64),Z4784⟩,⟨⟨(R u71 Z751 71),Z6727,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1996 7),Z3378,(R Z5074 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5268,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),Z7277,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u45 Z2310 45),Z3778⟩,⟨⟨(R u71 Z368 71),Z5409,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z7629,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R (R Z2665 u113 113) u123 123),(R Z4170 u84 84)⟩,⟨⟨Z579,Z5770,Z579,Z579⟩,(R Z1787 u36 36),(R u57 Z2939 57),Z4864⟩,⟨⟨(R u1 Z817 1),Z6807,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2059,Z3458,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5300,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u32 Z1193 32),Z7346,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u63 Z2407 63),Z3829⟩,⟨⟨Z467,Z5461,Z467,Z467⟩,⟨(R u62 Z1520 62),Z7714,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2766 u113 113) u125 125),Z4356⟩,⟨⟨(R Z651 u109 109),Z5804,(R Z651 u109 109),(R Z651 u109 109)⟩,(R u116 (R u100 Z1864 100) 116),(R u57 Z3033 57),Z4921⟩,⟨⟨Z908,Z6932,Z908,Z908⟩,Z2177,Z3589,(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5184 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,Z7166,Z973,Z973⟩,Z2243,Z3689⟩,⟨⟨(R u71 Z320 71),Z5367,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u89 Z1280 89) 121),Z7460,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,Z2490,Z3878⟩,⟨⟨Z517,Z5495,Z517,Z517⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7823,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u63 Z2839 63),(R Z4754 u84 84)⟩,⟨⟨(R u7 Z720 7),Z6057,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1959,(R (R Z3315 u96 96) u127 127),Z5015⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5208,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1087,Z7241,Z1087,Z1087⟩,(R u100 Z2276 100),Z3738⟩,⟨⟨(R u7 Z339 7),Z5387,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7558,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R Z2585 u54 54),Z4112⟩,⟨⟨(R u28 Z552 28),Z5735,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1743,Z2913,Z4794⟩,⟨⟨(R u32 Z774 32),Z6739,(R u32 Z774 32),(R u32 Z774 32)⟩,(R u71 Z2013 71),Z3386,(R Z5081 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5274,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),Z7287,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R u45 Z2319 45) u46 46) u61 61),Z3784⟩,⟨⟨(R u1 Z398 1),Z5415,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1469 u25 25) u61 61),(R Z7666 u85 85),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,(R u116 Z2697 116),Z4254⟩,⟨⟨Z594,Z5776,Z594,Z594⟩,(R u100 Z1796 100),(R u62 (R u57 Z2966 57) 62),Z4898⟩,⟨⟨(R u89 (R u65 Z851 65) 89),Z6835,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,(R u100 Z2073 100),Z3503,(R Z5105 u84 84)⟩⟩,⟨⟨⟨Z267,Z5308,Z267,Z267⟩,⟨(R u32 Z1202 32),Z7367,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R (R Z2448 u109 109) u127 127),Z3835⟩,⟨⟨Z477,Z5467,Z477,Z477⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7772,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R (R (R Z2771 u85 85) u113 113) u125 125),Z4364⟩,⟨⟨Z657,Z5809,Z657,Z657⟩,Z1898,(R (R Z3092 u52 52) u64 64),Z4937⟩,⟨⟨(R Z912 u84 84),Z6956,(R Z912 u84 84),(R Z912 u84 84)⟩,(R (R Z2187 u105 105) u122 122),Z3613,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5190 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,Z7191,Z982,Z982⟩,Z2252,Z3707⟩,⟨⟨(R u71 Z325 71),Z5371,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1302 28),Z7479,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2501,Z3882⟩,⟨⟨Z526,Z5501,Z526,Z526⟩,⟨(R u65 Z1689 65),Z7831,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2855,(R Z4761 u84 84)⟩,⟨⟨(R u71 Z736 71),Z6257,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1975,Z3335,(R Z5057 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5218,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1102 u54 54),Z7247,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2281,Z3758⟩,⟨⟨(R u7 Z343 7),Z5399,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7587,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R (R Z2611 u113 113) u122 122),(R Z4130 u84 84)⟩,⟨⟨(R u28 Z558 28),Z5745,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u100 Z1751 100),(R u116 Z2921 116),Z4799⟩,⟨⟨Z795,Z6761,Z795,Z795⟩,(R u71 Z2021 71),Z3425,(R Z5085 u84 84)⟩⟩,⟨⟨⟨Z162,Z5282,Z162,Z162⟩,⟨(R u7 Z1149 7),Z7296,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2388 126),Z3801⟩,⟨⟨(R u65 Z424 65),Z5426,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1507 62),(R Z7679 u85 85),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u116 (R u100 Z2706 100) 116),Z4306⟩,⟨⟨(R Z598 u92 92),Z5783,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u100 Z1848 100),(R u63 (R u57 Z3019 57) 63),(R Z4906 u84 84)⟩,⟨⟨Z879,Z6852,Z879,Z879⟩,(R u57 (R u45 Z2095 45) 57),Z3531,(R Z5112 u84 84)⟩⟩,⟨⟨⟨Z291,Z5320,Z291,Z291⟩,⟨(R (R Z1230 u84 84) u96 96),Z7414,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R Z2452 u127 127),Z3859⟩,⟨⟨Z481,Z5471,Z481,Z481⟩,⟨(R (R Z1601 u96 96) u127 127),Z7779,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u126 Z2807 126),Z4584⟩,⟨⟨Z683,Z5839,Z683,Z683⟩,(R Z1921 u109 109),(R u126 Z3202 126),Z4946⟩,⟨⟨(R Z916 u84 84),Z7038,(R Z916 u84 84),(R Z916 u84 84)⟩,Z2196,Z3620,(R Z5162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5198,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z7199,Z1032,Z1032⟩,(R Z2268 u36 36),Z3713⟩,⟨⟨(R u71 Z329 71),Z5377,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,Z7497,Z1341,Z1341⟩,Z2505,(R Z3978 u84 84)⟩,⟨⟨Z540,Z5540,Z540,Z540⟩,Z1712,(R Z2876 u127 127),(R Z4765 u84 84)⟩,⟨⟨(R u71 Z745 71),Z6705,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1984 7),Z3353,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5262,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1123 u85 85) u94 94),Z7261,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,(R u100 Z2285 100),Z3762⟩,⟨⟨(R u71 Z363 71),Z5404,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z7604,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2632,(R Z4154 u84 84)⟩,⟨⟨(R u28 Z566 28),Z5757,(R u28 Z566 28),(R u28 Z566 28)⟩,Z1755,Z2928,Z4809⟩,⟨⟨(R Z808 u96 96),Z6789,(R Z808 u96 96),(R Z808 u96 96)⟩,Z2044,Z3443,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5294,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z7309,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2394 126),Z3823⟩,⟨⟨Z452,Z5457,Z452,Z452⟩,⟨(R u62 (R u32 Z1515 32) 62),Z7701,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2735,Z4332⟩,⟨⟨Z631,Z5799,Z631,Z631⟩,(R u100 Z1859 100),(R u63 (R u57 Z3029 57) 63),(R Z4914 u84 84)⟩,⟨⟨Z895,Z6878,Z895,Z895⟩,Z2151,Z3569,(R Z5145 u84 84)⟩⟩,⟨⟨⟨Z295,Z5324,Z295,Z295⟩,⟨(R u121 (R u89 Z1265 89) 121),Z7437,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,Z2461,Z3863⟩,⟨⟨Z485,Z5478,Z485,Z485⟩,⟨(R u32 (R u28 Z1607 28) 32),Z7788,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,(R u126 Z2815 126),Z4668⟩,⟨⟨(R Z699 u94 94),Z5845,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1925,(R u63 Z3231 63),Z4950⟩,⟨⟨Z943,Z7068,Z943,Z943⟩,Z2210,Z3637,(R Z5174 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19420 ok19420)
