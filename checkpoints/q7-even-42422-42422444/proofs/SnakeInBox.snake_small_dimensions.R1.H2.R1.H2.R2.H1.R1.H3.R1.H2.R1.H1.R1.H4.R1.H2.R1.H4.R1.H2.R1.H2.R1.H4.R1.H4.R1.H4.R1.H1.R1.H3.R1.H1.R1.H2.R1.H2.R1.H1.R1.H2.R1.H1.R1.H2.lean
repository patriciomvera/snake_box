import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s27525 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7896044218846057807900) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 1117018065336205412) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 138002266128458) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473723) (lf 999900279326097464) (lf 3473723) (lf 3473723))) (node (node (lf 11879587985) (lf 918828890439909420) (lf 11879587985) (lf 11879587985)) (node (lf 8120639543) (lf 117656200675414) (lf 8120639543) (lf 8120639543)) (node (lf 1603338648727339044) (lf 747682203089190932) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375481)) (node (node (lf 1279039888305586188) (lf 98963160776756) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377247941) (lf 1130514566540247052) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856913489) (lf 8191102048734865047574) (lf 62129856913489) (lf 62129856913489)) (lf 116553870131211)) (node (node (lf 1026919682161262724) (lf 131949851967542) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 1130507971080994852) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 792723701350400036) (lf 2056429) (lf 2056429)) (lf 1080981565829988363))) (node (node (node (lf 1335443) (lf 8486466129995403804700) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 8486466156383682871372) (lf 12819226795) (lf 12819226795)) (node (lf 136354006221012) (lf 6272568601973985820684) (lf 136354006221012) (lf 136354006221012)) (node (lf 3457357) (lf 1071978764487688286) (lf 3457357) (lf 3457357))) (node (node (lf 10256777044239291965458) (lf 1026915279752134700) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1126004372998013082) (lf 125352782102618) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108203214782563847118798918) (lf 909817289648668692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 954848892238331932)) (node (node (lf 4228112411) (lf 102260621656118) (lf 4228112411) (lf 4228112411)) (node (lf 113812943986883) (lf 138003608223764) (lf 113812943986883) (lf 113812943986883)) (node (lf 811091) (lf 909809593470238742) (lf 811091) (lf 811091)) (lf 963872584167505978)) (node (node (lf 401447) (lf 963872580879171642) (lf 401447) (lf 401447)) (node (lf 16040845519) (lf 137999850012710) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 972867686445547556) (lf 3187075) (lf 3187075)) (lf 131950455947360))) (node (node (node (lf 1400971) (lf 85770363551772) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 963886874932985940) (lf 3691421747) (lf 3691421747)) (node (lf 69825364451415) (lf 7305649320498383061004) (lf 69825364451415) (lf 69825364451415)) (lf 3391835)) (node (node (lf 466965) (lf 1080962874132054068) (lf 466965) (lf 466965)) (node (lf 12819243169) (lf 131948912394336) (lf 12819243169) (lf 12819243169)) (node (lf 8121098345) (lf 972874282441244692) (lf 8121098345) (lf 8121098345)) (lf 1116987274916986924)) (node (node (lf 6509830173) (lf 116554273030198) (lf 6509830173) (lf 6509830173)) (node (lf 50033081294923) (lf 1130491477735243802) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 6125057710773940551712) (lf 1859795) (lf 1859795)) (lf 13422510091)) (node (node (lf 90068884532267570048622602) (lf 1116994970223116346) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 963886882651390098) (lf 1130504673351368752) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3326223) (lf 828753597881057318) (lf 3326223) (lf 3326223)) (lf 136348770959466))) (node (node (node (lf 1187979) (lf 94565113970732) (lf 1187979) (lf 1187979)) (node (lf 134152768102578) (lf 1035944470984310868) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332287299617) (lf 8781532961585907662860) (lf 53332287299617) (lf 53332287299617)) (lf 3359083)) (node (node (lf 87421711769747) (lf 7896161325630509187124) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 1080990362862747750) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574823) (lf 6051252714582900473878) (lf 69826572574823) (lf 69826572574823)) (lf 98965106982964)) (node (node (lf 15235113123) (lf 126450683035702) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 1130496975696117792) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 6272640672762163413028) (lf 7986798647) (lf 7986798647)) (lf 963886877818667092)) (node (node (lf 1351104630041640972) (lf 1117009269243183188) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 103367511432038939215151126) (lf 1130512370872401982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3440941) (lf 792726998274670634) (lf 3440941) (lf 3440941)) (lf 900818891990007836)))) (node (node (node (node (lf 1106053) (lf 109961632546844) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 1117019164847833190) (lf 7449485359) (lf 7449485359)) (node (lf 5973401685) (lf 138004682096720) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 972885278631592004) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 954857687458938924) (lf 1812127763) (lf 1812127763)) (node (lf 8120639541) (lf 1026938371241181270) (lf 8120639541) (lf 8120639541)) (node (lf 130307497435301) (lf 792721498568917012) (lf 130307497435301) (lf 130307497435301)) (lf 3473785)) (node (node (lf 121506840682637) (lf 1035926877187604532) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670172896167502018) (lf 137999044263956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856716849) (lf 8191120063133374562326) (lf 62129856716849) (lf 62129856716849)) (lf 9060483126)) (node (node (lf 3691372583) (lf 109963645812794) (lf 3691372583) (lf 3691372583)) (node (lf 7449747535) (lf 137999715794980) (lf 7449747535) (lf 7449747535)) (node (lf 137455329968348) (lf 7969849213937586257956) (lf 137455329968348) (lf 137455329968348)) (lf 6443188235))) (node (node (node (lf 11074117765) (lf 85768350154780) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 112158642487372) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275530) (lf 675616915288408076) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342673)) (node (node (lf 117657878806662) (lf 94566456492076) (lf 117657878806662) (lf 117657878806662)) (node (lf 69823216705591) (lf 131948912394330) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108016365720846502) (lf 90166933094420) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116978478823964700)) (node (node (lf 10805829787) (lf 1080966172666970166) (lf 10805829787) (lf 10805829787)) (node (lf 127008023044291) (lf 1130493676490096662) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023669) (lf 999881587628425238) (lf 2023669) (lf 2023669)) (lf 1035930177937129530)) (node (node (lf 401445) (lf 8855401027962940342330) (lf 401445) (lf 401445)) (node (lf 1513271052884099148) (lf 1130534359494672422) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 3318163) (lf 765703203097755686) (lf 3318163) (lf 3318163)) (lf 136347495694347))) (node (node (node (lf 1206988891270258698) (lf 6862999537914772619308) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12148170915) (lf 9150548947436481200212) (lf 12148170915) (lf 12148170915)) (node (lf 122609909481630) (lf 8781388846397831544844) (lf 122609909481630) (lf 122609909481630)) (lf 3539291)) (node (node (lf 729145) (lf 7896044232040197341236) (lf 729145) (lf 729145)) (node (lf 12752126112) (lf 131949851967584) (lf 12752126112) (lf 12752126112)) (node (lf 1630363545428901930) (lf 101162049536020) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 98965375074356)) (node (node (lf 88521290514576) (lf 1080980466318344246) (lf 88521290514576) (lf 88521290514576)) (node (lf 99739700883462732043010058) (lf 1130500273828397082) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040053) (lf 738678306798600224) (lf 2040053) (lf 2040053)) (lf 126457260073062)) (node (node (lf 6862972516324592599178) (lf 8855473085556978401338) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531272257522401300) (lf 138000521101360) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3522841) (lf 855775195645329446) (lf 3522841) (lf 3522841)) (lf 131949851967499))) (node (node (node (lf 1302667) (lf 837764095133827116) (lf 1302667) (lf 1302667)) (node (lf 34638441930775) (lf 117654187360342) (lf 34638441930775) (lf 34638441930775)) (node (lf 7181492323) (lf 693636807732150292) (lf 7181492323) (lf 7181492323)) (lf 3539307)) (node (node (lf 6862900449933387776138) (lf 8855392017465150701620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 112713432342723) (lf 136347898544234) (lf 112713432342723) (lf 112713432342723)) (node (lf 69826438291535) (lf 7969714098252183502870) (lf 69826438291535) (lf 69826438291535)) (lf 1026919680415924276)) (node (node (lf 6778429477) (lf 7114326070) (lf 6778429477) (lf 6778429477)) (node (lf 1495237412451287052) (lf 1130511269347491872) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577781975) (lf 7231871364596804927524) (lf 16577781975) (lf 16577781975)) (lf 116557561462868)) (node (node (lf 95119232770189) (lf 1117010368754810966) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748119) (lf 138001460822078) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309873) (lf 8191264189316566958122) (lf 3309873) (lf 3309873)) (lf 810733701276532764)))) (node (node (node (node (lf 1597573) (lf 7896161312436369653788) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 1117024662405972080) (lf 4228243495) (lf 4228243495)) (node (lf 6510288981) (lf 138004682096744) (lf 6510288981) (lf 6510288981)) (node (lf 3227975) (lf 8781650087062056714310) (lf 3227975) (lf 3227975))) (node (node (lf 14161240211) (lf 963864885371519020) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1080981566769725526) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 87967909806100) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3416479)) (node (node (lf 120956816408716) (lf 98964503003188) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412670172895966150788) (lf 138000118136852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175186156) (lf 8191183113528157863958) (lf 16175186156) (lf 16175186156)) (lf 9329000502)) (node (node (lf 1035923583015338118) (lf 918836585008037946) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 1130534359360454692) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 882795692287361060) (lf 69826438225983) (lf 69826438225983)) (lf 131950724382810))) (node (node (node (lf 1368199) (lf 85769021292572) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 1117004865827766348) (lf 11879702701) (lf 11879702701)) (node (lf 14832804045) (lf 6272586616372495335436) (lf 14832804045) (lf 14832804045)) (lf 3473749)) (node (node (lf 188437) (lf 1116987274044571692) (lf 188437) (lf 188437)) (node (lf 11732696719070832476190) (lf 1035953265466703968) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9076870067985174806694) (lf 855775192826560532) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 918828887084204043)) (node (node (lf 10671579287) (lf 13422559286) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489704943750) (lf 1130504671606538262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007219) (lf 7010483408616565243930) (lf 2007219) (lf 2007219)) (lf 1116994971498381370)) (node (node (lf 860209) (lf 1035930175722438714) (lf 860209) (lf 860209)) (node (lf 5839167571) (lf 1130511270018580522) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 792724800862027814) (lf 3178765) (lf 3178765)) (lf 9329164384))) (node (node (node (lf 86321394720901) (lf 810742497369554988) (lf 86321394720901) (lf 86321394720901)) (node (lf 837768498751226002) (lf 116556688998484) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609909481630) (lf 7969759128750899150860) (lf 122609909481630) (lf 122609909481630)) (lf 3375461)) (node (node (lf 32437539397651) (lf 109963243159604) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033746499) (lf 1035953267077333092) (lf 5033746499) (lf 5033746499)) (node (lf 16175177933) (lf 111057654333460) (lf 16175177933) (lf 16175177933)) (lf 918833285130780683)) (node (node (lf 6644097059) (lf 1026938369496236086) (lf 6644097059) (lf 6644097059)) (node (lf 927853687049044106) (lf 1130512368456482842) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023543) (lf 7969741125347505913888) (lf 2023543) (lf 2023543)) (lf 13422878846)) (node (node (lf 837765199679471754) (lf 1080966173606936634) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1098999269854716114) (lf 1130534360165761072) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3490077) (lf 8781559997477323096102) (lf 3490077) (lf 3490077)) (lf 6641602571436743295004))) (node (node (node (lf 1433735) (lf 954873083708735532) (lf 1433735) (lf 1433735)) (node (lf 93696104730989123407855654) (lf 1080981565830021206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15504007363) (lf 765694402843820052) (lf 15504007363) (lf 15504007363)) (lf 3482023)) (node (node (lf 837756402512576650) (lf 8412679166894570913844) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840311491) (lf 1130488178260787212) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192058063) (lf 6493992586751244533782) (lf 132507192058063) (lf 132507192058063)) (lf 1080962874132037643)) (node (node (lf 125906229436579) (lf 1080989262411497526) (lf 125906229436579) (lf 125906229436579)) (node (lf 121509793800333) (lf 1130525562998865952) (lf 121509793800333) (lf 121509793800333)) (node (lf 13872496543862660726840) (lf 747687705076613156) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 116556688949259)) (node (node (lf 130304007577765) (lf 125357748158560) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441649815) (lf 1130534361507938372) (lf 119311441649815) (lf 119311441649815)) (node (lf 3473717) (lf 972874283515314224) (lf 3473717) (lf 3473717)) (lf 810733703289798684)))) (node (node (node (node (lf 1597575) (lf 8855392004271011168284) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 8855392030659290234956) (lf 11879702695) (lf 11879702695)) (node (lf 136903762043093) (lf 792710503452540940) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244363) (lf 122052770775120) (lf 3244363) (lf 3244363))) (node (node (lf 5704687637) (lf 94564443177004) (lf 5704687637) (lf 5704687637)) (node (lf 1414162721943142426) (lf 7114326106) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029942616103) (lf 828752495148040212) (lf 61029942616103) (lf 61029942616103)) (lf 85765531074571)) (node (node (lf 2214846487) (lf 98964503085108) (lf 2214846487) (lf 2214846487)) (node (lf 1468220762757849154) (lf 138001863180308) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16175169712) (lf 8781505945485701529622) (lf 16175169712) (lf 16175169712)) (lf 9329164342)) (node (node (lf 3288653861) (lf 918836587021303866) (lf 3288653861) (lf 3288653861)) (node (lf 14966972619) (lf 1130504672680280102) (lf 14966972619) (lf 14966972619)) (node (lf 1040481) (lf 8191264186018032074788) (lf 1040481) (lf 1040481)) (lf 125351037239307))) (node (node (node (lf 352267) (lf 1026906485403975708) (lf 352267) (lf 352267)) (node (lf 132503030833297) (lf 1117004865827848268) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826911) (lf 6125039685380314759180) (lf 1826911) (lf 1826911)) (lf 3408215)) (node (node (lf 466967) (lf 963869282075590708) (lf 466967) (lf 466967)) (node (lf 12819325087) (lf 125352782102624) (lf 12819325087) (lf 12819325087)) (node (lf 7584161895) (lf 91266444738580) (lf 7584161895) (lf 7584161895)) (lf 94567328907308)) (node (node (lf 14966579351) (lf 112156629106742) (lf 14966579351) (lf 14966579351)) (node (lf 13490503876) (lf 137998776270870) (lf 13490503876) (lf 13490503876)) (node (lf 2023603) (lf 6789149501329412243482) (lf 2023603) (lf 2023603)) (lf 116561655005195)) (node (node (lf 58827831877675) (lf 1026922976333529146) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 1130522265135022122) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 7453313359374526644262) (lf 3211535) (lf 3211535)) (lf 126452897923174))) (node (node (node (lf 7527046280383705464964) (lf 954857684640120876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363446580124630417428) (lf 1080980466318442580) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6510338129) (lf 7231952416195958210572) (lf 6510338129) (lf 6510338129)) (lf 3506533)) (node (node (lf 85231410240267290920763402) (lf 109963243405364) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1080989263351119972) (lf 14161584323) (lf 14161584323)) (node (lf 15906480301) (lf 6051225692985136201750) (lf 15906480301) (lf 15906480301)) (lf 963869282075574283)) (node (node (lf 15235063971) (lf 1117010363385823286) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 137999044902938) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147447) (lf 7969822190140798730272) (lf 8121147447) (lf 8121147447)) (lf 1080976068271767563)) (node (node (lf 24741897609229) (lf 112163608592460) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 138001057972280) (lf 1761367) (lf 1761367)) (node (lf 3260711) (lf 999890383721447462) (lf 3260711) (lf 3260711)) (lf 774704904257503260))) (node (node (node (lf 1695919) (lf 109962706534444) (lf 1695919) (lf 1695919)) (node (lf 3825655861) (lf 1035945568885276758) (lf 3825655861) (lf 3825655861)) (node (lf 57731139264581) (lf 972859988789870612) (lf 57731139264581) (lf 57731139264581)) (lf 3473779)) (node (node (lf 15944730714125) (lf 963869284760207412) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342661) (lf 1130496974353940492) (lf 112713432342661) (lf 112713432342661)) (node (lf 131957436039342) (lf 738672809240461334) (lf 131957436039342) (lf 131957436039342)) (lf 98964502642699)) (node (node (lf 125906229436549) (lf 126452293746742) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062962225558880396) (lf 1130496975964553252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1121531563521802424) (lf 6789194542823244169252) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 117656804655190)) (node (node (lf 1062946280693907620) (lf 136352864600160) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8191327264458147414166) (lf 1130534361642156102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3408183) (lf 7453367412465659838520) (lf 3408183) (lf 3408183)) (lf 85768349859868))))) (node (node (node (node (node (lf 548883) (lf 837755299711893532) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 125357748371556) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 1130534361910591562) (lf 1777753) (lf 1777753)) (node (lf 3522875) (lf 8781650079365475319864) (lf 3522875) (lf 3522875))) (node (node (lf 96767761850508) (lf 954857685445673004) (lf 96767761850508) (lf 96767761850508)) (node (lf 8120639543) (lf 8486529212276024311894) (lf 8120639543) (lf 8120639543)) (node (lf 1603336999258325028) (lf 855768595756695572) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408249)) (node (node (lf 88521223397517) (lf 1116991671688183860) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289221) (lf 1130525561656688652) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856913457) (lf 747680008495218710) (lf 62129856913457) (lf 62129856913457)) (lf 117656804573238)) (node (node (lf 8412526040113556504708) (lf 136347898544182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465227) (lf 1130512369127571492) (lf 5436465227) (lf 5436465227)) (node (lf 2056413) (lf 8781442902787499622436) (lf 2056413) (lf 2056413)) (lf 117656804900950))) (node (node (node (lf 1597587) (lf 8855401011470265925660) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 9150548943038434689100) (lf 16040452267) (lf 16040452267)) (node (lf 136354006221000) (lf 6493929530858903093260) (lf 136354006221000) (lf 136354006221000)) (lf 3490125)) (node (node (lf 118208171532435) (lf 94565114314796) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126002723126591642) (lf 126450951569498) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 108203214782563847118798886) (lf 90165322481684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 963856091493089308)) (node (node (lf 6375596059) (lf 102261024309302) (lf 6375596059) (lf 6375596059)) (node (lf 118211393167559) (lf 138004682096660) (lf 118211393167559) (lf 118211393167559)) (node (lf 811059) (lf 8191264178321450680342) (lf 811059) (lf 811059)) (lf 102263641817146)) (node (node (lf 7046832167) (lf 963872581281824826) (lf 7046832167) (lf 7046832167)) (node (lf 1071978770998051014) (lf 1130522264866586662) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3195139) (lf 999889284209819684) (lf 3195139) (lf 3195139)) (lf 131948912312331))) (node (node (node (lf 1663115) (lf 1080949680932519964) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 8412679184486756958292) (lf 3959857203) (lf 3959857203)) (node (lf 105785658228184424664121374) (lf 7453223273088327909388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440987)) (node (node (lf 729109) (lf 1116991671687888948) (lf 729109) (lf 729109)) (node (lf 12416589985) (lf 136347495776352) (lf 12416589985) (lf 12416589985)) (node (lf 61030076604459) (lf 96764002959380) (lf 61030076604459) (lf 61030076604459)) (lf 94566456066059)) (node (node (lf 1297089471455674396) (lf 116554675683382) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 50032947060803) (lf 1130493676758532122) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 6493992592248802672672) (lf 1859763) (lf 1859763)) (lf 13422911578)) (node (node (lf 90068884532267569981440010) (lf 102263037886522) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531272257522516036) (lf 1130507971886301232) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227927) (lf 8781478932684030279718) (lf 3227927) (lf 3227927)) (lf 9060728938))) (node (node (node (lf 1302673) (lf 1116987273641377836) (lf 1302673) (lf 1302673)) (node (lf 134152566751396) (lf 116556689129556) (lf 134152566751396) (lf 134152566751396)) (node (lf 1859683) (lf 8191264172823892541452) (lf 1859683) (lf 1859683)) (lf 3441003)) (node (node (lf 102815008792731) (lf 954862083492184116) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235375299) (lf 1117019159881777254) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324327) (lf 6789122477532624715798) (lf 69826438324327) (lf 69826438324327)) (lf 98962489376779)) (node (node (lf 1351717) (lf 7114276918) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1130500274231050272) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 6494001601647080685604) (lf 7986667575) (lf 7986667575)) (lf 116554273030155)) (node (node (lf 1351106279510409228) (lf 116561655349332) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 103367511405016791359471638) (lf 1130514569895690302) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3457325) (lf 7969786166841337839658) (lf 3457325) (lf 3457325)) (lf 7822230220953321111580)))) (node (node (node (node (lf 1138821) (lf 1026930676673052700) (lf 1138821) (lf 1138821)) (node (lf 3154468903) (lf 126457259999334) (lf 3154468903) (lf 3154468903)) (node (lf 6510288983) (lf 1130525566756962392) (lf 6510288983) (lf 6510288983)) (node (lf 3547567) (lf 909835983359918150) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 963864884700430380) (lf 10403111059) (lf 10403111059)) (node (lf 991289) (lf 1035945570495938646) (lf 991289) (lf 991289)) (node (lf 1099008066820260036) (lf 855771894291628052) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539321)) (node (node (lf 87971467575436) (lf 98963160825908) (lf 87971467575436) (lf 87971467575436)) (node (lf 7822338331541218279556) (lf 137999446966292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454063665) (lf 7969786155846221561878) (lf 62129454063665) (lf 62129454063665)) (lf 6442893323)) (node (node (lf 6912663591) (lf 1035937877941076026) (lf 6912663591) (lf 6912663591)) (node (lf 5302214727) (lf 1103503965503078436) (lf 5302214727) (lf 5302214727)) (node (lf 8523735135) (lf 855774096133701668) (lf 8523735135) (lf 8523735135)) (lf 9328918618))) (node (node (node (lf 13221601413) (lf 85769021243420) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1026932871938179148) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 8191029985643268849676) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375445)) (node (node (lf 117658348609670) (lf 9150611975841031946284) (lf 117658348609670) (lf 117658348609670)) (node (lf 69823216705583) (lf 8456585306) (lf 69823216705583) (lf 69823216705583)) (node (lf 1071983720075411622) (lf 765703198936973332) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 810742494416699403)) (node (node (lf 10805829783) (lf 1116994970222805046) (lf 10805829783) (lf 10805829783)) (node (lf 7896134315035445444742) (lf 1130494776001740822) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056437) (lf 1071939182069088278) (lf 2056437) (lf 2056437)) (lf 1035930178205564986)) (node (node (lf 466981) (lf 9150548933142830039098) (lf 466981) (lf 466981)) (node (lf 12396716473473078771788) (lf 1130500274902138922) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 3350935) (lf 6789194543922755797030) (lf 3350935) (lf 3350935)) (lf 136348770959456))) (node (node (node (lf 1207006483456303114) (lf 900818893063749676) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 12148170899) (lf 963886876946251860) (lf 12148170899) (lf 12148170899)) (node (lf 14967029918) (lf 6789149493632830849036) (lf 14967029918) (lf 14967029918)) (lf 3277151)) (node (node (lf 10330573028833030750228) (lf 837768493180338228) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 12349472928) (lf 136347898544224) (lf 12349472928) (lf 12349472928)) (node (lf 1630361895557480490) (lf 972881979022753812) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 837768496066019380)) (node (node (lf 1335331) (lf 116556688949302) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1130504671874973722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 6494001599448057430048) (lf 2007269) (lf 2007269)) (lf 13422641163)) (node (node (lf 783720904639398026) (lf 1035930177333149754) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307530437) (lf 1130522265537675312) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195163) (lf 7453376409769309945894) (lf 3195163) (lf 3195163)) (lf 136348502573176))) (node (node (node (lf 1433739) (lf 8412553061706957799468) (lf 1433739) (lf 1433739)) (node (lf 31339772698647) (lf 1026938369496268886) (lf 31339772698647) (lf 31339772698647)) (node (lf 15504023779) (lf 720658405899026452) (lf 15504023779) (lf 15504023779)) (lf 3211631)) (node (node (lf 711654513434574986) (lf 954862085505450036) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111478853827) (lf 1117024657439916144) (lf 117111478853827) (lf 117111478853827)) (node (lf 110621361578709332567638062) (lf 8191075027137100775446) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 1035926879670681652)) (node (node (lf 55528894341157) (lf 131948912312374) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849541) (lf 1130512368859136032) (lf 121509793849541) (lf 121509793849541)) (node (lf 2039929) (lf 747687703466000420) (lf 2039929) (lf 2039929)) (lf 116555346771979)) (node (node (lf 130303739125925) (lf 117661166977110) (lf 130303739125925) (lf 130303739125925)) (node (lf 122610110881991) (lf 1130534361105285182) (lf 122610110881991) (lf 122610110881991)) (node (lf 3375413) (lf 909820590197129258) (lf 3375413) (lf 3375413)) (lf 8412526031313100505116)))) (node (node (node (node (lf 1138823) (lf 954848888949997596) (lf 1138823) (lf 1138823)) (node (lf 7449468967) (lf 131954818138224) (lf 7449468967) (lf 7449468967)) (node (lf 8120901717) (lf 675616911396077580) (lf 8120901717) (lf 8120901717)) (node (lf 3260743) (lf 1071967769371410506) (lf 3260743) (lf 3260743))) (node (node (lf 945853788618670227) (lf 8855401020266358947884) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 34638576050203) (lf 1117010363788755030) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820014244) (lf 747687700647411732) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3383707)) (node (node (lf 120957017759884) (lf 9150611980239078457396) (lf 120957017759884) (lf 120957017759884)) (node (lf 8412670172896167501956) (lf 138000520839188) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507124990128) (lf 828744801788035094) (lf 132507124990128) (lf 132507124990128)) (lf 131950724382774)) (node (node (lf 126455045701766) (lf 8486421110491804434490) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731143) (lf 1130496976098770982) (lf 7449731143) (lf 7449731143)) (node (lf 14093884494345342271550) (lf 7969876235535350530084) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 136348770959450))) (node (node (node (lf 1630343) (lf 1080949679992864796) (lf 1630343) (lf 1630343)) (node (lf 16174686383) (lf 112158642536524) (lf 16174686383) (lf 16174686383)) (node (lf 14832803997) (lf 7010456379322219577356) (lf 14832803997) (lf 14832803997)) (lf 3490133)) (node (node (lf 5972877333) (lf 837768490630168628) (lf 5972877333) (lf 5972877333)) (node (lf 11732696719070564040734) (lf 125351439925344) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 62129454243941) (lf 909818389160312852) (lf 62129454243941) (lf 62129454243941)) (lf 954857688331354156)) (node (node (lf 12819095707) (lf 126457259802678) (lf 12819095707) (lf 12819095707)) (node (lf 119310502125765) (lf 1130507970141470742) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056439) (lf 6272631660065350516762) (lf 2056439) (lf 2056439)) (lf 102263910547514)) (node (node (lf 860217) (lf 102261695660090) (lf 860217) (lf 860217)) (node (lf 6107603027) (lf 1130512369530224682) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 7010591501604692099110) (lf 3244301) (lf 3244301)) (lf 125351439925259))) (node (node (node (lf 112711552966797) (lf 9150395803058917769260) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 1026937269984690260) (lf 1482805) (lf 1482805)) (node (lf 53332690018385) (lf 8191120057635816423436) (lf 53332690018385) (lf 53332690018385)) (lf 3391845)) (node (node (lf 50029725442067) (lf 1035937877538422836) (lf 50029725442067) (lf 50029725442067)) (node (lf 6644359235) (lf 1117018059967381604) (lf 6644359235) (lf 6644359235)) (node (lf 16175177901) (lf 999917870841004052) (lf 16175177901) (lf 16175177901)) (lf 918833289358835764)) (node (node (lf 11208532131) (lf 1035945568885194806) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 1130514567479771162) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523817079) (lf 747685506053357600) (lf 8523817079) (lf 8523817079)) (lf 112159514902604)) (node (node (lf 1417261) (lf 1116994970625966138) (lf 1417261) (lf 1417261)) (node (lf 1098997070630109380) (lf 1130507972423172152) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3522845) (lf 91266445082662) (lf 3522845) (lf 3522845)) (lf 900814493943431196))) (node (node (node (lf 1695879) (lf 109962706288684) (lf 1695879) (lf 1695879)) (node (lf 93696104730989123407855638) (lf 1117010363385856086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15504007331) (lf 891795194289242132) (lf 15504007331) (lf 15504007331)) (lf 3359091)) (node (node (lf 1286173) (lf 8486466143189543338036) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 1130491476795719692) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192058031) (lf 6789140491931134230550) (lf 132507192058031) (lf 132507192058031)) (lf 1080962875944468532)) (node (node (lf 99517413499013) (lf 1117018059967332406) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886822541) (lf 137999447556128) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905775325369) (lf 7010528450110397169700) (lf 136905775325369) (lf 136905775325369)) (lf 116557561708628)) (node (node (lf 130304007577741) (lf 126457259802720) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976533143) (lf 1130514570432561222) (lf 122609976533143) (lf 122609976533143)) (node (lf 3506485) (lf 8781623053369664536624) (lf 3506485) (lf 3506485)) (lf 837755296490635292)))) (node (node (node (node (lf 1204363) (lf 954848891365916700) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 954875279644983372) (lf 12819243183) (lf 12819243183)) (node (lf 136903762043081) (lf 855760899175251980) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260747) (lf 999917871512141912) (lf 3260747) (lf 3260747))) (node (node (lf 46732801187861) (lf 94565114265644) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 131948912312410) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 855774093314916372) (lf 57731273252903) (lf 57731273252903)) (lf 85771235541020)) (node (node (lf 4228128799) (lf 1080962875072053300) (lf 4228128799) (lf 4228128799)) (node (lf 1468229558850871362) (lf 138001997414420) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 974947) (lf 7453367393773962166294) (lf 974947) (lf 974947)) (lf 109963646165050)) (node (node (lf 319525) (lf 954865382027067450) (lf 319525) (lf 319525)) (node (lf 16040714443) (lf 1130507971215212582) (lf 16040714443) (lf 16040714443)) (node (lf 991345) (lf 909817291662245924) (lf 991345) (lf 991345)) (lf 126452897726560))) (node (node (node (lf 614411) (lf 1035913683316555804) (lf 614411) (lf 614411)) (node (lf 16174686353) (lf 112158642618444) (lf 16174686353) (lf 16174686353)) (node (lf 53332690034775) (lf 7010483400919983849484) (lf 53332690034775) (lf 53332690034775)) (lf 3424599)) (node (node (lf 729111) (lf 98962489393204) (lf 729111) (lf 729111)) (node (lf 105015844126878) (lf 126450951569504) (lf 105015844126878) (lf 105015844126878)) (node (lf 8121032807) (lf 792726996127137812) (lf 8121032807) (lf 8121032807)) (lf 1026915279751708683)) (node (node (lf 14966841503) (lf 1080976068271767606) (lf 14966841503) (lf 14966841503)) (node (lf 14497161414) (lf 1130525562327777302) (lf 14497161414) (lf 14497161414)) (node (lf 2056419) (lf 7453232287984164061210) (lf 2056419) (lf 2056419)) (lf 116561655455828)) (node (node (lf 58827831894059) (lf 1035930175722487866) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916691) (lf 1130525563669954602) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 828753596270444582) (lf 3244303) (lf 3244303)) (lf 126452293746699))) (node (node (node (lf 7527046286980976582794) (lf 963864884029079596) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387137825643986964) (lf 1117009263874277460) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332689952801) (lf 7453313345080875483148) (lf 53332689952801) (lf 53332689952801)) (lf 3539301)) (node (node (lf 85232590831888008332066826) (lf 7896125296833490157620) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 1117018060370149476) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 6125012669280108625942) (lf 1957999) (lf 1957999)) (lf 963869285632622644)) (node (node (lf 11476983971) (lf 117656200593462) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1130534358689366042) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 87967910199328) (lf 8523800679) (lf 8523800679)) (lf 1117004867103031372)) (node (node (lf 26941055082509) (lf 112163608838220) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 1130525564609478712) (lf 52232775721031) (lf 52232775721031)) (node (lf 3457321) (lf 8781650069469870669862) (lf 3457321) (lf 3457321)) (lf 8412490002516081475612))) (node (node (node (lf 7600842271574581133446) (lf 918828888426643500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3825655861) (lf 117654858498134) (lf 3825655861) (lf 3825655861)) (node (lf 57731139264549) (lf 999881586956746772) (lf 57731139264549) (lf 57731139264549)) (lf 3506547)) (node (node (lf 18143888187405) (lf 98962489688116) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 1130500272888872972) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080995317645164718) (lf 6789149499130388987926) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 102258474139659)) (node (node (lf 810742502000967812) (lf 131948912394294) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062970472097464460) (lf 1130500274499485732) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1121531563521802424) (lf 7010555471708161441828) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 117654187327499)) (node (node (lf 1062946280693907596) (lf 13422805088) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571222) (lf 138002265931850) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3424567) (lf 882806687403638840) (lf 3424567) (lf 3424567)) (lf 1116978477548355612))))) (node (node (node (node (node (lf 548899) (lf 918844285615964188) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 126457259835494) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 138003608223824) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244351) (lf 1071957873766760504) (lf 3244351) (lf 3244351))) (node (node (lf 1204243) (lf 8412670155297269645356) (lf 1204243) (lf 1204243)) (node (lf 466997) (lf 1026938369899003990) (lf 466997) (lf 466997)) (node (lf 1603338648727093284) (lf 738678302235164692) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424633)) (node (node (lf 121506840682651) (lf 98964502954036) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907840311429) (lf 1130534357749841932) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584211025) (lf 8781397859094644441110) (lf 7584211025) (lf 7584211025)) (lf 6040240139)) (node (node (lf 1026919682631049348) (lf 918844287629230138) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5436465223) (lf 1130514568150859812) (lf 5436465223) (lf 5436465223)) (node (lf 2007277) (lf 7453313358275015016484) (lf 2007277) (lf 2007277)) (lf 117656200593419))) (node (node (node (lf 1597603) (lf 9150548916650155622428) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 963882478899740748) (lf 12819226791) (lf 12819226791)) (node (lf 136354006204616) (lf 7231799293808627335180) (lf 136354006204616) (lf 136354006204616)) (lf 3178833)) (node (node (lf 86871553228934) (lf 1080958476085887020) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 1080990361923141722) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 972867685371379732) (lf 131407143297191) (lf 131407143297191)) (lf 85771235835932)) (node (node (lf 4228112407) (lf 1026922976333217846) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 1130488178931875862) (lf 127007486189767) (lf 127007486189767)) (node (lf 679987) (lf 8191327228716233981974) (lf 679987) (lf 679987)) (lf 102263910252602)) (node (node (lf 466983) (lf 8412679170193105797178) (lf 466983) (lf 466983)) (node (lf 62128917192781) (lf 1130525563401519142) (lf 62128917192781) (lf 62128917192781)) (node (lf 3219847) (lf 1071946878650482724) (lf 3219847) (lf 3219847)) (lf 131950724382816))) (node (node (node (lf 1155085) (lf 1116978477951549468) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 8486466160781729382484) (lf 3959873587) (lf 3959873587)) (node (lf 105785658223678075989245982) (lf 7969732107153134878732) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3473755)) (node (node (lf 466977) (lf 98964502659124) (lf 466977) (lf 466977)) (node (lf 12752191664) (lf 8456585312) (lf 12752191664) (lf 12752191664)) (node (lf 1630363545429098570) (lf 972878680487821332) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94567329153068)) (node (node (lf 10805829789) (lf 1026937269984591926) (lf 10805829789) (lf 10805829789)) (node (lf 58829979623499) (lf 1130494776270176282) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 7453223284083444187168) (lf 1728691) (lf 1728691)) (lf 13422878816)) (node (node (lf 102816082665643) (lf 1026922978078392378) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531272257522515988) (lf 1130512369932877872) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277079) (lf 7969849215037097885734) (lf 3277079) (lf 3277079)) (lf 8456585227))) (node (node (node (lf 1433745) (lf 94566456148012) (lf 1433745) (lf 1433745)) (node (lf 134152768102564) (lf 1080980467258097748) (lf 134152768102564) (lf 134152768102564)) (node (lf 6913040483) (lf 909804097522712588) (lf 6913040483) (lf 6913040483)) (lf 3457387)) (node (node (lf 102814874558611) (lf 8412670159695316156468) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 1117024657037197418) (lf 1613893) (lf 1613893)) (node (lf 69826438324303) (lf 7010483406417541988374) (lf 69826438324303) (lf 69826438324303)) (lf 98965375418420)) (node (node (lf 3557138469) (lf 8456454198) (lf 3557138469) (lf 3557138469)) (node (lf 1495239061920104516) (lf 1130504672277626912) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712130791) (lf 6789149506826970382372) (lf 16712130791) (lf 16712130791)) (lf 116557561413716)) (node (node (lf 97318390292645) (lf 117661166682198) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215052822) (lf 138001460625470) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3506477) (lf 8781532978078582079530) (lf 3506477) (lf 3506477)) (lf 7896017197248293535772)))) (node (node (node (node (lf 1204357) (lf 1117002669220626460) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 131954818023530) (lf 4228243499) (lf 4228243499)) (node (lf 8120901719) (lf 138003608305758) (lf 8120901719) (lf 8120901719)) (node (lf 3162439) (lf 8781560015069509140550) (lf 3162439) (lf 3162439))) (node (node (lf 12013723795) (lf 8412679162496524402732) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 1080981565830152278) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260004) (lf 87966299193364) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3187075)) (node (node (lf 120957017759898) (lf 1080962874132398132) (lf 120957017759898) (lf 120957017759898)) (node (lf 8412634141899923931268) (lf 137999715434516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7583965233) (lf 792716004769005590) (lf 7583965233) (lf 7583965233)) (lf 9328918582)) (node (node (lf 10847144912193109418018) (lf 109963646058554) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6375989323) (lf 1130525563267301412) (lf 6375989323) (lf 6375989323)) (node (lf 8523735103) (lf 7305793448880598712356) (lf 8523735103) (lf 8523735103)) (lf 7114276875))) (node (node (node (lf 13221798021) (lf 85770363420700) (lf 13221798021) (lf 13221798021)) (node (lf 7583703085) (lf 112157300359244) (lf 7583703085) (lf 7583703085)) (node (lf 1558297154224209946) (lf 6051225687487578062860) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391829)) (node (node (lf 963857191810515078) (lf 1026915281496997932) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823216672815) (lf 131949851967578) (lf 69823216672815) (lf 69823216672815)) (node (lf 1108012517094375590) (lf 792724797103849492) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 810742500255236140)) (node (node (lf 12819112095) (lf 102263037575222) (lf 12819112095) (lf 12819112095)) (node (lf 8486430125394151096454) (lf 1130496975025029142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007267) (lf 6051252716781923729434) (lf 2007267) (lf 2007267)) (lf 102263910383674)) (node (node (lf 860197) (lf 963872583295090746) (lf 860197) (lf 860197)) (node (lf 1513271053890756686) (lf 1130504672948715562) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 3449251) (lf 7969786164642314584102) (lf 3449251) (lf 3449251)) (lf 9060728928))) (node (node (node (lf 1207006484530044938) (lf 7822230229749414133804) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 12550824099) (lf 116554675732564) (lf 12550824099) (lf 12550824099)) (node (lf 14966964382) (lf 7453232280287582666764) (lf 14966964382) (lf 14966964382)) (lf 3318163)) (node (node (lf 1269787) (lf 837768493851426868) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8855473108646722584676) (lf 1597507) (lf 1597507)) (node (lf 13355938164155175485482) (lf 972886377069330452) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 109963243479092)) (node (node (lf 2885984291) (lf 117653784674358) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 1130507970409906202) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007253) (lf 6789149504627947126816) (lf 2007253) (lf 2007253)) (lf 13422911594)) (node (node (lf 837765199746654346) (lf 1080966172667363386) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510599237829) (lf 1130525564072607792) (lf 121510599237829) (lf 121510599237829)) (node (lf 3277083) (lf 8191246172719034187814) (lf 3277083) (lf 3277083)) (lf 136347898544139))) (node (node (node (lf 1695883) (lf 837764095804915756) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 1035945568885227606) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 738672804676943892) (lf 15369789635) (lf 15369789635)) (lf 3285391)) (node (node (lf 837756402579759242) (lf 963869282344288308) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125907571876035) (lf 137998104690700) (lf 125907571876035) (lf 125907571876035)) (node (lf 110621361578709332299202606) (lf 720658410730946582) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 98963160465419)) (node (node (lf 99517413499043) (lf 136347495694390) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713566560397) (lf 1130514567882424352) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121032793) (lf 7969741127546529169444) (lf 8121032793) (lf 8121032793)) (lf 1080980466318344203)) (node (node (lf 130303739125901) (lf 13422559322) (lf 130303739125901) (lf 130303739125901)) (node (lf 122610110881943) (lf 1130512371275055172) (lf 122610110881943) (lf 122610110881943)) (node (lf 3391797) (lf 828759095439196208) (lf 3391797) (lf 3391797)) (lf 8486313007608072929308)))) (node (node (node (node (lf 1204359) (lf 8412670146501176623132) (lf 1204359) (lf 1204359)) (node (lf 7449600047) (lf 136352864649336) (lf 7449600047) (lf 7449600047)) (node (lf 8120967257) (lf 738667307118788620) (lf 8120967257) (lf 8120967257)) (node (lf 3342663) (lf 118754235842640) (lf 3342663) (lf 3342663))) (node (node (lf 3557007381) (lf 9150548925446248644652) (lf 3557007381) (lf 3557007381)) (node (lf 1414164371814629418) (lf 125351037239386) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1892455) (lf 765702099425329172) (lf 1892455) (lf 1892455)) (lf 3539327)) (node (node (lf 1302559) (lf 1026919679543509044) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 138001057775636) (lf 1630279) (lf 1630279)) (node (lf 132507124990128) (lf 8781478923887937257494) (lf 132507124990128) (lf 132507124990128)) (lf 9060728886)) (node (node (lf 126455515504774) (lf 918836585679126586) (lf 126455515504774) (lf 126455515504774)) (node (lf 7449862223) (lf 1130500274633703462) (lf 7449862223) (lf 7449862223)) (node (lf 1040505) (lf 8191237164420267802660) (lf 1040505) (lf 1040505)) (lf 9060728922))) (node (node (node (lf 106507) (lf 1116978477548699676) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 1026932873683042380) (lf 11879686289) (lf 11879686289)) (node (lf 14832738461) (lf 7453178237092054122508) (lf 14832738461) (lf 14832738461)) (lf 3539285)) (node (node (lf 270359) (lf 109963242815540) (lf 270359) (lf 270359)) (node (lf 96114251522628260181950494) (lf 1080989262411497568) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66527500755045) (lf 972868784883023892) (lf 66527500755045) (lf 66527500755045)) (lf 94567328858156)) (node (node (lf 14966579355) (lf 13422805046) (lf 14966579355) (lf 14966579355)) (node (lf 118760746303684) (lf 1130512368188047382) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023651) (lf 6493992588950267789338) (lf 2023651) (lf 2023651)) (lf 112163608944716)) (node (node (lf 10920940896786848202788) (lf 1080966172667232314) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 6107619411) (lf 1130514568553513002) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 7231952430489609371686) (lf 3326221) (lf 3326221)) (lf 1080989262411497483))) (node (node (node (lf 6346382602072256233604) (lf 810742499382820908) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387139475112869924) (lf 1035944469373648980) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6510338137) (lf 7453277316283856453644) (lf 6510338137) (lf 6510338137)) (lf 3424613)) (node (node (lf 50031738724379) (lf 109963243241524) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 125352782151780) (lf 13356277955) (lf 13356277955)) (node (lf 15906676941) (lf 122052770775060) (lf 15906676941) (lf 15906676941)) (lf 954862082686615563)) (node (node (lf 11476967587) (lf 117654858416182) (lf 11476967587) (lf 11476967587)) (node (lf 113263389532298) (lf 137999044706330) (lf 113263389532298) (lf 113263389532298)) (node (lf 8121147495) (lf 7453250305681208459296) (lf 8121147495) (lf 8121147495)) (lf 1026932871938015243)) (node (node (lf 26941055131685) (lf 963882483865796684) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098999269653364932) (lf 1130512370469748792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178785) (lf 8191327237512327004198) (lf 3178785) (lf 3178785)) (lf 7822194192156302082076))) (node (node (node (lf 1433759) (lf 1035937877001551916) (lf 1433759) (lf 1433759)) (node (lf 93696104703966975552176150) (lf 117656200626262) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1035953273856082082) (lf 909809593067159572) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391859)) (node (node (lf 18143888236565) (lf 8855401024664405458996) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 1130493675819008012) (lf 117111747322053) (lf 117111747322053)) (node (lf 131957436235982) (lf 7969732112650693017622) (lf 131957436235982) (lf 131957436235982)) (lf 1116991672695062580)) (node (node (lf 125906229502117) (lf 125352782102582) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062970472097464516) (lf 1130534359092019232) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905708437720) (lf 7453250307880231714852) (lf 136905708437720) (lf 136905708437720)) (lf 117656804606038)) (node (node (lf 130303739076749) (lf 13422641248) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804116066455) (lf 138001997496390) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522869) (lf 1071953475720249392) (lf 3522869) (lf 3522869)) (lf 954848888547098652)))) (node (node (node (node (lf 1335435) (lf 963856088607408156) (lf 1335435) (lf 1335435)) (node (lf 16040468655) (lf 963882476886474828) (lf 16040468655) (lf 16040468655)) (node (lf 136903762026697) (lf 76972793430028) (lf 136903762026697) (lf 136903762026697)) (node (lf 3375437) (lf 8781650096957661364312) (lf 3375437) (lf 3375437))) (node (node (lf 1237015) (lf 1116987273641672748) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 136347495694426) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 56631493189671) (lf 882795691481792532) (lf 56631493189671) (lf 56631493189671)) (lf 837755301926486044)) (node (node (lf 6375612447) (lf 1116991672091082804) (lf 6375612447) (lf 6375612447)) (node (lf 1468229559387799623) (lf 138002265882644) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 974931) (lf 882787995705966614) (lf 974931) (lf 974931)) (lf 918836587893719098)) (node (node (lf 7046750245) (lf 9150539925943575281722) (lf 7046750245) (lf 7046750245)) (node (lf 14966972615) (lf 1130512369261789222) (lf 14966972615) (lf 14966972615)) (node (lf 991329) (lf 90166933454884) (lf 991329) (lf 991329)) (lf 126450683084811))) (node (node (node (lf 1155211) (lf 8855473069064303984668) (lf 1155211) (lf 1155211)) (node (lf 1080961229026328720) (lf 1117004866230616140) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 69825498701915) (lf 6125057699778824273932) (lf 69825498701915) (lf 69825498701915)) (lf 3490135)) (node (node (lf 270357) (lf 1026919677798301748) (lf 270357) (lf 270357)) (node (lf 12819308721) (lf 1117019159478976608) (lf 12819308721) (lf 12819308721)) (node (lf 7584161893) (lf 828755793682972692) (lf 7584161893) (lf 7584161893)) (lf 94565113888779)) (node (node (lf 8191210140627843104918) (lf 1117004865827602486) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14497161412) (lf 137998776467478) (lf 14497161412) (lf 14497161412)) (node (lf 2056403) (lf 8191102050933888303130) (lf 2056403) (lf 2056403)) (lf 117661167050838)) (node (node (lf 90067113590792198824411146) (lf 102261695709242) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 138000118644778) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 7969822193439333613606) (lf 3260687) (lf 3260687)) (lf 131948912394251))) (node (node (node (lf 7527046286980775231620) (lf 94564442882092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387139475112755220) (lf 116556689047636) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6510338081) (lf 828739302619283468) (lf 6510338081) (lf 6510338081)) (lf 3359079)) (node (node (lf 85232590957989897477251082) (lf 918833286473154612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 1117019159479009382) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929895) (lf 7010456384819777716246) (lf 62129856929895) (lf 62129856929895)) (lf 98962086723595)) (node (node (lf 12013854883) (lf 6443188278) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1130493677161185312) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800663) (lf 972865487422292000) (lf 8523800663) (lf 8523800663)) (lf 112158642372619)) (node (node (lf 1351106279510458404) (lf 963886881912307796) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232775720983) (lf 138001058168888) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195179) (lf 1071947978162110502) (lf 3195179) (lf 3195179)) (lf 774704906270769180))) (node (node (node (lf 10805715085) (lf 8412634126500250615852) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 1080981565830070358) (lf 66524279136309) (lf 66524279136309)) (node (lf 57731139018789) (lf 82470351585300) (lf 57731139018789) (lf 57731139018789)) (lf 3539315)) (node (node (lf 1279039888305635348) (lf 1026919677798596660) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111478853765) (lf 1130507969470382092) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407076245678) (lf 7305658333195195957270) (lf 131407076245678) (lf 131407076245678)) (lf 102263909990454)) (node (node (lf 1026919682631049378) (lf 136347495776310) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8707854107422429315212) (lf 1103483074781839396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905573990584) (lf 7453277329477995986980) (lf 136905573990584) (lf 136905573990584)) (lf 117657073090646)) (node (node (lf 1062944631225090188) (lf 1035953272043389028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076770979996205891734) (lf 1130522267282505802) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3359035) (lf 909828285167910968) (lf 3359035) (lf 3359035)) (lf 85770363125788))))) (node (node (node (node (node (lf 1161964990027153418) (lf 954873082634993692) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 4228259887) (lf 1080990367828803686) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 16845176912) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277119) (lf 999903577860980798) (lf 3277119) (lf 3277119))) (node (node (lf 1812111379) (lf 9150539918246993887276) (lf 1812111379) (lf 1812111379)) (node (lf 8120639541) (lf 8855464093750886432854) (lf 8120639541) (lf 8120639541)) (node (lf 125909316706469) (lf 747685501624123412) (lf 125909316706469) (lf 125909316706469)) (lf 3449251)) (node (node (lf 121506572230797) (lf 1026919677798645812) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 137998775795732) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584210993) (lf 6494019608349008805910) (lf 7584210993) (lf 7584210993)) (lf 9328869430)) (node (node (lf 1368103) (lf 109963645763642) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 134701180911652) (lf 6376005711) (lf 6376005711)) (node (lf 1941725) (lf 828752498369429540) (lf 1941725) (lf 1941725)) (lf 117657073336406))) (node (node (node (lf 7158066364012550996100) (lf 963856090620674076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 112156629221452) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 7453160222693544607756) (lf 52232909840411) (lf 52232909840411)) (lf 3244369)) (node (node (lf 963857191810515078) (lf 1116987273641721900) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576148527) (lf 126452293746778) (lf 34638576148527) (lf 34638576148527)) (node (lf 1108016365720846534) (lf 999889283538255892) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 85771235885084)) (node (node (lf 6375858207) (lf 102261695397942) (lf 6375858207) (lf 6375858207)) (node (lf 127008023060679) (lf 1130491477466808342) (lf 127008023060679) (lf 127008023060679)) (node (lf 1666396739890462770) (lf 972859989864153110) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 102263910301754)) (node (node (lf 860199) (lf 8486466146488078221370) (lf 860199) (lf 860199)) (node (lf 1513262256791076940) (lf 137999850209318) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 3252619) (lf 6789167522324991524902) (lf 3252619) (lf 3252619)) (lf 136348502524000))) (node (node (node (lf 42334217805837) (lf 810742494550982700) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840499) (lf 8855401042256591503444) (lf 12550840499) (lf 12550840499)) (node (lf 14967029966) (lf 8191093036038052151308) (lf 14967029966) (lf 14967029966)) (lf 3490139)) (node (node (lf 729121) (lf 900822192135553076) (lf 729121) (lf 729121)) (node (lf 12752191648) (lf 1117024657037197408) (lf 12752191648) (lf 12752191648)) (node (lf 1630363545429098538) (lf 999900278654697492) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 98959670804491)) (node (node (lf 10805813393) (lf 1035944469373550646) (lf 10805813393) (lf 10805813393)) (node (lf 58829979607107) (lf 1130496975293464602) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 7969732118148251156512) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125357748445284)) (node (node (lf 102815948431523) (lf 1035930175990972474) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531270608053633044) (lf 1130514568956166192) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3408153) (lf 8191210143922015158310) (lf 3408153) (lf 3408153)) (lf 9329164394))) (node (node (node (lf 1695889) (lf 7822257251347178405932) (lf 1695889) (lf 1695889)) (node (lf 34638441930791) (lf 1117009264277127252) (lf 34638441930791) (lf 34638441930791)) (node (lf 7181475939) (lf 8781559983183671934988) (lf 7181475939) (lf 7181475939)) (lf 3506539)) (node (node (lf 102815008776339) (lf 8486457135990288580660) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042086981) (lf 131949851967594) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438324271) (lf 720658409120333846) (lf 69826438324271) (lf 69826438324271)) (lf 1026919677798285323)) (node (node (lf 6778363941) (lf 125351037239350) (lf 6778363941) (lf 6778363941)) (node (lf 1495239061920104460) (lf 1130507970812559392) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712130775) (lf 7010510435711887654948) (lf 16712130775) (lf 16712130775)) (lf 116557293027412)) (node (node (lf 97318390292621) (lf 117661166731350) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748167) (lf 1130525565012131902) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522861) (lf 909820588586516522) (lf 3522861) (lf 3522861)) (lf 810733700873879580)))) (node (node (node (node (lf 1335429) (lf 109961632792604) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 13422805098) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769429) (lf 1130534363252768862) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211591) (lf 999907975907491910) (lf 3211591) (lf 3211591))) (node (node (lf 14161207443) (lf 8486466138791496826924) (lf 14161207443) (lf 14161207443)) (node (lf 16644513972) (lf 117656200757334) (lf 16644513972) (lf 16644513972)) (node (lf 1099004218327990436) (lf 972865486348091412) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3219847)) (node (node (lf 990879889489084556) (lf 1116991671688233012) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670170696942895236) (lf 137999849668628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507192107185) (lf 7969822184643240591382) (lf 132507192107185) (lf 132507192107185)) (lf 9060565046)) (node (node (lf 95668720124038) (lf 7896125300132025040954) (lf 95668720124038) (lf 95668720124038)) (node (lf 7449731147) (lf 137999715991588) (lf 7449731147) (lf 7449731147)) (node (lf 8523604031) (lf 7453367401470543560740) (lf 8523604031) (lf 8523604031)) (lf 131948912263179))) (node (node (node (lf 1237127) (lf 1026906483659112476) (lf 1237127) (lf 1237127)) (node (lf 1369155862660497452) (lf 1080976068271931468) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1558295504352788506) (lf 6125012663782550487052) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424597)) (node (node (lf 2214780949) (lf 94566456573996) (lf 2214780949) (lf 2214780949)) (node (lf 11732412989545260630046) (lf 136347898544218) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1108016365720617126) (lf 828753594659684372) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 109962706640940)) (node (node (lf 14966595743) (lf 112163608428598) (lf 14966595743) (lf 14966595743)) (node (lf 8486466154191170060422) (lf 1130500273559961622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007251) (lf 6125039693076896153626) (lf 2007251) (lf 2007251)) (lf 1080966172666970123)) (node (node (lf 466993) (lf 102261024571450) (lf 466993) (lf 466993)) (node (lf 1728595) (lf 1130507971483648042) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 8191147093527231856678) (lf 3383707) (lf 3383707)) (lf 8456503307))) (node (node (node (lf 9887797121271134789642) (lf 7896017206044386557996) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12550824083) (lf 1026937269984641108) (lf 12550824083) (lf 12550824083)) (node (lf 122609909481630) (lf 7453250294686092181516) (lf 122609909481630) (lf 122609909481630)) (lf 3514795)) (node (node (lf 32437673631771) (lf 954873084245606452) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 9150621013826612281444) (lf 4765294659) (lf 4765294659)) (node (lf 16175177957) (lf 972888576092618772) (lf 16175177957) (lf 16175177957)) (lf 109963243511860)) (node (node (lf 2886000675) (lf 117654187327542) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1130511268944838682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007221) (lf 7453232291282698944544) (lf 2007221) (lf 2007221)) (lf 131954818023435)) (node (node (lf 837764100167843978) (lf 102263037968442) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9003002018649834406084) (lf 138000521297968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3440925) (lf 909818391173873702) (lf 3440925) (lf 3440925)) (lf 136348771008632))) (node (node (node (lf 1302663) (lf 918844286689706028) (lf 1302663) (lf 1302663)) (node (lf 65425170161687) (lf 117654858448982) (lf 65425170161687) (lf 65425170161687)) (node (lf 15369789603) (lf 747680004065902612) (lf 15369789603) (lf 15369789603)) (lf 3309935)) (node (node (lf 837755303000948874) (lf 963869282746941492) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 117111747289283) (lf 1130485979237498892) (lf 117111747289283) (lf 117111747289283)) (node (lf 110621361574202983892762670) (lf 6272631657866327261206) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 98965375500340)) (node (node (lf 125905692565667) (lf 8456503350) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849485) (lf 137999447359520) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121032761) (lf 8191102056431446442020) (lf 8121032761) (lf 8121032761)) (lf 116557293273172)) (node (node (lf 97318390243469) (lf 13422805082) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804250415303) (lf 1130525565414785092) (lf 135804250415303) (lf 135804250415303)) (node (lf 3424565) (lf 972874282441506864) (lf 3424565) (lf 3424565)) (lf 8855247889082935050268)))) (node (node (node (node (lf 1335431) (lf 8486457122796149047324) (lf 1335431) (lf 1335431)) (node (lf 11879702699) (lf 954875277631717452) (lf 11879702699) (lf 11879702699)) (node (lf 119311441764553) (lf 747674506507747340) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195211) (lf 1071975465952673872) (lf 3195211) (lf 3195211))) (node (node (lf 5704491029) (lf 963864886713696300) (lf 5704491029) (lf 5704491029)) (node (lf 1414164371814629402) (lf 126450683084890) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029942616135) (lf 792723697592205332) (lf 61029942616135) (lf 61029942616135)) (lf 810733704162213916)) (node (node (lf 2214846491) (lf 1035926877456089140) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 138001460477972) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175186096) (lf 8191210135125922136086) (lf 16175186096) (lf 16175186096)) (lf 8456159243)) (node (node (lf 1035923583015338118) (lf 9150503897146556252218) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 1103483074916057126) (lf 13893198023) (lf 13893198023)) (node (lf 1040497) (lf 8781532974780047196196) (lf 1040497) (lf 1040497)) (lf 9329164378))) (node (node (node (lf 221195) (lf 85770363469852) (lf 221195) (lf 221195)) (node (lf 16174686381) (lf 1035940072937799756) (lf 16174686381) (lf 16174686381)) (node (lf 121510263619740) (lf 6051252709085342334988) (lf 121510263619740) (lf 121510263619740)) (lf 3359063)) (node (node (lf 5972959255) (lf 954862082686631988) (lf 5972959255) (lf 5972959255)) (node (lf 12819325103) (lf 1117018059967332448) (lf 12819325103) (lf 12819325103)) (node (lf 7047274597) (lf 999890383049900052) (lf 7047274597) (lf 7047274597)) (lf 94564442800139)) (node (node (lf 12819095703) (lf 963882476215304246) (lf 12819095703) (lf 12819095703)) (node (lf 118760746303684) (lf 1130514567211335702) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023635) (lf 7453223280784909303834) (lf 2023635) (lf 2023635)) (lf 116561655423060)) (node (node (lf 1400875) (lf 102263037837370) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 138000118448170) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 7305739406784581795878) (lf 3162383) (lf 3162383)) (lf 125352782102539))) (node (node (node (lf 7526974222789667537028) (lf 109962705944620) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387139475112869908) (lf 116555346870356) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 53332690018337) (lf 7969786150348663422988) (lf 53332690018337) (lf 53332690018337)) (lf 3457381)) (node (node (lf 50031738740763) (lf 1117002670831239220) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 9150666049822886068324) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 5903651740395191353366) (lf 15906676909) (lf 15906676909)) (lf 954862086377865268)) (node (node (lf 12013838499) (lf 1080981565829988406) (lf 12013838499) (lf 12013838499)) (node (lf 112163810721930) (lf 1130525562596212762) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147479) (lf 792721502327144480) (lf 8121147479) (lf 8121147479)) (lf 112157300195339)) (node (node (lf 26941055131661) (lf 112163608543308) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098999269854716100) (lf 1130514569493037112) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3227943) (lf 972868785957175334) (lf 3227943) (lf 3227943)) (lf 774704903854850076))) (node (node (node (lf 1695903) (lf 109962706370604) (lf 1695903) (lf 1695903)) (node (lf 1515577) (lf 1026938369496318038) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 82468740972564) (lf 1876069) (lf 1876069)) (lf 3424627)) (node (node (lf 18143888236557) (lf 9150548929844295155764) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 1130494775330652172) (lf 125907840344261) (lf 125907840344261)) (node (lf 131957436235950) (lf 8191093041535610290198) (lf 131957436235950) (lf 131957436235950)) (lf 98965107228724)) (node (node (lf 125905692565637) (lf 1080990361923141686) (lf 125905692565637) (lf 125905692565637)) (node (lf 990904631520952460) (lf 1130494776941264932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905708437688) (lf 7969759141945038684196) (lf 136905708437688) (lf 136905708437688)) (lf 117653784674315)) (node (node (lf 792728653582860428) (lf 131954818023520) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571270) (lf 1130525565549002822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3359031) (lf 8191210153817619808312) (lf 3359031) (lf 3359031)) (lf 963856087936057372)))) (node (node (node (node (lf 1597579) (lf 8412679153700431380508) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 8412679180088710447180) (lf 11745452199) (lf 11745452199)) (node (lf 119311374647496) (lf 6051207673089068548108) (lf 119311374647496) (lf 119311374647496)) (node (lf 3440973) (lf 1071975465952804952) (lf 3440973) (lf 3440973))) (node (node (lf 5838921751) (lf 94566456442924) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 8456503386) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029808136231) (lf 891802890870751252) (lf 61029808136231) (lf 61029808136231)) (lf 109961632899100)) (node (node (lf 2080595991) (lf 954865381221548086) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504854511682) (lf 16844980244) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 974899) (lf 8191246163922941165590) (lf 974899) (lf 974899)) (lf 954865384912748602)) (node (node (lf 3825606695) (lf 954865384040333370) (lf 3825606695) (lf 3825606695)) (node (lf 16040714439) (lf 1130514568285077542) (lf 16040714439) (lf 16040714439)) (node (lf 925793) (lf 8191327236412815376420) (lf 925793) (lf 925793)) (lf 7114326027))) (node (node (node (lf 1269899) (lf 1035913684658733084) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 963886874530332756) (lf 1466419) (lf 1466419)) (node (lf 69825498701911) (lf 6272631652368769122316) (lf 69825498701911) (lf 69825498701911)) (lf 3359067)) (node (node (lf 5972959253) (lf 98963160481844) (lf 5972959253) (lf 5972959253)) (node (lf 12819308705) (lf 126452293746784) (lf 12819308705) (lf 12819308705)) (node (lf 8121032805) (lf 828759092217905172) (lf 8121032805) (lf 8121032805)) (lf 1080958476085461003)) (node (node (lf 1318945) (lf 112158642372662) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1130534358420930582) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 8191183115727181119514) (lf 2056371) (lf 2056371)) (lf 13422878810)) (node (node (lf 90068884478223274941366282) (lf 1080966172667281466) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 1130534359763107882) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 8191183122324250886182) (lf 3293455) (lf 3293455)) (lf 136347495776267))) (node (node (node (lf 1216014783430770698) (lf 1026915279751790636) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 1098979476296319140) (lf 1026937271729553492) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288977) (lf 7453340366678639755276) (lf 6510288977) (lf 6510288977)) (lf 3457383)) (node (node (lf 85232590957989897410068490) (lf 918833288486420532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 9150666050922397696102) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574827) (lf 8191048005539336503318) (lf 69826572574827) (lf 69826572574827)) (lf 98965375369268)) (node (node (lf 15235080355) (lf 125351037190198) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1130494776672829472) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800631) (lf 999887085186564128) (lf 8523800631) (lf 8523800631)) (lf 963886874261880843)) (node (node (lf 1351106279510458380) (lf 116561655103572) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232641372183) (lf 1130534360702631992) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375405) (lf 7453277332776530870314) (lf 3375405) (lf 3375405)) (lf 810733698457960476))) (node (node (node (lf 11879456909) (lf 9150503889449974857772) (lf 11879456909) (lf 11879456909)) (node (lf 466999) (lf 1117010363385905238) (lf 466999) (lf 466999)) (node (lf 1603338648727339076) (lf 738675003700232212) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 1035926877187555380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571875973) (lf 1130512367516958732) (lf 125907571875973) (lf 125907571875973)) (node (lf 1974385) (lf 7969741119849947774998) (lf 1974385) (lf 1974385)) (lf 13422878774)) (node (node (lf 1026915284114751620) (lf 8456585270) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097415308) (lf 1130504672546062372) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056379) (lf 7969786163542802956324) (lf 2056379) (lf 2056379)) (lf 117654858416139)) (node (node (lf 1062946280693858444) (lf 1080989268317175908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061472918) (lf 1130525565817438282) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3440955) (lf 972878681561825336) (lf 3440955) (lf 3440955)) (lf 900822190524940316))))))
set_option maxRecDepth 524288 in
private def p27525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16542c982970bfa17fc34986870bd617ec12a827102d206740cc8695091a2b4a34ac52b0a6615dc5f482bd179d164e790855f048a14ec29982970bfe180c343860b0bf61a5413881870316240448b859309b612a2480c901087a242a790c2450a5614ec2c08f2315d20a047928919052e17f434985eb1e413c963e38f251e4e3ca4795cf1b01622c5a794c5e90b0615fc15f8f19826603b408980451e162c9c05e8f189e4f2d3458482bf017a2d02792c52b0a7e0982791c24504fe14ac29f857f052e17f434985eb1e462f4c5a5813305760984112821b12322e645e0819904a93c8e295853b0b020a3448c8f2184aa058c0b4848d15a93c7e4b1897f1e3b10f44b446858d0e1a1278dcb4d0bd22cca78ccb070bd22c2278bcb310bd22d2a316c6910c593c5612182569e270d645f148618afe21b445782a910c13c4612182549e1f2f8c1c78bea917f098445f4f0d8b3a2b122f4c1310bd13c2e05a80b116163ac45764f09968e130c5a9419f968a067c5a54f078a3213da782c3a108993ba61c8838d1dd13c0e2bf813705753c0609982ba9dff3bfc7808aed01ea2bc2780c0fb01ee2c2277fcb0b168203e45794efd961a02bc5944efb8a3213e277cc4f709fa13fc1c0822e9def3b9c5b04ef584523a7a2ecc11516c2045c08c8b470bd22cb2274c5bd0bb2017c274818c9de702d459b4ef1816a2cd2777cbb51c7e2eca773c0b5165920ae74d81850afe3bbc0178137057e0aec035807904422e4c05285e9168a2d7c2c1802306b22c3c0868b9f01ea130c41584271dcd3bbe0c28b2b1dda0afc5af4eed815e2c3a775c4c3173d3ba65cf8e3f17393b9e2268ba48b53017c2d480a09dcb1a4c2fe4ee39c7e2fd2770c44d17b53b7e5cf849f17e53b765a28b53093e38fc5a84e958a4e3a543284edb8b162aaa76cc4e109ba2aaa76bc02900a93b561ce8e3a9da7137c5534ed18b6e1a342d84ecf80560162766c57f1396137c4e3483d8afe2a944e480d510793b2e1c7839317e516ae30a805f0b561702764c5bb00bd3b1e02f831b0b763b1633f86109d870e64228431f85a20f7c18f4ec1893e0c6a75fc02103a13a361c7839315f72f1c71f8bc48faf130c1688427069d17a601f8e8c8b8738fc5fb434d8afe17a2117c22f00bd061674d834d030a170a2f4c12d057516961ec8446830b3ab40c282250062160c2bf82bf0576063c0348077022a04ec09980250296054c08783590b4a2d8c5a48afb16f62eac5e68bc701ee109c0ec87d68b4b17a475f85a503aa075c57a4ebf83522e122f4c583021e2be45bc8b4716c22ed45dd81db01ee109c3eb434d844a00c473e834c8b873af409682ca8b53170c33f85ba845f16fc11785a90bd13aee2618b369d7300dc01c8b46869b0d34745c2250b9b00c40c7434d8b02089401e8eb703f23a6c0078021004a3a7475e806300ee045409d805900aa0d641ad80f3069a04dc75c434d80423a7401c820f1d763a2c0d48b49179a2f1c0448395084e130c1a685cd01b516961078039071e130c0df85a50bb93a2e5a18b8d1d162e1275ec2251d3d3aee2c082251d6e07e42bf82bb00423a740128077027604dc1ac8b2f16522c9459b8b3b03aa130c213889a9d732cb45d58b4717762ed410480371d1702241ca84271d153ade2bf815b03a13ad624a831e9d6701d40378e7c9d63040c7524eaf8d1e172a756c5810afe07ec0ff804104423aae0aa81d09d373a6c5ef80c11645169e1ad8e3f06da2fe45f88c09059e168430d8c0e8b430e14091805f0b6e16ec2d085a70c4a18441d3843b06313aa62e58ea78d1e16e230dc399089917362e6866d0c353a962bf8ea3807e03b2750c57f0576086c1654e9f8afe0aea74ec1331cf13a6e15f8b75017a2c8a74ccba91d2f06845e84e958d2619ca0c2c57f00820612749c57f1d23086c15d4e8d8afe3a320c2c221039905f60be800f03093a3e01f8e8d811603c2745c0db0b9616962d285b900bd3a2607a8b229d0f0e441c68e8597f238fc6014e838afe01bc03882ba9d0339f45c84e7f8062089473ec153031d39ee008802502f539e62bf8e77807e03c273ac39d089939ce2a682f508620f3a0afc15d02be151a738c09f031633fa737c549083a15d2736c0d501f917b634885ec9cd715241db841907a117de34985f69cd30ecc1e24e67813e09ca33bc6770a4d173e2e7862f8d0e18ba31fc5490aed16be2d7863f085139963158e638d2618fa730c0d50531397e2a485748b5b18ec21485ad0c85397629386430d0e19da72dc62b0c6f1a4c31b4e598afe0a7c150824d0395395e2e785ef8d0e17ba72ac23b046601ea729c1610446072a728c5630816393e04f83e09c9b14ec2968e2c9c97087c0e54e498a96122c2c383ce9c8f0ec41e14e45801a008c1854e4382ae05541514e41853e0a8c02081550442072a1a8c2db06a138fe021839705b60d62151c57f054538f60318067089938ee1f984489c73019c03b814882b3055c0ac85469c6f00cc1cb832a9c6b159c223457b8aca15ea2bec5490af938ce2bf89ce8c1b1834718c68d0c490ffe10e84fa86a3010c1cb835087f30ffc29b83f8889704bc0a44447889601dc2234e2f82f205c4013452f8a7a14bc716c4350b1138ae34186538d22194a714c345085d389e1dc83bb004d38960ad821f032d388e21d83b50851) (q (ReplayFast.packedGroup 6 0xd641668e3f0b7619fc3088f1f16be3b045b54f1f855e01a403b8137072a045401b805f0b7a19b43038f2106aa0d6c2db868d0c4a3c7c5f2845b074d3c8608a8f1f1dae2f8a78fc59105260ac2302c57f0c0a2d9a76dc4c3136518165b682930986109c4d942af855e181276bc4271c67130c76d4921855e04e4302cb2b034e2cf2157c0b51dae0abc79044e9871e0e4c71942af8b6a069c5ac819b034209b4108811500ee01d42bf803712422d8c5ae814f052624b415786050c0e19fc33685d709d2063478d8b749243066c0d081a504da04bc792807512420a4c5bd82c316ff2eb44018b7e924315fc78f89209e433b5c7188075016a3b5c1a68f208d2304bc09d8b668ceb1a4433a85269e4b069c6064f23829e0a4c0e981bc9e43069c5b94f1f8afe24b421e89229daf02d45af812f174a3ba403a834d173616d45a28037022a01dc034857f1e3e2ea427c84ff1dae2e4c0e681d3046e2e54103822e9daf01d405a8b5f069a2e6c10680771e3e2ea427c84ff025e2e9477481451dae2e5416180b917313b5e2da8b45006e04540318069045e074c0eb81d515ee3b5c5bb4f1f816a2d7c0978ba500ea02741a68b9b0a6616d45a2857f0a7a164478f8b93052624b44db8427173e027c71f840113593c7e05a8b5f025e2e9403a834d173616442da8b4500ee01a42bf81d1004a05541ac8b77173e109c4b2826917320b0c0d48b949e3b06840d38bce9e37125427e4f1981ee012278bcbbf10062e42785c4fd17a12c2e27e84a517e91906299853d007200ec5b08bb51dde38fc1ef8401176e116c3bd45b58c8204a42f485b5016a2c2a101c20d04062f0a77ec07700ea0e2c1c78bf7181e3bb625284fc9dc3130c5ff4eb7842a2efa75acbaf04d22eb2756c07700d22e1471f835917060b341ef831896f321b47598b78832f01dc03a806f00d22f8c71f835917c2009416683df1d6a065a740c07500de3a02755c0b516e93aa624a81909d4f116c1d64ea1816a2dc274ec0b1161539f61ca8e869c672db471f8b6a96bb2d844018b5c9c63069c5f446418bd204a43204bc1816a2d9a5c0c00700be3a9c2d14b7b8afe2dec5d580411d552d2e10e84fc96832d045ad480382aa200a5a0c293177d2c561ac8bc69613182430a41e7807a15fc0f381cc95db3b4402f4ad382aa05ea4b1c29300be3aa406c492780be0eb471885b6922f087428848bf97560a4c5e1486d8082067a430c2ed1c5d200e2bf804103ca073a2dac0b10b691f1e14980d88f8b16744fd47c3876a10ec215471188762ae2335c0310d29067e2bf819e81db00fc2bf80ed0b06044c02285e91e16190658385b5817a2c9a1a0c6090b6906fe01e807f03de3b5a0cfc15b043e0742057c1bf015e02f458440af837e04fc2c1857f007e19ac057813501da044c0228f0a815f067c32081bf0cd60d0478f80af164119ae2f4866a8e1f2cec2c88b3e868317a41a0866b817a2c1a2edc219031d0d062f4826d1dda0aa4152813f05920b1c13b870f0a5614fc34a826312320d0443081651df90d06387869504da0aa4122822b046e2b9c1a08ad502d212f412a81b509df17c433885da868314ac29d8581091906fe0cf86410e1e0a942c1852b0a7e15fc38882a705522aac3e387c50f860b245a085e9164e09b45af8219032a3adc34a818f092a2d841318b5d004200940a5891902ca03bc07888af037e044c03b823700a617741ac84f914761a3c5b68b75068219ac27747c3833e190438785810f862c242f481291cf23ac4583802115da09a41368b15161e0b0c0c7821f1626200c58847c38f8617a413f886d058602c478b486d81622cbc0d88b3c900707ec0eb88608f8719040cf82a90b0614ac29e880314c60f4445f87c310da027c0958b249007067c32082a91006026448c828d119b3c3457448bf882e283a436c19f0c821c3c05587c3013e2c92401c52b0a7e09845a5827912311c46401896312fe067c320870f0e222c242f481291cf22c1c01080b9162a25a4161843d16262c840d0844d161e01e40c74711833e190438780b101823c5c161871112c625fc2f481291cf22cbc01081a1165625a40c7843d00f2113459d480396822c2c2f480b1164d1f0e4aa82a9151d1c3e3e182a90e1d1c465a481b116b11a5610c8e7c8c8315fc719859913790a5e0d48b42833f15fc14b89270e2209fc0cf8f1b169a2f4c58b80af0c820b0c5b346418afe23342c08bc305921a540948eb1170207fc0b2886c833f0a5c2bf8711119a249c13f880302660aec112821b0c82067c5698bc103322dfa401c57f0b062d2c58482bf021a025440147118a5614fc1308f2b0c8315fc14b872d1e523c9a14bc5830afe0a5c3888f2b0c820afc45f85e91e3122fe15e88bf0452240441548bf92c625fc2bf82bb02763c745ab4641852e14ac29f88bf1e560a5c2bf8285169604cc78f82bb00f23b8214bc2970c82067c13f8bd2833f15fc48b82c1025a0aec1128e9d033e2d2274ec12d058214ac29f8e9d1d620984010800d1d5a05ea569c27f1731245e74182cb1d42086c099813716962c941358e7d168924060d08b488d2b00fc2c0857f04560b2409480f11d620084006817b03f607440d0821f173519067958f27007e3ca214bc52b0a7e098c13f82968bfb166448545938d22190214bcf210abe0914295853b0b02) (ReplayFast.packedGroup 6 0x181630285b5055e21b475c82ad022a02842e2805f0b721a3c2e5829301b2000c7734ed78b6a0abc4368eb9055a045405085c500be16dc346862500ee01a45db8b6116122eec213845b176a0e9c58cc35b06a918162da82af10da3ae415681150142171402f85b90d1e17742e5806300ea01bc03480f30c0a3bfc78582931dae037c0008087037a2c640e9802b00a93c2e5b080f516213a761ad83a68c0b181409c8b691d3a2c9a5b4c0f5016a2c1a302c0a101aa181407a857f163e2c8c590845b0b22270a302c2af10da02842e282a5055a16d475c811500ee01d4037806916ea2d845b88ed70c0a2da416b83589dcf16d4157886d1d720ab408a80a10b8a017c2dd867f0c2201d40378eb69daf017c2dd867f0c220b3c75bc31b1d6712540ca4e8d96762c84581808901f20362743c2af10da16d45c4c0af1e122d6a5b1c4c3069d2c26157886d1d0d184e08a812b025e2cb45dd83df0b22109c22245c5841a3ada274c5bb0cfe184416680251d520c6a050c0a1055b0e441c28c05025e04e45b780b51671028603b807509f213fc27e8495055e16d44368eb9022a01a45b180a1177a301c106805f0c4e16ec1d4867f06b618441aa831b05a23002050cb6300ee01d427c84ff09fa12542da82af10da3ae408a80690c4e2e2427480a1063a0c6c1ef82cd05a20d6459b812b16d9028675c811500ee01a42bf86110c2619fc33685bb0b8a017c1068b61168e2edc09583a9165a0d6c04483df06aa02845da82ad054e109c4db44e980ee0454157886d0b6a3ae403a84fd092a2d8c584812f09d22eea584cb8900ee0454157886d0b6a3ae403a84fd092a2d8c5b084e9841a017c2e08b0909d12e2603b8115055e21b42da8eb900ea13f424a8b63171213a4308867f0b76017c1068ee689d30c7418d83d905a2111c2744b8980d201dc08a82af10da16d475c807509fa12545b18627052e13e427f806f1d4e06b434a8b888c4f189c314867f0c1218442e0831b00be0b34168820d1d030d645da492788b6249a5b1c29716c63a045b3812b166602e41618bd29d030a5c15e812d026e2d965b280b9164d2f3e3488be7025a2dc25b1cb63087204ec5bcc0b51e412d8e14b8b6317ce0af40628bda96c701dc03a84f909fe13f424a8b79026e02d45b14b7980ee01a45f2845b075a189c33f861106360b341688f1296c704fc14b85b5027a2cc615e8b15818a2cc214bc297162a2f0c096813716c602d45974b15852e01dc03a8581162a3a3477d8bd0962b0abc4368297175616d45a4829300ee01d42bf8b15178a38fc5e38eed17a22d36261858d139d0d1e10682930006001406f834703852c562da82af10da3ae414b8bab041a045402f85bb0cfe184403b8069179e2d3418d82cd05a22c525a6c07700ea125424b8f0a831f0d64012818e935b0f7c2c889ac852f01dc03a85811df63cb42da82af10da3ae40c28921052e1a445b38b4d17d62ebc5f3812b16663b5c0cb4297855e06147968e81072a0a5c1644395871e0e5214bc12f055e3a0414b85911d6606a45c642978b6a0abc4368eb9030a248408a805f0b7a19b430382b1052e06a45bc42978b6a0abc1498eb3052d3a0615781a91d0113a603b806917fe38fc1ac8bf7059a0c6a1cac4e9072a0e4c09785c2871b38fc5ff4197822a0e3402f85bb0cfe18440cb4f2f87be16a2796c13f055e01dc03a8b8f09f206141644ecb9d962fe41c58c029e432f9c09c8b329dd316dc02f4ee797763a1e09c8ee6971f160428c49218406081c5d742af855e04ac5c78b5f0b6a2d1401b8f21022a24845d28ee900be16dc346862500ee01d474384f909fe3a9c5d04b8f971e24847924f278282110a5c7cf271d0e0abc09585b50342066c0d38b7316b22f3c03b807509fa14ec299857f095a2e3c6038e3f1006116c6008bbd084e3ca614989ae9e4f0abc09b8e30871b0e341c88be31c7e2f82790c2af026e3c841088e309e430abc09b8b9b041a081c5c98b9510062e9c0d68b769d0f0abc09b8e871e333c64109821517353c665d4821117d53a1e157812b026e248403a80690afe3c645d48b7517d6303c7438bbf03a205540cd8b909d0f16d45ad8037022a3a1c02f85b90d1e172c03b806905263a2406c80dd0006109c6018e3f06aa2fe41ad85a118113c661578137124216d478c8ba517ce2d5c7908bbb05263c9c1c783930b87170c5ff4f279e422eec0a785b516ae00dc08a807700d2017c2dc85bb0d1e19fc2ee86110386130c5ff8e3f06b22fdc1668ec09e4301d4034857f03a23c7e0aa819b17193c66157812b026e0b241ca85b5022a01dc0348f19015e2d1478f8eb9168e3c2402f84c31c7e0d642dd8edd16a20b3433f861106353c7e2da8b439006066c5a14f19872a0abc0958137022a01d403780690afe00dc02f85bb0b7a19fc33686110c963c7c7908f1916ce2db45b08591084e0744222802107b202a278cc395022a00dc02f85bb0cfe184478f8f210b7a19b432585b70d1a16c4157813700ea01a42bf8f290b223c9c2138bb5039a079c0e98f1916013ca601b807500d215fc5d781cd03ce074c78c8afc9e4f0abc09581150886116c5db85b500ea160c0f3810f028220b2790c07700ea01a42bf833f06b2009416681d117263b047774f1f80d201dc157813702560e5408a803700be16f433686071e42))) (q (q (ReplayFast.packedGroup 6 0x38fc4d684e70b961a3c2dc84e500bd139e06d80dd01120a4c59943958696065c09c813b031e02842bf84e7072a181471f84e596123c3c14989b713661394755460597f23b2c1c48ee2872b139c1a5807500ee0abc050819702761f1c09c818f0b6a21b475c811500be16e434785cb0bba185c1ca8b071c7e170404480df05262f022e0cb33166e0d1c5b144e7935a065a1a5c07500ee0abc0cb8eed0c25065e05082af10da01dc03a819706961f1c09b8aee8697065c157829701420e340c785b510da3ae408a805f06960af409b870e869716f4336864b0b721a3c30b85cb1d7204541a580dd01b6000c273829317c22fac71f8b6317c5139e2de866d0c962ebc5b08bbb177e1644221845b176d0d2e08a834b072a18142bf8293160e26dc4d98e3f0b223b821cace8916e90d2e5d78b6117762efc2c88f26832f0abc050838d0b6a21b475c811500ee01d40cb87d70c5204dc30487c70b82017a0c7c0a10b6a0abc4368eb9022a01dc03a806f00d20d2c096812f029a1f1c09e838d00be16f43368607072a063c71f84e705262c5c1568bfe962f0a4c2bf8b4c962b2cec2138b3689cf303c2138e84831f2fdc213818f17e50e562da82af10da3ae403a807701420d2c09687c7022a04bc1c6805f0b6e1a34312806909f23bb427f8bf717ea109c1d48b1917e50d2e05082af00ee01d4273813b02721f1c1a586131c7e3bb458480b507292c2659f838f166d184e09c86128f8f1f1c106820f17c23bb45f547c790da2ebc5d98eed0b890d2e1a584e7027204ec05085b5055e21b475c811500ee01d402f85b90d1e172c2ee87c71c7e3bb44d68b0901b2000404481c31d762cfa584c4e7135a04ec21c829316f22d9a4d6c2af10da2c245b047c7966a2ecc5f080890f8d0d2e273813906961f5c4d68395872a2dd24d6c0a1135a0e241c78ee31de526b6742838318110d2e273813902760abc43687d706961a462e28b148697139c09c87d701aa03cc05085b5055e21b475c811500c601a402f85b90d1e172c2ee8617135a2c1c71f8b1716ea1a445b6834709860d2c0e0835b008e074c02d8af2962f04e45b44b0796d603d458d49ad855e21b477b44e789ce26b47508b3a935b139c21386131c7e3bcc5b646138142184a3ebc2af014201dc03a8eed0c273bc45b544e7855e02841c6886d027a16d475c8115026e0534149820d00be184c2db85b90d1a1a3c31285cb0bba065c06c80010386139c5fb8c0f1c7e3b82273c5b5055e21b475c811500be16f433686070142139a1c6c07700ea1f5c73e8bf71dfa0e323ebceed17ee0e1c5fa4613855e21b4050813d026e053410685b51d72045402f85b70b7a1a3433686250c0e065c3098b7101ea2c82309c14d041a0a4c273c4271d0a0ab62c882b0832f0284157807700ea13e477684ff17ee2dac7538bf4829b2f845f38e3f084e2f8a09eceef084e2eea050c5b5055e21b475c811501420ab409e8b5b168e3b5c107805e827b053405082af10da15fc2738197135a26cc09e813b175e2fac30984c317c504f627381970afe26b44d989b70fae028418a85b50a7614cc09e8e9b09c6129c4d849ad8fae05344d6813b0d2202d459949ad89ce1f5c15680a10b6a0abc4368eb9022a26b4583805e935b26b4273c7d7029a028418a82af10da14cc29e813f025a04bc5e78baf17d6184c599840107be2f8c261842714dd065e0cb87d7029a0ab405085b5055e21b475c811516ca2c9c02f8b17062a14cc29e8401027a139c74d4b278fae053414b85b5055e21b475c81150b721a3c2e580db01122ccc5988b2696cb1f5c0a682ad014216d4157886d1d7204544d6805f160e2c5e09d8b15975e083c5f54b07855e21b42da813d15df3a6c1078ef6935b05344d6843902762de434849ad8fae0a5c2da813d057a2d9405a87d7055a0abc03b807500de01a459d842709d22cda3ebc14d055a02842da82af10da3ae408a809d026e3c845d78beb041e017c2dc868f0c2e184c3eb8be28c2716d4157886d1d720ab408a814d01422fac5d7820f00be01dc03a806f00d213a20cbc14d01420c542da82af10da3ae4299853d01aa184c09f812b025a04bc5e78b3308022ebc5f583df041e29bc261819689cf083c5968bbb07be29bc2738a748c27184c09b8297057a1c3e5b280b51629184e0a6860596ce03d458b414d855a02842da82af10da3ae408a85c500be16e42dd85bd0d1e19fc33685cb0c22192c76b8605025604bc34a814d0c2603640438089160d184e097812b055e21b42da807700d22d041498613165a2eec5da83df06b20b3418c46959d7215fc34a89b701be0224387469596820a4c5968bbb0b220f7c222414d81e616d4157886d1d720ab408a80a10b8a017c76b8605025e04ac2dd867f0c2216e434785dd0b960a5c03780d51dce2e4434a89ad15de074c0de8b8d029a2ca2577c07700c601a42c1858100aa016c008802b06b20dd24d6c53d0a660c54200857f1d1a2c144d68aee972314f42998315080215fc02280f91d1a2c8c4d68b06971b16d4157886d1d7206f40e0814d17222e342618eac9dcf14f42998315080215fc5df8b2d135a2eea76bc2ad01420abc03b807500de01a474384e989d20d62302c5b5055e21b475c82ad022a02842e2805f0b7a19b43258605177e2edc5b08ed716122eec2c8845b0885) (ReplayFast.packedGroup 6 0x18940268bc106da079c0298515107e10f441d883d07562e8424f8bf49077137c2708ecd01aa20ea1cace9b17d504f62d38baf1d0207045df8b93042604f41c6804300f20d541ac835b059a0e52740c0a11d3d169e1c680430b4e01e4100835506b20d6c1668e8310da3a02741c38d0086169c03c8359004a15fc7418217039e0704299838d1c7e14ec258804306b20b5c1aa8e990b2220fe2c185810afe0dfc28a8053107e03544e789cb09ba2742741c38d0086169c03c8359059a0d541ad82011d0304f41cac395176d169e0e08bd70b4d2fbe43685c505612f5e4368bb71cfa00dc09185c500be16fc326866f177e16445c88495179f00c40ca4b918a0a13b22d3c1c1054a3c64299838d1c7e14ec25880431cfa048c01b85810afe017c2db868d0b62169c2c88b91039a07440e9802502aa0d5c1ad8bcf01aa273c4e584dd13a214540f3804d17812f3e1ad81d300be16dc34685b10a6614ec2588581009e2f040f380530a2a20fe421884109ba20fa5e0caf703362bd25c8c591038239f401b8123054a3c6402f85bf0c9a19bc09e8b93093e13b42828bb68b4f010c01b80a10afe2efc0e681d103a600941ab835b0b4e0134582460d80be16f4336860705610e360e084271cfa048c01b838d0402017c2de866d0c0e2e445da860d17c6089410d870e972301ac0cf82170e1d0e3621381c1180639f4091803705662ed4107805f0b7a19b4303838c971f116c4e1438d814215fc1c68aef85762f8a159c57f056518362138c03071b0a4c091820f055907061c681c1008638fc1cd835506b22fdc1ad82cd180a2bbc1c284f909fa13fc24a83a90c1a0c6a0e0c38d03822bbe10e82270b432f340d08ba483830e3460280a10afe07045778bbb171e04842d04b8f871a2ffc050857f16f216825c6c38305a20c6a5bcc4fd092a0e0c01b820d00be16e42dd868f0cfe172c2ee8611068e0c6c5fb8eed1e4a2e92577c38d0afe010457741c1871a2ffc60280a10afe07042d0c2bb17cd07061c6839f17ee0b44033806d0706168401b812116d22eec106805f0b6e16e42dd868d0d1e19fc31285dd0c220c6c24a84f709fe0ea41ad834506ba0d7c0e08bef1606074c7674b698afe2bbe0cf8aee962b0e44763438d871a089c10e820100f201ac213870f1c7e0d541ac835b059a2c525b2c62507512c5658a8ba1164f06845e44b15872a2c065ce89ad83422f12387cbc70b8306845cf438d8142160c2c0870f09f20e3402183550b820d621c6c70f09f216841c68427014215fc5f18bfb171e0b044d68b6d08b61c9a4d6ce831ca91c3e1c6842707361c3a1c6c0a10b0616041c6804307360d541ac84f90b83006416b8b6500f50e361c6820d164e109c09185a1006e2c545fd8089070e017c2db85b90b761a34347867f0c4a172c2ee86110bae03642e084f909fa13fc24a8b3117e63bb45cf826d029e06322e0cbfb070e01b40398067073e2fcc58089ad03790e3621385c1071a010c1cd801906b12c9e01785a10142160c2c0838d041a2c9c021839b06aa0d6403d84f905ae2d963eb837e964f109c091803717f60e1c02f85b70b761a3433f86250c222c9c27c84fd09fe12545988bf31dda2d365cf81a718012cc61c383ad08760c72593c037084e2fec091838700be16ec33f86110b721a3c2ee85cb0b6e1a34312802f014201b4033839f17e62c040de89ad01b202140018b0986322c1e1ec80a69603052c002814f06363aa45cf49ad81e6160c2c081d3135a015402d802b06e926b65fd83870b0616042bf837b1602011c4cc843d074d181607a8b1c871b109c2e08613071a3bba2e0c57f176a0ace020819f0565168630285a116762c1c5f380b516e20afc05c8bda8b43170401b8b0900860e6c1aa835906b60b344d6820104522f942d0814c935b1604584804307360d542c1835905ae0dfc00c89ac961317042138605162a2f8c05a8b6d057e02e45eb45c1884e15fc14985c1002e004c00c807100e607447404605814215fc3028b070c522f9a583c57f05262eec020819f04462bbe0e88f1f1749181601785c115de18140a64aef884e00bc2e0870f00860e6c1aa835906b60b34577820104520e545f24aef8b02109c387804307360d542c1835905ae0dfc01789ad814213e403d87d780fe1462387c0a10afe2f8c314c229057518161148f028b83109c2bf82930b8204f4020819f044607440aa86050c2715fc304c04104460744012839b06b118161578b9e8b830a4c1c645b5895a13f21c6c4270142160c2c0857f0696010c1cd835506b20d6c01282cd05ae0dfc1c68395176e088c0e84395806e16821c6c57f0402081c03d81d100fe2eaa1a5c57f176a01040cf8223056707445cf8155055f066c5c24297934210fc4d7419790da2eda0c7cc0f07be2cfa08ac53d0a660c542008baf165a2eec5df83df0b2229d2050c2af0b6a01dc03a80a1022a2d4471f8eed1d0d045605082970b6a0abc4368eb9022a01dc03a818f032e04ac096812f0f8e0e3402f85b90b7a1a3c33685cb0bba185c30383951dda0e5471f82b30696170404480df0526139e5f384e59c662f8a1a5cb3f06962faa159cbaf165a2eec5df859105660b0c75a4395966a2ecc5f0834b81120a4c06f4197831e02842da82af10da3ae408a807700ea15fc0cb813b02721f1c1a583950c26)) (q (ReplayFast.packedGroup 6 0xe34025800703ce2ebc16082bd16c203145d6400781b204f41d0839507320e0457c800715ed0e3606c813d07420e541cc8381176a2e7c003c213000d012e168835f009616cc33f86110719272e1ce8bf4935b00c410c807a8b6b14ec29985b481b304f4050861b01b1052e1138efa81b304f4050814b01b120fe1138eec907714ec299821d09fa39d4256470f8142052e1c0844c81b3052c09e80a101b21c3c58b8bf31daa0e7459b845107d602ec5fe470f81b21c3a394c219161613e427f83ac8e1f04f40508605089918360d38c068c0b0e741d08bf881b304f4050844d029608343068b170e1e0a4c03c8031006e048402f85bb0cfe18442dc868f0b963adc01b800301b203cc3028e3916d91c3e306814b162e2d32306c13d014218347828c028b6b08742da460d8296083401b812100be16ec33f86110b721a3c2ee85cb027a0d1c1c642ad874230220a5c13d0296028430d414b827a02840a7814b1cea3b2a0a5c2ad042a048409e80370142017c2dd867f0c22052c4368bb50bae2ecc76a839d165a11441f5860781762ee22ebc2d10719169e050844c871b169418c414b855a0854090813d0386001c0a5813d071a168e0508b9d1daa0e74595845107d602ec5d1438f979602ec597438d814239d44d6414b842a0484069c70f006e02840698b95029601e4226414b808215fc0e8815503522dda069c05f0b7619fc308849f171a2c9a003c041006e017c09e80a10afe085c40181e7039a07440e9814b000e39d45f985b90d1e168c2db868d0b6200dc0698afe800f00dc02f85b90d1e168c2db868d0b620e340cd8b9f000e2bda1c6c5b90d1e168c2db868d0b6200dc5c28af5000f0b4400380488387085401b812100be16ec33f861101422ed45c9834317663b541ce81c316590d0e24f8b8d176d0ab609e814f177e01040cf8ba903823a5a0e1c451011209b41ec85a883832efc020819f1752066c78b414f81423c120a6c20704222e520a1c26d0b5104f60e0813d028605340028be7055a0e32002c03702420a4c002814f179906362c0857f0a1214544e884e31399053e0d88c0c800b38fc6078bf70726083c02f85b70d1a16ec33f86110bae053c01885bd0cda181c2dc868f0bba189410c8c051d6e083c02182cd000a0d5c0e1835b17de137c1d4414f981e083c5fb8393014214ec299857f174a12c40a7849f031a1ca418e826d07b202ac59d414d827a050c5dd8043033e2e940a68043042e2da20f3c21703cd050e0e0813d17fe050c5f38343071b2e940c282bd05822f6c0628b70868704f4156c14d043702847494143838204f4607814310da2c5c5dd4143838204f4607838f006e048410a805f0b721a3c2ee8ba502862eec2618293029e070a0a1c13d174a0704607838f006e048410a805f028605360d08bcc828701042dc868f0b4616dc34685b1027a00dc2bf821703ce07340e88b0303a6052c069c04d00920d0c003c0d3000d04f609e81c1071a086c1568395041e39f4091803700be16dc2dd85bf0d1a19fc32686250c2219bc0a18185178605345f284eb8b4e142415884ea8287070473e8037024604f41c682ad072a083c02f85bb0cfe18442db868d0c4a050c2ea8e3f0afe3a044e78b8f0563010c15a84dd05610ad602182b4828700dc091820f01aa050c2eacbe5057a20fc0628bd88287017c2db868d0baa38fc0a1805f0b6e1a3431285bb0cfe1844021850505630eb41d4843b06b60c641668356855b048c01b8293041a39f402f85bd0cda181c15682b0856b0c6c18e82cd08763a741ab42b19cfa083402f85bd0cda181c2dd867f0c2216dc34686251c7e2fe460485a70561086e0e0838d027a183415a8395008601e41ac82cd040238fc73e8123006e017c2dd867f0c2220ec10d8b01162a127c5f58b94907707041ca814d1d822e6a15ac04300f20d6416682011c7e39f409180370526017c10085330a7612c4091857f0b7a19b4303883b0b220ad44e5818b173a125c5d3483b8b7a19b430385bb0cfe1844299853b096239f45d48bf91076110418c483f85822dba306c13d038218341c68e3f17222c0441f8e7d006e048c1ca820f00be16ec33f86110b6e1a343128e83093e14145984e83972a2e6c5f5c82b035e2e625c8c1c11cfa00dc091813d0c1a0e54107805f0b7619fc30885b70d1a1894299838d1c7e14ec258857f107e3a045c889cb139e13745f58b8f97c20b045c78b6a97d7127c7538b9b05822d7a5c8c0370246083c02f80d517222faa740ce3f0b4e2f565f082c1057a2dac0628bd4972316dc34685d51722050e5f081430582116c5b54beb97360b0415e8b5f018a2e625c8c5bf0c9a19bc107849f172120fe050857f05762f920a1cbe10582050c5b5460d83820e3409e8123006e0a4c106883f0b2239f43064bc185ae01fc1bf483f975208342998e3f0a7612c473e805f0b6e16ec2de868d0cfe19b431286110c0e38fc5fc8e7d1076169c604483b8afe272c0c582b48b4f010c220843d06320e9c166835b06ad04f6050857f0b4e04f44368baf044a0aea09ec5a7027a20ec1108217107b2e6c0d08bc2907704f40e085a7072a0e34021857f03a2055441d8f190412084c5ca8b77057a06ac5cc483b808615fc0e8802506ae0d6c0aa81cd03a614cc71f853b096239f409180370b02017c2db868d0b62) (ReplayFast.packedGroup 6 0x38c45cd4317870e0e0c2e142b382420c5c1058007006e02842bf8b011e32017c2de866d0c962c5401982b3174a2ea42c889b70f2e110c149845b17262d7c10b8347810201ea159c0370242017c71f85b90d1e185c00380370afe273c1598293136e06941a38b6315fd0d1e30a82c317bd0ace71f80330b7a19b432585b90d1e185c0908007006e02840e083470b22110c4f78453162e085c159823906920e945564b179dde2ee41a4833306ba2ec24e7c5b90d1e172c2db868d0c4a04844e74b158a7614cc2bf8bf717f212c42c88aa7136e2aac3ca84dd05262ab45d9821704712c060908007006e02842bf85b5043a13e427e803309fe08e45808ba517260834149805f136e261c2db83270d1a2684312843f07592c06090803704222bce02f85b70d1a18940d381a5181a2f7475382c316e508e62bf8041039a08e403d4aef8102052218bc20b000e00dc036807907020c5c5f38be1024638fc1cf8be31e320e5402f85b70d1a16c45778e33175d2bbe2bf81e7039a2bf40e9835f009927365b18349175e0d7c0f38afc862f0e041058007006e04844e68f1900be16f4336864b062e2bbc5794aff8b222ffa1a3cbff17760d240f3835f160503762dc868f0bba172c09080371d0a07041a380dc95e704841c08ba515ee2ea2577ce3f0b7a19b432585b90d1e185c0908381000e2bbc06e8af315ef164457ac45908852bce1c0807900da001c01b8af281bb16e434786170b9604841c0806700da001c01b8e8503820d24149835b06ba0d7c06e8bf1160a03cc015805695e72da45ff8b63177511162c8844495df16e434785cb0b6e1a3431281210702273e00380370006037c06d81a503360a4c5bf81c105862d740a08a9f1532137c1d64317800e15fc5fb8b9d17f216444db8293062d2736090838100f201b401b857f07360e7c5f98b9d0422017c2db85b90d1a1a3c2d885cb0bba185c34a8349068e2ecc0f381cd15fe074c02646958422019c036803706b60d741af8bed15fe079c0158bb31e4601621a5c121006e0d1c18bcbb30336200c5c1420b800e00dc29d8533062a0e1410585b51e3212c418b8be717360e54091849f00be2a9c55185b70b76137c346867f0c4a18441d6843f06810c5e18a820b0b6a3c641c28007006e0334050812100be16e42dd85bd0d1e19fc33685cb0c22192c1a083d90696020418b804306b20064011807b042e029c34a43178b7619fc30885b90d1e185c29983150a7612c41c28007006e0c5c18d89cd1dbe127c1a48b6306be2e4c0f38af6939b16ec33f8611070a001c29983150a7612c418b831b1752126c608431785a20c5c5ff8c03069f1644553434b870a0c542da85bb0cfe18441a085b90d1e185c2e585b70d1a189409085330a7612c400386150696010c1aa835906b60b341d48ed906350d2e1c28315000e00dc1a5831b1dbe127c1a78ba516be13747534615800e15fc6078b750382116c794434b800e00dc00182d1062e036c5b68141152d0d0618a8319063a0b3416880d91dbe300a105c385062a001c01b853b0a660d045f38b9b0246082c1ca8f190962127c02f8aa7154616dc2dd84df0d1a19fc3128611075a10fc18e420b870a001c01b839b17c60b441058b8d09362fa2105c60f0c221a3c33f86170b760d2402f835f04162bf40f38bae86830e1418a8037014204841a08f190746017c30a83d9069600dc090805f0b7a19b432585b90d1e172c03c806d000e033434a8b6910060f7c594819b165518562dd867f0c2216e434785cb0b6e1a34312812100ce01b41c28007006e028418c831d059a000c1ab80df01b60d6c14980f3074e07040a0849f02922d7a1a0c12100f201cc0368385006e02842bf834107b2185402f820d04222e945c983df03a22cac01080a68c2b0d041ec839b070a02842dc85bb0d1e19fc2e58611132a0c6c4e3834b80e602aa1a0c39b024201e40368385006e15fc4e4805f041a08441a58b9305a2079c0e6831915ee074c30a835f068201324e4c5b90b761a3c33f85cb0c22265418c49c7938e126c5d283df1655271e60683df167926560908007006e000c16880df05260d2a09ec2291df5001e09e80a1000e11324c9c2cd05a203645fd45d98afe045c15d8b66841f0b045f240d980860d62003c0d9027a0e741d0800717c2083c5e281850bab06845ce420f81b204f41ce8bd5000f036409e83a1000e2f941078bc9030a16ce0d08ba0841f036400385d481af16641d6400781b204f41cc8079014215fc57780d701b204f41d08395000e0e742c0857f0986273c10789c709c214444e6420f8a7614cc25340d7827a0e6403c80d9014215fc5778381006e036409e83a1072a001c10780d700be06362dd867f0c22175a003c13d07420364003818d10da06145d7418d827a0e842c080070a2a03641ca8399073a0e0429d853309620e3406980d70426127c0c68b94842715fc76689c881a7034c104c20904262e521c6cbab068706845c9400780f20364050857f000e21b415d8bae800f036409e83a1072a0e641ce838100f201b401b853b0a6612c41c689930b66001c0f38baf17260b0410983430bb216aa003c0d915fa001c160811715e516ce2c18581008a0d7c1bd85b2932715fc5da8edf039a3b3411b89c88b6715fc4ca899909c6264a1c6c0d9027a0e0401b80d701aa)))) (q (q (ReplayFast.packedGroup 6 0x14cc29d84b10b021454003831d068e06845d28b9b17520e64149818d1dbe084a1a3c3150a6614ec258857f172a22fc5e8849f13610c760028007068e06845cd831d17510d1e5e1831d17a1082678c82091d35034e002807900da15fc056838d03a2009418a803700be16dc3468625068e0d2c1d180d3075b06845d4434b86ae0d6c1d485091d310d1e5ca82e983362dea056c079014215fc1d080ad041f0aec4d740ad80f202842bf82bb0159070e05080791d3d02b61d080050b420e6c03c8005107a012e0028037029a017c2db88030d1a125431284f709fe11641d640058142070c10c8005070218340568b0b1cfa012a056c60d07020e44025c44d180900160e182190142012c0028121041e1762002c1c3043202842bf82bb000a012c0e1821910da001c0568b0b17ca181c5db857f05d102b64e580ad176e06ec5f284e5063b15fc1498591136d06ee60480ad873e2fd2002c1c3043202842bf82bb0096070c10c886d006e0014056869100be2f942748037038621b410c804b000a02b4348805f000e15fc0dd82e9852626dc2c88c08815b13f45db849517ca264c1068ec6800b012c0e1886d006e02b40e0869100be2f942dc868f0c2e012c0e081c310da001c01b831d000a0e64156829717f507061d08c04815b012c0e1886d000e02b20ddc5bd0cda192c0e1886d000e14ac29981c10b22110c22e859d16c22abc1618576815b15fc5f2834b176d012e0e182190062001c01b80a10afe02b40dd8121023e17641608081135e2ccc03d845107e600f4021872517c22bf45f180cf009506ee0dd81c30142086474f41bb815a070c05081bb05d20d1c3038be71cea2f82303c86d000e028422684e489cf2ecc1f983eb0c0e2cb2272c57f17ee2eec6078e3f05263b6c5ff4347907e169c5fb42e9806e02b40e1821903761f1c02f85b70d1a1894436800705d2139c5d7839517c238fc27242e9815a070c10c886d0062001c050857f107e1ca45f08bb308b60a4c5b58725068d06ee05681c310da00dc05081bb05d21a4402f84e9089a2f9a274c5b90d1e185c0e1886d01421134002c007006e303c5dd8005052e2ffa174c3150386086443685a717ce001c2bf8bbb16f20a4c1748bfe837702b40e1821910da00c4003803703761a4402f85b90d1e185c2738baf072a0a5c5f1804309d1139e05681c3043221b40188007019a02842bf84e7010201ec39287970b222d02273c5bd0cda192c21c81c310da001c2bf86150b2226dc221829308b62d820ddc0ad038608644368031000e00dc05085830b0213e427f84e703762d9c040807b007a010c57e837b17c6175e1af8752837706ec49344e78386086405684fd092a13e427f886d0062001c01b80a10afe139c040807b00861c943cb88030556017a273c315000e00dc2bf84e7139e2d8402f829310060ba6392898706aa0d64174833889cf116c753878b0c4d02b60e18219014215fc15d80ac852f0b445b141958afe0a5c4db40dd846e0162056c0ad01ba04844d7839d17c1037605681c310da265400380dd175e2f841ca8e3f073a139a06ec1c310da2654348803700be16f4336864b015a001c2c0857f01ba2bdc0ca8293136626dc26f8511136906565dd839d176502b64ca81c3000e00dc05081950242047c4d7839516660e645f182d1139a186433f8611015906560e1886d132a1a44003803700be06542dc868f0c2e175c5f3839507322f8c16889cc8baf070c43689950d2200dc02f85bb0cfe18442dc868f0b96065410c8031000e0c7414980df00063ada18ec86d17760e642dd867f0c2221b42eb8bb4832b26540e18007006e028402f85bb0cfe18440ca8395015a10e418a85330a7a100459983df14de0c742718a74832b00dc02f85b90d1e172c003857f032a0a4c4db80df0b22021c5914195838608645eb40ad843200c42ed81950042125405683d9063926560e1886d000e15fc1d0839f135e26544e4cbe117660d2c5fb49af8242048c5f34995806e272402f8995135e083457f49af838621b44ca89ae8377116c0dd49c9932a0e6c1d081c3043221b42db88030d1a125431284f709fe0eb44e48bdb036630324e4c39b135e272457fcbe903662f4a4e4c0070afe2724149843f136d26be5d681b3177926561cd83a1038621b401b89af132a017c16189cf96ce08345b049af838621b40038037132a017c0dd845b17ce08345dd41bb8afe26bc54f8a9903760aac5d74995838608640188eb3100716ec33f86110b721a3c2e58b8d063626545f141c3814215fc74881c28c1b0e041c2844d062d070e0e1860c8d2b00cc29d8533059a12a4198460d8c1a2e821a5c2930b1e26da105c49b180d070e105870f03862e6c10580a1089a001c01b839d07420e645f0839517c6127c1688b8d139a183c34786168387082c05081c307020e141c4838310763a120e1c20b0142070c22642b38082085c03d42af80860d520e1c121041600dc1ce83a107323c6402f85bb0cfe18440e18b9d0bae2e7a0e1c0370242017c2dc868f0c2e17742e58533074214ec1ce84b1073201cc00381c317e61a541a58348838700dc090805f0b7619fc30885b90d1e172c00380a10afe070c14980df136202140018089093e0c645838b3e838700dc090805f0b7619fc30881c10386127c4018b8d055d082e10583170566) (q (ReplayFast.packedGroup 6 0x17a4078802103a2083c10682111725083e168803b0006017c2dd867f0c22271c18c41bd80020e840038381168a0844001849b16b10226044818d80023caa044c21d000202842c1857f037a022406fcb55002b00fc75280f1002a063403d4089837a000405085830112037c41f8b51007e3a940c689ac81bf06f42da8e3f0112087427c84ff01be083401c8001014220ec003831700be16dc3468625041e2bcc5cf420f89fe000405783450751022610e81bd09f213fc27e849501be083401c8001070a169c003805f011216dc2dd868d0cfe18943088b3107522d5c5ff835b007e0d520dec0010742001c1cf839b0702037c106821d041e06f45aa85e904272ce40588b1e841f0004105cb510bd2082659a80b1163506f6000808916a617a40cfcb3701622c720cbc0010742001c1cd838100da02842bf808916a62ffc5cf81858bd203c459b808504da3cba06fc0df10da06120c6c07f0102044a0c2c001168e053e2f4813d965a049e0588b1081bf087400080a101be16d427c8033062a13fc11c8eef176e2e4c01d8383042239d40038af281bf0874000806d07360e841cf80df015a034c003821100760e0410e800100be16ec33f861101122d540e0820b0bd20c7c59c40ad800202842bf8b51015a2eca06fc001014215fc5a280ad1725034e00080a10afe2d4c5da80ad9d7e03c2044c001015e0d140024007824a049c59d85e916ad001601d800300be12542db84f70d1a13fc5b24003807616ac5c64001800e0014000800307022f2402585b2800f000c73e80010e1e3012001c0050006001c04481850159022600380a11de9001e00080d3006e000c002808910da248402f85b90d1e172c0cb8be50002001c01b829301be021c58f40d79dd62ea2069c12117c9022600180010b65000e000800517910006000838507120e0c18b814f1d09000600280010006061404480ad835e06844158b98811300140008003030a02b2001c0050b02000428a8003000e02842bf80d7027a034c436819f011214240a589b509ca0a4c273845081130004069886d0d2200dc0038003000a160428a80d7033e048402f85b90d1e17742e580cd0111034e06b80d30002035c00285810a2a000c003818d029606842d18ba4831b00041d680d6827b035c0028581000214540018007027a21b4348819f024206320cfc39517c22ebc2848e3f0379063601b805f0b7a19b432585b90d1e17742e5886d000a160400085150006001c066818d073a139457b8088831b15fc5fc8bb30a120a4c4da413d81ae034c0038003000200142c08515027a0e740d08ba902962e92044cbbf168202220a5c5090b222ab209ec53b0a662fe4258820881af00142c080010a2a000c0038bc3178a2f441078e3f0082067c5e3813d031a2f342c880d702950636050845107e60fac1c7414b824200dc10a805f0b7e193433785bd0cda192c2dc868f0c2e000400384450b220f6422184ed074a1a541a4413d800a01040cf8b95036e01e417440d7955613745564001814215fc3148003000a001c2bf800110da012c1d0839f1391000600180d7014204f40008121023e26bc5f08e3b1665000600180d701a600142c08519006e000c06b820700be16e434785dd0b96000400180d7027a13e41118342827b0e7c2ea40d7800a2f141cf883f015b3c745ca4003800a001c29d85330b020c540018515015a061474d84b1041206345ca849f1da62a8a056c0ad0142035c001813d10da1a4400380050b02145410780ad006e017c2db85b90d1a1a3c312861702960e545d78509052e1e441d48b1917c5052e001813d10da1a4401b805f0b721a3c2ee85cb000e00142c08515041e02b4050814b00030a4c000414b977e14245568591089a2eea09ec0050b02000c28a80ad062a001c01b853b0a663c64258813d00be04841ca8209178504f618a85330a7612c42c08515014216ec33f861106820f64228813d0412063c017814a841314240c6414b87b20284055818e827b0c54299853b09622f0c5ca8bd1179a164424f8aa6800702b40028581027a0014056804b0142000c06bc44d135d012e2c0814a8007001401b804b0406017c2dc868f0b96177400180890526034e0d08b9a811300142c085190001000e01b80050406017c2dd867f0c2216e434785cb036e001c050857f117e1c8c06f80850006022418c8b07165d012e002804b01a605341028b9a81a7012c056803700be0d0c30982231e36200a025c00517862eac3098223029e012c5e640ad800a001c2c080ad10da034c0c28515041e035c09089af072a2ebc1cc8509037b2f8c2618aa881af001c00280ad10da034c0c285810a2a083c348803700be16dc2dc85bb0d1a1a3c33f86250b961774308820900020a4c1ca850901ae2ab2000c007006e15fc06f89b5000208b40de420f8afe22fc5e889b3136e137c4da42098b0214545d78bab177e14245568aa90b22138c5dd8b8d07322ed2069c079014215fc1d0820f00f202842bf82bb01a5070e5e683df165d034e1cd8079000a00dc2c081c30406034a0e1c39b015a21b403c8005006e16045d78bab040e034e02f8803092a3c1a056c315000a001c29d85330b0202b428a84b101a604841ca818d0a12070c5e1418d955a2aa42718aa481a701e4050857f05760014056820901a606dc01b805f062a) (ReplayFast.packedGroup 6 0x1a3431282130a120ea2026c00101422c9475c8b5b0726017c2db85bb0b7e1a3433f864d0c4a1844337804d01b20b3418c83d907be11445ab404f800202842f48eb916b60e4c02f85b70b7616fc346867f0c9a1894308866f009a036401182cd161101360008b5b07262d242c0839916aa14545ab84eb0295012e1cd804a800b000c71f80010416005400180051c7e010c05085330afe14f405685e901e2008c1ac804f07322ce45d08c09180a1004136859107be256a002c00101420e6c06c80231cf20132001c003000a21b406e85e9033e000c002886d01ba17a400080af10da035a06fcb2f01622c4a06bc0d7024e130c08a40d783822cfa069cbc71756130c5e84003802a000c0258005802a02b42f48005002a3c72056c001009b2d140008900800b2cac0588b0e800700541cf80030bd2082400a857f00f201b4050800301e200840e880890bd200041d0800700e600140c88495009902261018921175501360698c0703622f22002c015000617a4109819f05a20e0400a814d00020e84003857f00f201b4050800301e200840e885e9027a00e402f85bb0cfe1844299853d073e100405780d3032e001418c849506be070c77c82c903723ac40ca8b02800700041d08007073e0e04033807900da2d245a98b5516a2081c01d800500060d6c1ae835f092a2d3c578802b00b2074c77c401580023cac04480a10b06160402680ad10da086400a80dd00860d541ac8bc1135902b60268001014215fc05680d7008638fc1ac8b51004603c206bc089009a028406b8015042e17a406f819f0bd2000405784c30279037e2f481bc81af00045a28b4301b902b602680a1089a14cc044853b062a12c478c804d0002028400380ad067e010c1ac8023059a39e45ad8b571dba0e4c2c8831b0f7616aa056c533011214ec18a84b11e32013400080af014214f4765818501be17a400a8401042e02b401c814309863b7c5ff8b370b22035a0a1c57f007e028407880850bd200040038b3f031e050a0c2c089062a3b2c00080071e32013405780a1030a17a400a8217015a063401c805f0b7619fc3088341037a0f7c75d4185862a3b2c0008b5b168a2d4c24f8002802b160c2bf801481bb00045c4404d800202bc02680dd10da06140dd8bb709863b8c5fd418580f201cc04480df0afe01b405080f10042064429d8533062a129a06fc00116a90376000804d030a01e40368089014215fc06f8b550bd203c401081d11dc603720c2c07900da000405780a10afe0ab41cc8b5517f603c4261802103a22eda06fc533011214ec18a84b1009a000429e8c0916aa2e84602849f0bd2164459c840101af0f7c54540ad8a6614ec18a84b11776061406f404d80f201cc0368089000202842bf80d7015a001c0f3886d0b8a01342f480f1004206440e6849510da17140008007070202bc1d18325041e00e402f85bf0c9a19bc0de84c30b8630042c8850109d9083e2c08511177e2eec5de85910a02284a0f3c00101ae02b400380891e32079a056c07900da000405780a10c0a39d41cc80ad09862fca0f3c07900da02842bf804d0bd203c401081d101ba073671f820881bb0004057813d037a130c0cf404d870201e40368001015e15fc5a88b5b1c7e3c245a981e7039a00ec57881d300be0d7c768804c81af022406e804f00e615fc03680a101e200842ed404f8afe01e403680a101e200840e885e9000202bc027839901ae049459f8b370383130c59640d78b8a000405780d3030a035c24f81bd967e04560588b2281a70e04001819e809f17a429983150a7612c42bf807900da0284078802103a2171404280231d4a03cc1c08001015e14f400383a308020d5c1ad818d01a6045401c805f0b6e1a342d8862507520e9c22d81950372013c0de84dd16ea3ac458241bd954e10fc536418d967602c459040d38b8a000405780d3030a00e402f85b70b761a3433f86250c220e9c158843b167e050e0a18ba8830b2efc24f8b9281a70c54299853b0962171406f803901a5037e5df8b93165a1644136897881bb0e0400080af16b6085406e886d1d723c241cc800716ae017c2c885b70b7616f4346867f0cda1894308864b05622bd206ec00116b60c54057853b0a6612c45a2849f01be3c241cc8b5701ba0d3a06fc001168503760008b5b168a127c18a85330a7612c410a8381000e0e8c5ab85910f76034e02f85b70b761a3433f86250c220ad2044c18d043a000405085830afe034c06f80d3011200040c281bd043a037427c41bd843a034c27c80a10b6a00cc72a41858b06160401f803d00862bc41bd85d716a5037601880a11ca9034e0448001014214cc2bf853d00da0e041cd83a1073e001c06e80d316aa07045fd85e901e200ec59c8401010a0f7c53a89a10556061206ec001073e082a069c0010742001c1cf839b070201b4044821d014214cc2bf853d01ba034c5a98bff007208342f480f1166e100404283df14ea26840c2c2a90b5103760c2886d00020e84003838100e601b410e80a10afe03742f480f10042064424a8003041a04f206ec18510da00041d080070702019c036821d168e0834002800306b60d741af8495169e2bc427b802b01b9061600083a1000e0e6c1c0806d043a02842bf81bd173e034c5a98bff042200e40c241bd80020e84003838100da0874050857f037a))) (q (q (ReplayFast.packedGroup 6 0x1814359876102ca1cec636841b0c2118162088e688b871c342cc8718854301ac00e85cd051a0dec30282a10b86185404a86c88c2b0a3430a46198832184a30ac0950d961b7c06a80b1007e336c0c586eb04161b3a2e1c69b0b86184c351809f0d461a9403680690d4e1124205843b1a490a86302828d04ee0dec020803f05421a6c34e8697048a095c2f585f70b86183435186138ace397a306c2450c19170e20e869e85430a84035801d0b9a0dec2e1806900c21c9c0a481410c2d170e2e182a1851a09dc37e86c90486095c2f982a10c260504386461381fa03543834605851a1864309869b0c2a01ac00e85cd0c0a1c3230cc619012e025436b46198d2e026435046138c2601ac00e85cd06f601a403086a102921862306c563013e183413946198c2e05043b44613851a01ac00e85cd04ee0dec020803f0c261a7434b824504ae17ac2f985f7055a185430b8245016a031c30682730a3a0f1230bcc8718d609b40d08c8b057a322230ac06100d20522309c28d04ee170c365824104ae17cc15686128c23184405d826d1969184e03480610e4e052420881410b62323c390841b0e35184605d8cca8c1b31c41498c688c0f158c73345c380d201840a486070b85182e1d884090789170e03580690576170c3d8460780d600742e686048b870aa42e146058282321c0d38c908c07158c04f8409012e0f8472d83c48bf7119c0dc8345099517d61d98411013217a61e285e784ae178e18b86348bbb00f401f810a8bb700f4020803f185a34cc0eb8d34821f00f4020803f03ee07f41618587021d0dee034837a8bb31eac2cc87ce8baf0a7c30045c582ce16ca2e1c03d007e17142e18c8b01f230ea2e2c5c51a6117562a785888ba70ab41e245d1887a10aa2e5c56701e117262ce87268b8b320c07d8c328b8703d407b8c1a8b8300ac02c45bf836206bc6e0412f810204bc03d41af835e06946d845bb805e16ea2dec467090516ee01983f88b7304c404580a683e707cc03f80588b6f07e40fd810900020d0a2dac43500a6044a09fc2a5027d16ce23284808b630ec420283c48b57128c2d4c2610ca1169e2a081948b471eec2cc879c8b4314cc72f457b863e198a2bcc4cf0a310c4e237816f03a10c26184801106250db6015836d05ae0c2a2bbce5f0a6a07422bac31704a914ae2a181848a4f091c15144ed8c5a194c23f8521078513ae17d84e9876e053216cc54103a2065401682d90615139e1db819e89cb098c2ef44c389be1322258c2fb1c91124e2378026892310f4216448f806e00ec1e983b30c8618bc1e2448d88de11b4013448b85d2078223ac2370591114611b8514888b090c14c444382aa07021efc03b006a0f7a1f9c03b00720f521efc3a506cd04fe09f82c687af0ad41e943d588ce132a1e9c3b3085d0f4601e807d00f50f3e006817a875b0b5419980d6875700ac02b43a7826202920f7c1ef00b10e8e23a8546872b10c42a68588872710cc2c442dd85be0b742a3438f807208344b1438d865e0e0e321842886f7006c0524365827202921acc417076e39ca1abc29706c90d56218819e86a70b54185434f804a0c321a6c5490b110d2e721817a86930b540254347842617aa158c2b1047107d601481f506e601621a1c1f50b110d062fb85ea866315fc72040db806e036a024c035009101362a4804c865f1a1c33b432d8d0e18ea195c6870bf50c7e3438654863b1a34774431b8c16180a18bc60b0be90ba630585e685a3182c2e942cd8c16172215ac64f0c8d0ac6327863c855b193c31942ab8c9e188a150c64f0ba10a7e3388664853b19c432f42978ce21882132c6710cad084e349821284c71a4c33042618d26197212fc67d0a4d08e633d8526843719e429342138ce6149a107c0310bb5082e2b28e6e841310cc73542078082394a101c0411c95079e2a4857a80bb00f402e4059807a01620e8c54b0919073e2a78262839b010c1a941cb80860d5a0c9c031032506460188190839301040e841c3808207220e0c041039506f602081ce837715fc14f419f8a9a0f420cbc0330659029601780a4815700bc0554057807a015a02ac03d00a9016e01e805a815300bc05440a7805e029a0cac54b0915063e2a58492831b152c24741858a9612420a7c54d07ad05362a683d2829715341e741438a9a0f5209ec54f04c1049e2a78264822b153c12f40f18a9215e2077c57f054103b62bf829c81d700fc07540e9807e03a206fc03f01dd0376019832e81af00cc19540d38aca397a057c2db1c6d02b60188e2481430784044c5f100bf19c42f14007805e001a027c4d903f1013620d85670ae9012e0198330802b008c188400782560292002c2270b99000e19383fc800302840018ebd0002010c050857f000e03c4011835900f20052000c0030002028475e4001800202bc0028003000e0054110822901a63a6c0a784c30b8100560508003069a03b2003c0ad000b086c001c0011e56005400080a100060014018886d0112012c026861b000d013671f8043067e000405085330b0215fc29e804d1d0a2bec5a88eef0bd203c401c802306b20d5c1c0839906b6017c5fa85150b8610042db8509029616443468a910c4a10ec1d5404d808602842bf804f009a03c4011835906ae0e041cc835b01be06f406b805f007200d45968bbb15f23ac432040d78b6e) (ReplayFast.packedGroup 6 0x1bc401a80390d6205ac3ab81e109ca0fca378c4d309b21d62376c6ed1076136437887568ddb00d401c816b03c217842ef85ef04c60fcc376852308ca09542d1859b04ee19743df46ed807200d40b581e10dda178241dc6bd0de30fcc23386630ddb0c7c31046e38132182a310c1690c411aae35586e28a1b14341b346ab8d56167c37846d1882e052a355c6ed099e1b9c1f98667055600ec01a84d10da20da426986ab007219a4174883b08fa078241dc4d30d56133c37386ed07e6198c18f85b69057052c40ac5371cbd171625b85c4900708645e747db804200340c047c782a6064a3ddc54309591e7612381ba8f370b9c2de4797880e0ec41f147918f16282c26e8a0e8f17138426f8a048f0f1304500447388e6009a3bec2a30575080e0ad820289ef13dc3e881690fb513de0b281670fd513d627a807909ed16ae23285b309c216aa3b9c0b918f11da6204840b081a296a3b2c3b307851d8615e85188ea705ec0c24749806a00ec62647478866139a39dce5f0e6714dc0cf472b832a15040a147298a5e10d40a14727899e19b2392c635062e0972391c4d51c591c863d3871f8b2a1eb238ec46b03a11c662a78e2c8e1f16643e544af895e14d4255470d86e21622375c4d900a60dfa367c18b19f51b162f782548c2f133c0ca406f846e0b2a004c6cf00e601bc3628008889f0a34224c63f0a7204f2004c6cf006600c401786ff0c2e0024146863f0aca113c3a48d011a3e126c69440098d9e1bfc375802f0c2e01cc037803100121124680469589ae1622004c6cd005e002400b818b0e92159434a8747030205a40d38cf88dd7185c018802f0ace106431f8737051a1b3404c86eb18dd185e018802f013e1cf42b384190c7e1cdc14686cd01321bac65c81b1016a32b416186168dd71b34004801703161d2434a8747030205a40d38ca88daf02641e446cf8dd61b5c01886ce8daf00cc72f856706761b5a369c5670da51c1e1a382548dfb15d42d946f399ea02d46a346ef8342030c64b46eb889e397a374ccff016a354236fc24102d211942d985611d291b5e39e840b0e891b4e019802f076e0ff2227c07300de159c22746cf9baa069c70d46c98e12062c3cd46c58836113c362802f0d92069c69446cb9a2202c466346c98d8a02c40d38cd48d8b00c40178d01016232da35cc6b91bb2373424b8dda8d731ae470784991c211ae624d849f1c411ad638485990e291ace3c185990ef11ab62f682568d4f02d405e8c768d4b069c0d88d4a8d47026478a85f3055a182a350ccc3034e32b234ec5e31e291a6e0d38d6a8d2f06840cd8d788d2b00cc018869388d612b2348c3b10d1e396c728468f813216c2346c39f032d1a2e6ab81a11aa51a1e033806509f919fe16b81cc8cfb057c2e6467b857e03b233cc29f098919de14f864488f317ac18b82130d1611e42b846738ce6025404c88148ce71fac04b88e48ce315fc2c4451f883a39ca28ec51d0a3e17a2337c587021919b623581948cc3092c0e74655887a10a2327c4dd08d21312325c4d900a607ea2e4c2ed05fe009a00ac00d0029170e015805c8b27119c24085758aea196a1bdc03d0082135c0ba81fc81e3170c07885c90e6103c62e1810f0c9603c431f86fd06f601b403580690ace159471a87210e560aec39986550e5a13f4271865704d2380a078c10f0c96170c37e837b00da01ac034859301e2159439582bb0e661cb427e84e30cc1164e2e1810f0b26190439045938806170c39386fd06f600f401f85630c9e19b42c9871f08660442336c43b0e49164e1d8803d007e0f8431c862d0b260f0c39282e51c46044432684350e391996315863707c1193e1ec85c30e4e1bf4087837b00da01a403087250892052421d864e8cc3346468a82671a09197e04b860a8b870a842ec810f0c82170c3be85990f0d172e20d85ca8b8719542e1464d8c9a30a41ae8c248c9b0d7c1b08d1c8b87170c1ec810f0c960dec036806b00d20aec227864c8cbb159431f464d808200fc32686570526027c68446579bee345c1358dc68cab19543c5843f0f2d195621d84410f61193e04f8d11018a33aa326cd3f19be09ac69e464b80d6191e00e85cc8c83159c31f463d84720ab41e1463b855a08e2319c4cf0b1118a6240862784ca17c2311c241012a095a306c24104ad000e2b480028bbb321407b8c148bb70aec164410f821e0a842ec45b782ce0e962338480854316742ca87b0821f0dec0358043007a002c020801d0a920a342e682a10bba0b0c15f80010b861834365810f02f61ab42db81670dd21bbc0dc83a50b1210d436986df068a313c0ed8dde874b1b9402084d5099e1b4c37983a5045a37822dbc0410bb5043e1618041021e16da306c28d0bba0afc00082c30a9209dc30684330b12188c08786b90b321b12087c00b003a043c26b81808c47002c00e81d302f6189c2cc87330082188a313c0410e4e188e0b285db8bb6188c1498d67034235ea311cd7319de09b46b04621897a120230dc4db0c2b119c0dc84c68c1b00f40058041003a00fc088858703f605ec30687650d6a02640b28c6d192609b464d460d8482183438f85f50e4d183612086150be6183415687690d7202641d98165078a02ec63646159e2a095404c81650d65183630680990b321dca308c345085118362f982ad0bd617dc020803f0c1a)) (q (ReplayFast.packedGroup 6 0x4cc07543039e2a095c120892483c310fc53541c788620c0c0a14073838e10d402981e10f161e7c03941e1886a15fc2c4854903c21d520e3c60906d6071c30481b7067e1ef4286878d07ae16ac1ea866906361f242cb89c3153e111441b47c9937e20cc54d844581aa11121ebc5990b3e210c55689d115b203541eb83d48c1318240e3c1c70d7e0dae1b585970b3229621b5ca650b3e29720e3c1c7038a15fc0db86bf0f7a0dac3aac4c90c9f166c2cb8595158d166e2648ac90b362b2a264c5990b3e1674575436b8a1a13e471f833f069a0dac3e4864f0b2e2a6c41983b3013613241e28403066a27da327c33f1c7e13e428687c9106e026c32786630bde25bc13c860c8c9f2b243278755157d0fe62b38e3f07ee0fe41de83bf01b201dc05247c98b32167c4218aad01361814318829f099611a43aa8ae08a1b14343dfc5990b3e2b9a3dec7b30f6f24343dac59712211ece2cc859f12351326318862b053e398c26487a38b1610a23cfc0210046072403c80d88f1701d403b878a8f3300440c040739cee044200cc01900e507860f084508f2f03341e941e18736036416b81e080e701cc06c46b788d2156c35b46098c1214423c7c2ad0cb11e360b081c900f2036417182d703290f5e1eb866682c305840aa81d08f17072401280d88f030bdc336477f8262022c075476d9c4639942d844f9873613e23b5c46b0e951d7633b86548eb32aac531897f151e1d5e21d86908eab1734257474f8ace106c1fb474b8aca129a3a4c4df09c6281a397c43d087e28fa32ac3b30ca91bc6013824f0ddb0efc2a343c387660f0c1e946eb8e4a0f1a1e1ce6507851b4e2208a788d8714a42c446bf846e146235ec39b0a291aee2cc859d13a5122e10b848a8d6f1794266c46909c61332358c32f0cc6132a355c15503091a963c58a0c8d2f0c5c306468b85ee0ce2301c2410bcb0cbc33145df938616544e045ab9572165c55a450d958a165c56045078e4a0f22261c59911d512ae2b3841e8917088c2894405881e10144f4442f94b6165452e43eb8b2a20da1efc59512210e3e090838e874f12cc2d5439d8d4a1a2a1ccc5570f2d0d9e0d2869685370ec430141eb89a214620aec15d0325078621a86ea83bf022c1d3419d848e03b20ccc4190da5014626984d100a2019c0ce405189a20aba00bc1df0d5600dc01d80350072005c0f080510332318c6278c3506ce07ac35f83eb0c020acc397829b18be163c3e441eb806a00e401d8c4f0d62135c0f587b518860fcc33382ab06d211f4632436780a2066401a803b09a6133c355836702fa310a1b3c4cf09a60e620ccc6ab03be1ac41ad8587006e00ec1b381990d7e0fac322878f039610bc1e982d705c20ed43b6814b0f02105c3a741ed85ae050a0ccc19900a200d401c86ab03be0d9c267817d073230fa0ccc6ab03be0d9c02881990446085c28b41998406133c358835b006a0704012815502c207341cd8397073231046248c3d093e12ac2d140518d56077c00b839d0a1a0f7c03e807f00ca07840f686b106b600ec01a8039099e130c02881991bd2379c6aa845b0d6e122c3cc419980ca080c0e081550331130e01d803900ba003c01481c1073235d21efc1e103da1ac41ad8587006e00ec2e083df0d7e0fac322878f085e0f4c1d781430ed90f7e35884cf06b60164014805b073200dc01d8d371942040c05e8d4483db1ac42c385850b0200ec01a803909ae134c1a181ed0f6a35d41f9866705560da423e8dea873b1aac0ef86b106b60e7403382ae873b1ac41ad8367033b067402c439982d2059435d436783c21ac426987a3007600d426984d70f6a0fcc33382ab06ce116428341e18d62161c01d803500721ef426184cf0f6605ac0f085df0bca398c155836905ca0b9c3b5874b0f3e0e640a583b707bd0e6620e859d0f7d0ace01b80390889067600881ca802f077c3558037007600d401c8439002e1ef426184cf0f6605ac0f085df1cc610b43c6401783be10e4283850d099e0e6400b817d007600e46ba81ad1bd5005e1cc86ab03be10e4283803b006a080c00b80650382003c0aa819900fe31943a4819d1885066601d803503321ac41ad803700761af402e40178d56077c21c850704060e6428684cf0d86005c0be86ec802f00dc01a803b186a04d410187490a1e085c6328c670382126400b81610b460acc1ce84aa8ddb00d401d819998861d240cc8c548d87080c358835b006e00ec02d8059001e00a40e082170d7b1af43618d3a8d7b00ec08186bd0d87066c0d08d7c8d7b32cc05e8d4e87331aac358835b07320aba1f5c0350072017c0b281e0875b0e741f583ac8a1b1e8c2cc87c88a0f00dc01d84d709a61ed41f98667056a10b43c744c38f7a134c35e43df80761dfc711878c83bf1aac0ef859f0f3d0ba60b581e083bf1ac40ef803b00720ba41f984c307bd14160a985cc87bf1b0c26b87b685d31ac433382ab07be077c174866705560f7c331831f0f32119c31042e989ae1ada0efc03b006a00e428284c90cd2199c17482ab0a1a077a282c0350072141428381de8a0b00ec01a85e5055614141b346b1807600e437684d7099e13543ab87590d621bc4261875c8de300d401c866905d208b40ef46ed8dda1d5426887b50b3e1e62376c03500721bb4378883b09a21ef435f848b87e605ac24586689077) (ReplayFast.packedGroup 6 0x1d2c2f483390322278c2cc8a55136e198c18f8a530b8a220a2f4c4cf0a210dbe1b781c088a3133c15781cb073611443a942b780ea0adc11180ed01de14c424980ea8bcf146411d820f08b214e4256445980f60fe60e082b5857203b2131c051085d06462698510830714e431f4073852e0a7c3cd8a6f06d1014603984d309a20abc03c81cb004a0044267818305ae0b8c1cd8e3f056a1d2c028826307f2179c4d6859905ce228c55d819102d635a46cb849f1b190fe619c88d484c70ce4507405180e613440e582e3055e0e6c71f82b50e96134c03c802503820044267818305ae014419f83f904c6166422c8339043605ac4ec82e71b2e162c6ca44598b322a5455883b308d2156c4db860312cd098e13186510b32246c492892114b20b9c3cd8de503b231821fcc4d103960b8c157839b1c7e1d2c2b584d300f2009400884cf03060b5c17083f90bd20ce40c8887902d618ec1738d8d1b2a36446cb8d6908b2127c55f463b81321d3a2f4c0990bd10fe619c88d8856b1f2403984d309a2133c15a84ed0b2a1664493896313922a744b6846705ce05ac1d982410abe0fe22e9c24112710ad60e580250022060c16b84ed056a174c5658a3d11620b9c0b58d9508b236422e9c4670b3a22a454f8a3312de05ac1d982e7048215641fcce950b790ad65788ada80e701cc15a854907f218ec2e988308c77152442085d389262bd226dc09907890dbe23786aa856b1f24039c0730a920fe419f8af509260dbc57e882f08ce174c28884db098a198c33385ef056a18ec2cc87d902d61fe4334c2410c9709e412a463b906e20b44078e23009a209a2e9c7e90fe21f9c3ae883c892715fc716437f886a0dba131ce6304c623fa039c3f906fe152c0398753039619c421a84e486ff0fe403984e515ea10d42bf858915ea13b419f849309b614540be837f1392249c0b58b8b0ba62e1a1bfc2330afe1624021833f0b2a167455c8a9f115205ac143837f16fa194415e8e630f2e3962249c63b1392124c493463b8b2a167455c84931151174e22c858b159513b61ef866880e708dc35e8073055d0c3e016830e88ab0b9c276407386de01cc32543f995f62bf457d85d30c7611542cc85e71216026c1fc8a9912d205ac1d9824104b617c42f98265055a17141e289cf1575115619f8aab15aa24641d9809b132617ac2f98e63055a10a41e28455158918ee2e9863b0b2a1e7a31dc5d311990fe619f889b11461db4448887708360fe22e9cafb15fa2bec5528af90c76166404d8e3f067e20ec10d817d0ba6119c0b586790766144426d84c50cc6199c2f7862f056a096c55a83c50852327c120856707b6253a33cc95d0a22090433c45d3952a0ecc0b289670482283412d80d30be6100c2e9421b8b32226442e88a1076609042af846704360cbc14f86430f46131241dc599013627244938a9d08ce05ac1d9883b05ca27e428884db098a198c3178a07078918ee57d8aa515f2026c19f8aff0c7617a4233816b0a22136c1cd84c501b2198c01280110bde060c12d8ca71946090422c896e8bd30cfc55c8aa112ea1db41d9824115120fe420182790bd118ee19f889f115222b443283b30eda119c120889707f2100c13c83c50a3a18ea57fce3f1392249c0b5883b05ca0ce450a4aa595f22bec5528afd8ea6271c06c4afb81e60dbc157839b08a12be607983df15ea0dbc288857f067e136c1cd80d905c20b8c3a9891b08ce131433186670c5e0ad4334854915f2166445d88fb0abe0ecc214832f088208fc47785670a8d2be64828911076610a422a8af7812e0f1257ac9c7055d23fe4db88ff0caa2422579c1b707a9179e2cc8ab28793179c1e44a0d92ce28345584af18b3a2ae2506c241141a26da34bc2770d2e18d241dc09b107e16f22bdc83b0cb1124e233816b098a15ec1bf4305831e0744182849295cf090412a4ae18c4e097248bc9170a312b065a585188f17150c19844e587d61e2a1bfc4670b7a0b941bf85110a32011426d822b098a13940f14ab593a20972554c5e70dc52a9604d833f0b2a167455c8467115205ac28884db098a198c2f7831f04ba15bc2404aa3813e18d416680ca94df07641ea4a599222138c484467984b6136c33c85f0947705ac42d4a0d8cc617bc12d4a0788060cd2502c5ef04aa274613b863e939f100c069483d907a13124e6c5750f35272e13c8506939322c42cc88a6932b1c74257866b0a2d1d3e51e8a35146626542f982ad0b6228943a789da938f0e6c2884753804a00443a949b788d2138c26249b5808e0da21efc59d07bd26ce531859914ad26c650d8599142d20e64448599110520c62cc8830905f20e42cc882e935f1fc42cc87e887d716741f549ad945a166451d4993915e264c4bf49a1862e096a4cac881127e264e0b589878482096a4b1ca310b3228f2493cadb0b322ada2fec5fd1231249642a859910a1248646f859911b9246e48a8599120d24060b5879a8917122c0e0475385c60b5c3a948bf8052015a436c2710682183241fc6590cb60c5c156825b0a4a0f1a41ec4db0a2120ee15683c8885f10bc2cc859d14cd1f263c68ae90f3f1664561478d8b3a1654562478b908a166441a4669923a1664487460985ce391a222c569094d0dbe039836e87af0334216436f8afe08dc0fc81fb0d7a0dbc1a180d90a62008c151813381da))))) (q (q (q (ReplayFast.packedGroup 6 0x111c4aa841f01de31e450e809f12710fee2e880710d2220c41a5c9fb0b2e27da0c1c3fb1cea0ff2038c5d10fb207b42a5804d00e203342dc8447122e060c267867108a2041c1a58a57142e250c5268a4114ba1e2e1a2878a86971144026844706962c2458c8921143a24e45068a3296330d1407782770afa18fc201853507860b9430b4b09958a242c4b48a7b141b026404f844118f503be1d983451c52190c07787cf922222ec477878b813e1104691434b944e23ec44c8a6912ba027c204809904f6059463a8c1306c2141a0c1c7bd0a1a0dac0c186430c5e03bc371827b129d060e55287cf156a165c51740ef813217bc31782570dc609044a74071941a1a4403885870f16074417f834a80e31a4407786bd00e2060a077c00f15c101c650686bd049e043415f80ef0082070403885c9031a0d2c57cc02902212a9654f88398b2e2a6a348c247051a2c222e8c7d903da166457c80510ba20dac41c8a5114c623ac41880cd1296090413c816504aa17ac7318aa5009a278a2e8caf90fb201442cc81ed0d222c6441885d10ace18fc13b89ef163a17d41208934963b166446c4b1b8132141a2e8c0cd0b3227bc2cc85d09633167c3abc59914251a462cc87d90a9601343ab84cf0ce220c406681050b721a442e8cb190c861744552875896330ecc2cc862f065a2c5458b86e312b52c5e120827b0be92c5647c88c511da3942348c599120a259453a80990d22027c22e8c6a8eaf167c2cc87b315222ab43ab89809627089c33e4b1181320f22585c195005a05ea103c57f040d2be62cf859d0b32245c57587cb06ae2be2332c3b10cc9277620589dc92ab10244f34861811e02a2420c7531c450d5e1238955160e210426783570c2e0744072886096130cc408a4b0782f2073a255c63f095615f257fc6430c5e1d9222cc4cf0aca1c9c22c871c95f709040b2864a95770ed421d8e508edb02643b64aa98b920652552c7c3144a2ad452548ff81322aa2418ca0d099e1e2c57d81d08f9f28cc55a8a9e80a3014427647ab88d61112028c0510bcb1d3c22fc595052f167454f40518fb22bf414b8050880f02643024357899e2a943c5824d049e1722028c1ed085e1f244b183b3068a01442cc84c90f961f3c26789830482101c17282ff05da23fc41882a3019a2aec1e1864508be0d5a203c4cf0e4e2c1c2b08ae280a31f244b1834503da10bc1d987ab0f4e2b2c2cb8ac7099e25b4120855f00a22c1c38e82ff05da058c47f88310546033457a82790d8a190a14bc59d0b2a07b43ec8afd085e1f242cd87ad0f6222a451983b3099e0d144b782410ab209f458382e505fe0bb414b85e5106223fc203846308d203b454081d1157e39fc2b48afe960f1e2c0ca80cd08c639747144b0588d60632222c32708892c0e267871c9603133c0c74aff864e12b257ec61d15f316642ce8a148c3b2be44fc45e584260cbc2f5861d0cc609541b481d90995116601682d908b205ea028cabd0bca014257dc02d06950a5e3b283c30c6218d40668297062e28341b48255008a058c088858703a12be62ca89fa8ba317441e988df068a246257aca31139e2a747148ac295c30434088807d00b12aee2e883d3147a0d145744ab5876638a2558c00f004a0c2a552ca0d066207422e8c3b30ba12106237846d108129be20889f894b3105452e4a0d8a8611bc35e4a0782ca220a4e7ca9d0766296a47fc16111fd26ce70a8d5d08b6386a4bcc83101d910164bc8405082a1da4524497993be25e44fc4993887e1a4247fc8ff108125e620389e692ab00fc00e86bc926f343c0588cc4924b154c2ac855512f1245e123828d027923b64768905087623e2476c43f087a23b247fc0710381235602c8112919b06ec07780411061226e01f804101dd21de4aa8937068a2532420c831004e20f607286bc907710344f34831849a093c013482b807e00f408847e780f2019c11e47a5868a348a3d0c27b12d1179623485e48c67155c2ac894e840f03b410385468413152c31941ed8866152c2bf81ed04121e84319859a8f4307b410484330a9615fc2cb85990b2a16242678ac68413082422344598a9615fc126846f0a8d07b60f684330a9615fc2c484cf0a1a11643d082fb0f4a0bec4fd47a18b3610cc3d089fb0f4b167c50947a1883a20aa22cc54b0afe10cc2c484cf0fb2165c2cc859515362b1c517834508b20bec4fb445992d61e943d084330fce29f4220809f1a4602ac054807500c601dc010824f08b120be267834c879714dc1e58e5e8f1706543c5818e8fcf0edc20c814a895312b4254839f01ad07b621987d903d91e0626a87808fb3152c26a84928f47394412a879f8bda18e23cbc643065a39423aec17d19ed1d4e19686428b67050407e42e18c4e16ca00cc0190cf20abc1cd82e10b0e1442170c0190cf207b60e582e103d9078621e81e08e9f2a742cc8aae8e97110421e8a7e8d7b0a8c0dd822103811aae21981428cf3153426884310ce1199e2208a768c770c7c15bc2b70905180e71585708bcf059445444fd8ad2151a1bfcae10b790ade172814284c718a412e4051959626dc55e401980a226cc131860309a2006471f8043056e144448b839b01b2009417185e6856f1344288839b09fa036401182b684c7180c26882630a920dfc338460384c6014471f833f055e072c1cd82e305ae) (q (ReplayFast.packedGroup 6 0x167423e818300e6029c135c599076e10cc4c1891d15d222c4120827b08ce05ac12a85f104ca120c172863d0295097e18f85ef04aa148c15b40a78b32192c0c1847d107a029c066825f019a2a4c3e1864304d601c44be426b876a119c538898284bf230c03888f6814f0cc40dd82a3088e2a4c48e8ae91162260c15c820308760ed4233816b0482158c0538d6f04be33dc18b826b04a91c1e20182e5029d192e2cc8183155d11f623e859d0b32192a362c5bd068a1944731842c8d23105c273464b839e0cc4066843303062abc4c180711526139c31ec417142911f62ce807383060144493818308fa229c039890f02d62b0c2338acb139e25b4120855f0a1b143412f4369808a0da2286c3170c9511f60c185991306060c3a7807309da2c5c2864335864e0cd2039c1830a1a153c3e489c90c7a193c11c8a3105ce038c1a2847d019a01cc57a463d848e060c3e4854f0a1a16642648aaf04721b1451e45af877a11c427e457585ce15ec3cd450d830610ba039c6430c8a0c7c039447d848e0cc40e74479848209f4109863d08f21a0412a847d0ae10d1e120827d0e0d08e626884928437158c11c4183868e18641a380510306086c02689f0868f060c028857f122e281c22383471566259c53b8ab90b562a543a98019013e11043d28a2a868f15fc2cc859f151225d456a8aa115b2027c21d87530032348c1a28a348437060c028859912ea297c48b891b162e2a820c1c1830c32245c3998051140e111c10d88a314f6242c4b48a99158a05ac04f84410eb9086e0c18447140e245c219873300a215fc23383470ea6006428687a304360ebc1da888b150228740b583450c76198c262858b1061086e10d893910ba25bc4a7834502d61104418421b88ce05a410d450d88ce22644ae88fb02d6090413d821b04aa0ebc2f88265162a16f21a3c7bd154a0d1c0b5850d076a086c4b7859712d5086e120827b04361c1a286c75915010d1e45485971149086e2af85631501060e3998183141a0d1c10d88a314ae28b448589690f422a640b583b305ce090404c825506ff178c1e3421b80a2060c50683470e660dfc026830913da234428689d9068a2c9c0b5821b1151143650b8883128605ac13d82410aea2ca21bfc36b0f7a02641c18597145e22944b582e702d609ec1bf43478afe10d42f6850d0afe10d42f68183141a1ccc2338b1f06d61ef41d980990706165c452896b02d6157c120834704b50e0e02689fa83071ccc48b818314ae29ec485896904821e8447f41838e66060c48b879f0d220e0c49c885d1176253c4a1834505ce05ac22083b50b5e16f21c1c7330306245c348879f088e0e0c00c855f08ce281c3d182410f160ecc10986510c561b8c445890114391e2e50b878b14811e8e46e83450f9d1a46233889914d229344ae88fb1642158c1d886908f3f2a045628a9f122229741da879e87071edc286836b154a119c1d9879f0b2e28bc53e896b068a0e0a3cfc467150222a44b78a330ac605ac1208e950f350d5e1da8239813e0d5a077c0ef1589060e399857f086a17b4286836b08ce2a941d989170f7a1e7c31a82ad062e08e42cb88a5030625aa11cca8112de158c12082388f3f1ef41b58b090dc61d662cb8a7c8e671d6430c8759122e10cc2cc857f0f7e1d4c3ec889f0e661e7c457897f151e05ac120827b08760ed43d1479f8b3224d423382410b32276c3cf89ea8e6739bc20e8732943705ac3cb489f94ea2594555889f0ac6090413d846702d609542f885eb04ca084c2de83af05ca052c48cc41d13dd1f6648c87d912091efe2cf85990f7a1efc5488981155a119c2b1843b076a090415847598b321d64506804d163a27bc3b68b1712691db62cc89e28eb315fc48b8a650ea6166459787590fb2286c49f895b12960d143b647598eb2246250dc599165e119c3ec8241162e16645258a1b0f3f0d143cf4b2f920a29d44b28a5194a22cb6120827b11fd29962cf85990f7a1efc5488a651302090423385630762084c315868e96571e3c3cd4b2787660b9c1a285bd0ca2398c214843900322c9a594c79b13bd2c9e173834502fa363a592c6270b790e0e220838288570b9c4ec435786ae10aa591c78f0b7920c60be8d988f3f158c1da88308b5f16bc328425784ae1e7c1f04b2191f624045134b1f809a27b258cc327095d0e0e5388382962b0b944f6841d029503be54f8a3301de297241ec02110792c2652e8a810dc62442579c24104f6026412b4ab5813e3442538c2410ac60cba506c567051a18fa503c5b90152008412786bc9063397471142b1856239423ecc8f911be0ed41a2884116291e5e0b488548ea710d42f6472182c6073a362c41101dd1a461208e948cef02c4685461d887a10fc53845ed89a20d322e9c27f116917462f685c688b311a42b084dd07f7062c25143578ea60f821a5c677098907b601283c0830709ec0b58ae681df0d141738765078618c4066829f15e60a8a038c3b508761e5c3e140518ba201c4028864f0e420d5c30e40e3953e16543a740718ba21f640f68071122e038c1b58a57142e250c5268a5d11c611641a2824114aa26dc503866304f21b12071c91707f6038c07280cd00e217443ec81ed014a0d2c267845105b223444fa8285013227b41d980ef0ace060c20183c50c5618d47318317156a174c12b40ef93da) (ReplayFast.packedGroup 6 0x2643478c7318de18ac1098463093a12b43dc470f87b61c3c1ed826900111b26264871f0d92397c3e5471f8b320f6a07ece5701f913261ed859d09911bde004843f0ded1326370871f00120f6c264843f087a1dd23a2c73d0e2b10fc3a8470385f6185a134c703087e1c52133c26904ce340238fc5670e131b24370c70f07b51b262ce83da8b77106c2dd43db8e121c7c3d38745009a1de40048033006200bc04f86e1041639bc364877307b633f2370c71f0f4e1d1402687790e12027c018802f0ece10243b9863f051a1b8404c8c7d034e31ba3b9c7730e3e1e9c018802f0aca1b2467d857319fd1dce13f87088ec3133c377c2fb0cd90e9e2ad83a686eb10c41ba431389ae0c4a1bcc19b0ddd0dde1bc858706ed173e04d8f14843b0ecc04b83c50b9e39b2097c21d025d1d7656085108eb300f4021837c8ddb14dc29c80928da311b417981948c07180c0c746b787660f1a30fc3070c3d19560948e768b5b1d2c2d68a9c8c7711bc08e442d82f210b22f3caff0ca907760dc81dc8b370bcc1dc8142884b15a4376440f8d0e145a09dc13b03750e2e1c58de318ae07646bf438b871607540ed8c50871731140eb8d7682df06e414a411d899e0742060c7590181041e0aa81bc8183047408384cf0b36030411b816f03f6072411181908183133c28c838b084a04740a282c3081e179c09e824b0181179e2078287084a03022edc285121d030605280c1126d055e2a181571615166e26786bf00a1154e123813c880b0afc3ce828e818303043b9438b881e041c1c543cf8b3209fc4b6438b884a042c0ef836c850f00841e74205805a065208ec4cf0a961c1c267863b086a041c1c584cf023a0a3c22884cf0e3a081450a859d1222179c2a982871b0908162cc859515862704453890f139e28c455e8a9d0372090c102438b899e041c08e805086db08bc64780b518f10c2e0c58a54823b08dc0ff41078da2041c267854b0866162429e853f02862c1c0e7830102ea1f5c02c4107820e1b44267854b023a0c2c0848706861705d401484cf0a961c1c21a805900ca018c03f85da823b1ccc08484cf0e3a1b4427f8435039e151429c8543049605740c2842500560db4185859b05aa074c11b826b080a111c054822f199e33341c5811c820f1b44267854b048e19c4083813d0ec21e72117c0b1017a33a2102c3450d6d047665a8c8f1982333c6698205023a00ec11746d18da21d6621987328da3133c3688733086a2c040158603861611b40e8459b899e180c2e0422184420722207c40f0b2a166a368c029099e1b4439984350616009435f817a8da31c9c2678733086a1afc26786d08e67133c397c54b0e0f00042c446d180520164301c07f0c050386070810d0256024a325c64b116110b6319813c86cf10b41b38d648d8b105441d41b582ca06d2327c1651e21192e57481b913a518ee0e88543039d18ce124824b004d187e179858a8c071a1c28a442d835210b22dec1a7036236ba2d6c43f14e511ce39784728b3729bc4f0458b8cc2073c12480268aa72b14286ca33068a2a7a264c7ad0f2a10ec3c144c59bda06846e0447d81c2042a207ca1513c6103c4fd447394821104526444388222772216c3671b5506be0d981ae819b154c06643d78362069c6d543698486090449143658552195a1a3c18b15790ade221819c8563158c1da8345088216b40db426b87fa0d941fb425f85aa03720dbc441036d086e3418570836f0ed472741838b2e2362077cb230ec903362ae855f12b1029e1da821a80e710cc0cf405180e601440538183156e165455c40a78b3a01cc0c18051124d01ce0c187c9019a01cc219846701de029c11f8545030606dc2ca88a912de05ac13e823905ca052c4fd841704bd08e65928254819b01cc219846701de029c12385450306229c487816b0c76187c32186631596193c33c8a31153a0d14262858b085a050c06682e506d20442039c1b700e603bc0538531047e060c2ca842f0b3622a44b7823902d609f44e68a32836f029c123818309d903be077859d036e01cc0538247030609aa0dbc467014e08fc0c182b110c6225444e8563036d0ac60c180a7047e091c23380730a8a0ac4219816b0c76190c2cc874f09922a4c7118679068a258a158c8c311ee158c48181b788760ed415840a7814e03be0c187c8814f0adc21980ef014e06dc2ca8347076e22a4144816b12de090412a85f104ca16f417286d113f50d1e0db8595014e22a4077816b036e119c053818304bf18cc2ca8a8101c625bc1da8346836f119c15b843301de029c0c188a7153a05ac23983b71596193c33c8a31068a06dc142825e836f190c33184cb098a06dc2c583d7054511ce07780a70306229c0b58a9d08ce29fc1da896d0ac6090428644718ad2151c238847286eb134417a8374856f060c3e4807303060adc23cc413085d0ade233807301de029c0c18595085e038c1d9896f0ab211e2077c2b70b2a029c56280ef056e11f42018433014e139c2068a8088fb119c15b80a71222029c09e81cf04ee058c4b78559097e180c24040ef856e029c0c18a5d1222193c2a78239082603ba15bc0a7030601445618073121e10cc0e781630662033454e8acb0c9e19e44b68a3108fa1d2c15b87070d8911f61db84e70286105c1abc02d061a00940bf42b78abe29fc3a58356814f))) (q (q (ReplayFast.packedGroup 6 0x24fc038809f01aa0a0c4cc891711bd098e13181cb05120d141da85d1159610ec7118643065a39444c145d1876a10744fd843b1c46190c1968e5112690a2648c8aae8507025413d80cb0ba2183206ec2dd01b9098e0e58ae9083a283a0e5c56b0f9210c40e5859d0a19072e2b5852b079a10c42c384030b3a1d5407189fb082e1a840e58911051202541418ab902d212fc13142838dde114455f84bb19a1072e3508a81076a155c3d883db0862161c4b782830e422ae437781b30c2e2afc3e381cb0976062c6e74721897e15c434186530cea0e9411f87208d43118c233861715711a6e2ce8a328a57139420e880e8367161c30f852b039d06ae2d68aca834b06cc0d281aa85c70b8c0d4819b1a950b8e6a181a11a8105fe010800d02fd072e17181ca88b71d940d686a11032116c34d4819834e35ba3b2c7651a92368c22d8d9c8ecb1d940cd8d5308b637623b2c19b1ba51276173849c8d7f134c35f447f85ce11fa2c9c1690b251a5619386928d0b025c04c87e88d031a0404b80990fdd1a0640c809511d117ee3b485fb0826105452045fb8ed229fc3b48411149117be21d8a908a5329b421f8a9689132a6c30e8aac8193152c34a40c5818a0322242c2fb029a150430b447b89ae06121ccc5350a6e12c213ec1b90ecd0846211819e83df16540f7413b82763b0a0f7c569150225bc2a88a9f076a09f434081ef12220904109839908f61c9c1088ab888f715943aa4399953e15a454083b50aa209f4340896f03de24441208213081a1a0c316856505ca1d9452e87550aca084455c82fb018108462338ac483df2a7c13e8539027a15a45408537081a1a0c329896f0aca14a4299809f03de051416180ab13f60e6421082108733073c0b1839883df07bc540840d039e058c1b6842108460e6624486ab05f60b942428ab883df02a405585b9026e003403180e10216073c21a81ef059109f629b8569150210344b785650aa214a429c853304fa24443aa809f050615c4244842f084221ac315863707320c5419d89fa820b051408280ab0dd909f623d86630ad22a044b785650a5214cc120827d0eaa23fc52e84330b12134426784d314662ae43e48051115217ec4e1447b8ad22a041da896f0bde1a14445891114e225bc13e82410ad22a042b28551081a15c43aa825502c611ec5818ab8911718bc3428569150225bc2b285510a5214e429985370eaa0a0c206857110d62974244c6ab0866073c2c4848910bd21ae3b282e50e4e217e25f8ab890bb05cc0e7484d8afe0e4a424c247039d205e60e81b1183230740d381ad102e305a423c3d9015520f61c482151d9120ee2c38518894b1294418c39f0095205e3358c148e9716543a547ed885e13b404d84e487df0fbc1f38546819303246ac80b919d1032605d80c919c51f5605d80c3018e31aa0ecc9c90b2a075e2ce88a883ab075c0ec81d51845075e60f81d719e11f463f687d501321f423f6c095012e21321a5c3b5069513160168310836706cc6c3819b1b8106ce0d381ad1ac906ae0d581b31ae1099e13b82670cad0f5e40b80990fd906be0d783d7098904d609a8ea29057026404b87f08fb3055c0be47cb835a1a860d38d408c8f1a8432381a119711dd63e587748faf10cc415475989aa1d62396c3b315ed0a860dc803f808600f4020803f008e313c618834501aa1cb2009c2a100251d6621883010eb110a629380f086970d141a584288efb13442884647834e06c465645dd8aca27422ecc1d903ae325a253c4d91c59034629c8543094d004e00985d880d7177463f4069986e34b407c8c84802703c4009806900da018403586470016010400e803f0a4e226c3be85390c7e0af4068817b0f97069c0d881ad1ac50346293803d0016010400e81f70f960602044c64f01120772067c0cf01a22e023e7c0f918711f2e01e804109ae07ea3ddc5390f751f0e73783108f7f226c0784527808200fc293430589aa0c12128c025004609423dbc4d503291eb6269834c8f4f01fc02b47a5920e059c42847a382d2059445047a18a921d52289c8350136296a279c4f30a250a6612181b905310fee2b083fa8f3f1bd4401851289df04a457741b589de06d21c9c54d07251e6e0b482790482164a1a7c00f069d1e56112867c8f17092408a477989ae07421d0c4310602052a097c3a1025d04ee09a813a8eeb1dd40d0819b1b011dd66b881a91b611dce2c381fa8edf21ac0b488488ecf0aa412282948e3f0ed4308449f89aa063a111c0fb01ea30ba0e4c22303910d9e0d78366892f125c6e78e0b093e384a24bc71f1b96125c6e8471f8936126470640f7982e320407b8c868983130438f475182ca059c48947458e8a22f40b2885e8e8b05a40b38846898312ec25f84c115991c7e38f8ad709722b3a38fc4b7097a2b7a323c64700f5031606380c5016a343a364c0c70d911c3e05a8c7c8423342c0d88d26841b08441068caa8237046c66e4397851a15f210fc1390155056e0ad821f0b990b6e1cb82db00951bde26981f88deb089c5e74137826e02aa356c0990d590ff61df83fc811700bc466808b004d1b86025802503251b2605a8cf48d67132478a468f8c1a13262f185b0893b05a411c403387b6167435983db00661bdc37a40338d9213241ed8033006200bc38785630482027c3708009087e1d1420e876f0762) (ReplayFast.packedGroup 6 0x1e0c3b08781099e10dc00085d48adb18cc09e44c78492073a144c52109050a063c185850ec21c9c58182e505fe058c0bd81530d2a0a242b68281098e165442a44c7898e165444444c7898e0904461456d8b2a2192144c56b0ade0a042ca856d09da2bec2f982ad0512206c723882685130a24217456f8b2a15bc2b6894b0ffa0a2446246958ad21a52358c2450d61230e2b683c883f3230c0fc43c981360f2203ec07d03f5244e0b886b4877710cc2cd83db033e0eec366490b848a06e473042b9954210ec54442b780ea0ae415b49038b2a24062ce896e91ef166449842f185e21eda475c2d5095106362e4818c8e4b026439286e28dff135c37f423d80ea018c11e48df80ce0d2225dc5950b3a12ec55f48cd8b920ce2345c06500ad103e02a81bf081d0dde418851085b71a2c01482db06ed230e45f81fa914701dc3ae45a78a86228a1d0c3010b4e0e8206cc0d9138e0dda451c15703a1217e2e1833c900b3c1428847c5801a016225fc4bf0b2a1f12333c66715290c8e20b832306751f1625d8ad08e7b12fc39e46cf89e21b3a279c0130d9e13cc03d47b98b3a01aa086c147021916162ca85848f3b15342a38583033d16162ce885e88e3161428c44158b721e72206c40d082a2a021dec3bd08e10dfe1d9837f1e291e0e2ca87c48eff206421e844113cd1c6626887188e7f16644f846b183721ac225ac24109691cf625d89fc87ab1d9402842838282102c141436383720f521afc1430b760eec1dc817302da009a1aec12b0155046e219819f07760442089c6c91a8e02ec670402f876a158c13d802e8173046c05c811306c60d7c1ae8c5886c737e41b18c5a822731746fe83611bf5044608981108e6f02e46934715831632e208fc0eb02fe212203fc07f00b50026004811e8e13002446646ff8012228a0e5c009039511c60048470836700240d945d78012175a246c00909191bc600486f08dfb00244bc412f801204ba216c009085918ce00486328c3f002430f458b8012162a182c0090609172600485c887a300241e846cf80123952366c0091c5d01ee004807a804f002401346b58012389a32ac2e71009145602d807f0a2911562fb86fc8437115410d46278c4e17120f6c02103d9137e26f877e8227195408945cb8bc6172a1cac4d10729172e12082588b77230c0e7447f839e151435543db839e15140cf42a79b3e066c6ea42698342340a12bc4d10ba9078e1228189054e09c20ccc413012e11fa019ccad0336325a004c00904fe1ad2018c04703c500260048708805f027c12082568013066401980090b9612aa004c033006200bc32e800907b6166413487b90f06027c367403383320a341ed8009006610e42dd87370dfe1b3458b873e8333237c0cc873d07b61c5400448df833210742be828d00651b7e25b86de8cef19dc660438b871602ec02247cb8f9635240cd8d52918715140a148b380b2042a457c05309b207fa452c6ab106f151409e48298b2a01c2256ca09096e2802068c5430a7214fc2a284ad162603423eec245048622ea395c4d5060210c439547a585ee1eda3cbce5f0a6a06320a7c433029d12c629a8537083a12c21a0c34104e9142e237815303a114062ca8af080d71e8c3d2406980d201aa07dc829103a110441b40f58a02142c6f9406980d203ec07a8c2c8f0f23b43cb88fa8c9b193425f878713fd193650884bd0f0d11866af84611c31131e2ca87dc824b1654454411f9c4e050a08dc64d098e309c1b18d2082330b5c17b81cc822f045c08f8119024a34c208bc11b022e0484672411b8236335a3cbc911088223ba333c6671571115e21e843b13d5114e22b8d5b08a626ca22bc45713651b160b387968bb3176440b45039c2e140c6f7457b94ce104456542c782560b1a098c1310215137e1ec86c5081627e226ec4df09b911fe173857b08fd1dfe36289e8843b178c73441978282104410e409181be3a8c3bf8091004601dc0cb84008fff02543ff482b9056206c04a88ea91470c4c55448a191661fcc04d891e8d3b1a74734489f992202c467645938486164a44ec1f7015a1dd244cc0cd0ac6260a445c59913d916fe2d68aae8947156c2514071886601c2296c1a10b7d037629680dc8def08dc37b44eb882e13aa098c1311d1d06de2ae81b690d7094c50d45bf845616fa40cc9e513de10fc4f6477382fa06040aa8772875701f41d54325899e13c4192899481bb14d42a1853b01b91ec61128bce8ecb134c1c944938926014228fc51f0a6e39ba249c4d909251c8611582c88d2715943b586930e3a089c2824349867a0d2419d46fd848a181a1fbc3270ad20edc1fb44df89be2b7c2718ae489bf137c2708adc89bb2b8c57584dd15d1128e23484e3094513f617b86168887110c4aa89de83ab10c40a54045808a075461042dd88d613f2128c25105b91bbe04f82748507027c14146a1979e0894076445989721162170c4b705c2097233ac2450ce918f604c88848baf395416445d18ad61d52287c50f0b1114ae1f6821e893f0bdc24f44b5896a1bf2263c64d1a35011602281d519de076c68343d787ae025c04a88e6852b01f402d42898136141a06cc0d906ed0586267816084c7131c2eb8294839712340ba847a80e3072c03882630c7a2a4a131c071083a10644f54071839614ac218840304c628a451e8a330282)) (q (ReplayFast.packedGroup 6 0x33e06f8845147a22c402389d3039e08fc07b8a9314ce0ec44c18563108a0adc13f8231012e197c204862b0c6a17dc31b821305a2078c13a83e305a603fc0a88391019d03de0e785430a8a0a8407b807102850ef62e2888081bf073c0c6824b0152037c2ca859d0a62240c27289c3153e22a454080d5077906360e78543049609240c680428537298414d8a5e8777211451e88b1056e0eec0238c1e87b7274c4228aaf056e0eec06a8cd8877b059c04f8cd887772b6c0b388b085371714444410d821a0444014829a877308b46bf40e980ba016c00680e8823f091c35e82b9023d0e8e0ac83a2821b2be45704009886600241d081110772018c73b810c877301642e0802908fd0e860bf86608013010c25d84330776105c0044395851615c21bec1930f8e1e2a1b2c137015604ac23a435f912a011c5114357900608965e7822506ad02d66a480b519f10d5e35582c88423062c0dc8da8801305c40bc80090d6a0bec10843298cc209aa183c61d14fd0c06772890a83df105c1db81ef029903a603180e885af02d463642bb8bb2325215cc07507f101160588044856f2a4c04f8982855f201c32a880a85430c1c2c2429b822201640318e768433119425085a90901075610c81d484af1b040dc8730846b1c4455041e183c21222118ca9314ce0a6c422422192c6165434d41e78b322af20f0c1e7043212cc0f082b8843310f4553843b1515079e0ea84b30ccd075621e8abe835716b40d585bf08762a4a0e3c595081906ce21589de815f0ca4068404395fa02bc3208042833b086433e41858de6066c3744175913e02f4387414b86620adc08f412d884a0ef401341278366166a07bc14b0b0e0612021c44f00861d5205ccd250162334a021c0430172108c14680f7085a12aa07bc0f7008602e4211841f025a0a343eb8127038e04f41ab853f0f5902e61cb80b8825b10cc21a8308817303dc021812d018205d41ed80b9033d05d602180c101ee0c240b9c00104ad04b607b8043086610d4060830881ef1a7c0218423051a229420f40f18e36083a021c0af008502e629e83b9005a0e5418640af851a2bf2034c069033603da021c127015e1abc0008395008602e4016835705e615b42a980f081731abc22484230e6d02be05c86af02e602bc0218737005a04b41d082f302e905ce2be80b9889e108a057c6af015e079c26f8043017200b40b982f3060205d62b68527054105ce0f3864d0de102e605787370d5d02be32e84228087049c0218175015e02e2096c4ad09be13d470f80c58a12175a05cc397095a137c22b84471c3502be2248422808702e40218237015d010e357816d02e6010c2b682d70d6a075421180c50e6a0b140968587033907560ea82af1c720b2a057c231015e13e415d40b981721b4c0d7419d829201841af40c588461cd416286ab1c7204b41e881fb0aa6088205cc16d03ca07c41188235017204f42e685390a8623ac06840b98d5e197421181bf06fa17342a380c501720b04225819d06c91cde41b814c86fb10c41be4365925e276c4c2836513b6275c22089d4882b04dc20a4735851a0b2a38dc6ab0b991ac63588d5c838308cc15e81c101d9083e1078e8b05911bf637e819b034235fa37ecdad035235b2357c41f0d3f0e5c57e46778d3e068433b469f996a02c467f42a18e9a1cd438d86af0d3e0a843a146578e7e280a133c2670cae34441368dbe8de3151c39b8dfe8da719ac73f82c48d6302d469346ab80ca01d40a444578efe206422b89fa8d4b18cc30fc5970b3e27ea284c7910c3d0bbe293810e838f0bbc0e340f581ea387c6f885091c2918ce3ab89f68bdf167c54044898bde1222311ca7d0b322a4230fc7491425187604f896c891329f45648441091117be30e85ef09111846507859913e9175e3528a0e8b770a3432e45218a420f1a0fec041007a07f21fdc46909c60fea23ec469076611f22cdc59b0b760c1c2c541c7838e04f20e5c17505f6072a2eac16915cd10b645287d705e610b22c2c2f30c6511ee04b80990fc1038605585b900c604ac459408d815202ac04680e0839719840e5847b0a8621720e3c545038d12b639e84ac8aaf155c44c430585e20c12298c501124d12ee298846d8fae12ea1ddc7d7077509ee13d862287b710cc1ed42f188da0bc2067c037019d0dee2bf86f08117226c04541cb86f6072a2b7c89b0df910b621681268a8f02a4125813c8a631f5c30f426b8ad20c9c1db841704d514a63eb850388fe07740e741c7838e18ca07ac0f50a0513ce219869089d31a5400287aa897711fc355817912250b1e0558137058d0fde20b83f6874313541d041578ad6055c3aa43c984820f221eac24112510efe20b84e8849f15fc1ea422383c2199a0abc6bf02ad039e12783bf0146039c04940d18a62034207bc0f704461f3c697447d868a1ac221ec529087a1b4a207c5430492092c2e4861687830ecc30843259c7e0ce2140c029081d055e0ab84ba83df04f40eec2fd05d618ca0abc1570f061d842c241cd834607720abc7830b0a133c581801305020144033832509e61c9c176856f0b82051423e8157050e0bfc0bd850b0d2a0f040e6810708d6152c2b585950b3a1f240f789c3115214342a381b9176911f623e86cc857719ac257406780ca018c03381470576175a2b7c7830f021612140c2810b0a) (ReplayFast.packedGroup 6 0x80604b8095116d07d62cb88f483e70a9439041d38316006a0cdc4cf0c2e0ce416f83768287329c0cd8cb6825f1504243814282571e7c6b8402d8cda1c74349802d06a504861b581210d7e220a091c37d00350486090836a810f11a42718086824310bc4ef812111c615240918a5302ce29740e9804d1482250c2b1827f013e19a412083410bd629542fb86370aca034c139827508060a94154858f030e0f944cd83e1062a0ebc25787bb040d048614680430c7e048409789428247133c21789430246238c2dd830b0f3e04aa091c253085e074c09180010391048e217894314aa048c4ef41c9899e152c2b280d308d62c0c0e186931cf61f641f780d68387397c267872703330ccc3494149809a0a3416d412f8aca2954185812311c604ae146827f0035048e0268a410ac609e404f8340824315943cf8a5d009a290426884cf14ae285c52984670242159452a84e304922932090c4d1142e295c52e8943009a290472f84030562293207cc167109d036e521841114ed02be3dc80ae810f06e41228262806b00d408e846f0a862c0c0268193034a073c1474085810a06c40d48da4810b37d40d68d828103066423089b2809315542284035809a1d5200dcdbb08fe3534040801b029204ac254401b806a36dc1c2801b08fe35340798103021232bc69c80870162030c67d8dbd025602140248db5059e14ac6df80f91b66036c423831881b700dc3078ec51d5e3b2441e80db0402370c21383d1073636e207cc2c1035d0216091852b1b7d01265cb8b990b1200ac04081f506e607cc1b34035995e11fc6a680b1018633ec6de812b07e202aa00dc4a9189611fc6a6812b0942029400d804908fe35340958caf03be34e407c80a5010a008c0068021058236cc090838f1b4e085c384803480930e241c38dc3025e36fa01ac035038607240e98dc3009208545764081891a02040d744a999f602c465744a18a5a36aa246cd4d08ff02f465740058a16001223cc5911b45010635f84790e56010223dcca9033632e223cc4350a96135c38344758a9600043914101812a09ec0a0810088db120c156852088a7130470244518ac2156c4c142bb85761f8404b88ce857711ec04a880683b7102c70e4045808a051e0ed82ba825b051c03d40af815e1d440b48852815f1d44455401f803e02bc09643b580860a142e9438d876a11041c643418482062c1a08afa81af11ac2b284a90a0a01e411380d70ed50eb633683ad0d2506d625c822d031606d457d42638552098a21cc43913d510b6116842c887316644f3442d82ca0222169c2d30af510ae4818982882701f423a440f899e1d7211ac88502ca2392111c23504462a221bbc37706711036346851087f30bdc06041ed85f611b20acc1ed02b108d6111823486f3030c1bc83eb817631ba1b6c7d506d90f8e3d3877487b702a4430800d0046079a06fca0301be276a1eac647078f030c33b41f782b6200c0fb43bd9b8e069c70343bb902a05321cac4d50aed0e4635a814c86f732340588ce686af1a0441584e107ad031622384f5018a115c701425784ae1f02037c06f0ea907e61ab828b0bb501f603e81f886af16642ce8356860b0154006802906090b6e3c082f7093e13f414382db09190d5e142891c84bf396c73440dd81ba097c0ca43558b3224521a5c5ab0b32167c56c4343868a3662080ce5702010ca60b481671095076e40b85d903b632ea186c4ed013210ba180c59910550a6e2cb85ee849f26fc2cb89c283f72cac11f41e786aa0c340a6411b947a0b9c533407f83ce2b8a020c82b0b2e1a0201ec041007a07ea004c28b02ae174414d80430a9e038c2b5807f08060ca43eb8433049e14a4180819f0236002429e8342865301fc2ca82d28603134417a872880ff0a6c07185d105fe01fc0b185951e1a240c1d2855904ca1a241ca42ff886a05ca169c41314b10a862688e4c843714cc3614151804a1e62071c15701c5052e2ac890081c705442b5821b0b2a11dc3c6859d07d6240c454811f0b6e038c4e183010ca1047e08f84c7048e052a14dc1570435092e12183d4849311041a5423f85ce0f1a118c2790ba9078e1ec855683af12c473741998872114a03fc56b0eaa1afc0ab807f03c608c40218661065202a40cc859503ae16744b78a81013e059c67c4231819e140410dc5950b3a24444b7879b1589078e2b58595033210bc209869b0b3a086c2ac896e81bf0b9c4f1407f81be033c2b5859503c6010c2148503109201fa0f1c5010ad6167448184ed157e21ac25a40df819e12fc2b584790b2a033c492856b0a6215c4341865301be0ef451b4199819e14020c6cca90352330a0a8c56b01e31afc3aa40cf8ba21afc067845101e2055c3c6859d024a16540b2850d1b3503fe26b871c81ef0a3c16540f1819e0f7a074c56906f5033e0678b010ba1033e214804305fe0bb42c5405b80b61a1c28a407f8516033c2ca859d00fe28cc0ab85310b2a03a42ac842f0826086a074c7fd12960664209851b0435037e10d85711c560a6a03fc07f019e16542ce8a331206010c1948595082e167429884e511522afc1ab804702ce062c6b68c3d052a031c6a040cf8086073c207875480ff063406780df039e092c12480a90b32258c2728531139203c4183804702ce307c03f8774819f037c0e7824b019e02a41dd80e907b5)))) (q (q (q (ReplayFast.packedGroup 6 0x1eb45428459150d00f6309803d01a62a2c2cc81fa816f05a417382590be217cc132846c813b1bf405f803280e702ec0618c6c80c30de437e403d82c200f403080b70afa09dc72f804d0a6e14e42a880db00e6224c2cb889680e701cc09a820680e7255c548807303160d040fb809d054a0aa44d481bb02060db2040c89310b6020444640db807a01342be8061092a036c161835d07aa1bd405687c7010a011444984e1112d036e08585b906d901ce04c8073148d02060c582410ac211940b486210ca2196c2fb831704ea02c44c3403d80c202dc24a804d007a161c26b808d09ea0204548895b15122a3c23286210b521162040c0810972138469580bb1c3d02064ab8a87151a12dc0b48388807b397c299804d00c212542be83931c6a00f416188030102255c2448a4714fa062c2088dd4810312e4040894f0316354c0638dd6807b397c2998549069a0e4c2538535009a018424a857d051a0b7401e80db113a03a408486ff020a0e741bb8a9109720612084c151098a0cf206dc10906d9018624a8161009a01842c3879f01b608dc1b283d4830b031c35840db80c2161c0b08e5f0a661d4c24a838d0476036c2e0833c81b712540b080610b0e10cc1c6857d057a0b0c0268e5f0f3e14d429c80b7072e04743e580db0b7206ec09840db8d9206140b480da872f15f4026828d050e0e3e054836c871b1e7c026832185ba0f52030c1611cbe14cc24a87ad00a2018419d420b912e138c44840618afa397c29987ad04361d4c026806104160c841a4420b809620c403b8517058619bc73b800d11a90586309843881cb077c05287c5021502de30984950afa0a3445c88f9071a23d405b879f0416133c42788f1061617f205bc57d051a397c45c818b01ca0afc15e813702c2375c68180b71aa505860e488ed1c6a16f2072c57d051a23e472f88b90316039446482a91b92371425b843911e20e640e4841111c103962be828d071a23d472f85350a7222e40c586db01da06ec2dc80e5016612dc21c88f10c2e05842e440b39bae340c0598cb8871b15f4146859711f10e261fd85a9074909e60c5827900350e1e2cc8a8a870b08b4018429b8536188a1bbc5970b3229f20fac1f511f10dce1548866858b1ec440182c486cf16640e4435f9e2a06421a9c43b10590d1e46b8095101900ce01981a90342324a196c18b0245053e03983cb029d0bce178815083ef0904436400b803a002c0bd40ff8b320642016c465046205a425b8628803f010c07f801f005907062cf8120836b14d43d24149899e1c9c0cc8148826b09e40da40e98f8e07da048c2370381019e09a809080c3018403340d7812a16ca00fc57f08d6152c26b831303a2007c074402d81ae0bc473d84d70da200b20a4c4cf02921c9c19682f300590cfe47b89348667166449a432f8eda277a18ac34712d9082e3e380ad0ded072602d87b50d7e24320e1c4ff0f79052658182f101ad016e3de821700b624241ef890f0292048410588d0829305240c887dd117617f402d890910a206e41ef890f039223bc1d885630386241c233832f0bfe1d9c48841c38aca2c0c26781c31cf60cb20e4c3df121e0134468414980b624240a4890707be243c2bf81c88293014402d89090bfa052402889110fd20f7c48788fb01a6100c45d867902421cb431588d10c6e01340db88ee8293214446e83df121e034c201816711a2082c09086850ae9016e24a83df121e17f442886e5062a241c267891111761e7c0c580870036064402887e911a205240eb88dd00b604840238685102d0c562fe885111762444185c4b70b8a16a41fd416b848605ac78885f10bd60a7c77286150b1a05ba16ac59f0321093e68680b1198507ee4f9804d14f1064612785df03220ccc4658989009a0b5410589a3137a26e4090831502d202641d881fb132106464c489bb0bbe01340c889a302420ec449183331196177c36f830b13710cce2ef85bb051a26ec491837d03a50c2e4918279031615841b489a3013e09d42fc86ad066604820c8c92313760ccc4dc86191346027c0c584b7131210741cb830b03220d9437a8d028667075c4c443158012270418a88cb09a2248c2dd828d13761e7c0e9c21703a50c56491800913820da413c8989009a147c4d188ff02410b5606984cf16061c9c349816306660b54196861906290cb606b871c862b248c10b861308060484267866d05ca16ec46580990b961b5a185c8cb10d2189c11842df86be2092158c9ab013e24aa0b9c41d02e61d3a142c28510c505ce20e8755083a0ac421882df061605cc487430b882e107415882df06ea2b0c185825314fe0cfc56584470aba0e3400c831485bf0dd419f8417083a166416f8a930633210455d42df8b3210744c142b1883a0ac43e44101808e0402158c417083a100c16f8a3114fe0ac44b6431584862702158c2b115950c2e20e846308ce1c0c55b42df882e10742cc8a93083a10ec2cc89630e3e190c1968abb13050b761ae813705910816450825c83a308140e840298052212216dc54b05b90b3e0aa848a85831b14456816512290a160b3897284930f3c13f824884c70c9c2b4826b082e0ff2046c8610119085e13f8217051625b410b82770c7e14e4142813d1175085e10b859904930a2c4c14217842e09dc22442178b320a1446242158cca1b8a103c59712b5) (ReplayFast.packedGroup 6 0x1e4035877480f31f9c1a4406580e6397c29a87790f8e019403ac02b07b202ac03b834880e7397c29a8053006600ac1ec80750f8e01ac26b81951c8a01ca03ac57d00560f6401980530f2e391455880a903260182035c02b07b215f414687c700e900562be802b002a133c2bb83d9051a018c3cf806480c702a41b28286802b014c019802b07b2018c00a80a900f2009403540798066014c031802b07b200540548311001e01ae0c9806480c70cf40298033005615f414686bf02fa0f6422186570652364c06f85990365014e0a780630afa0a3401583d91cbe15943e380530fb601ca029c3bb079615f40318e5f033e161c2b287c7051a014c01583d903ae01ac03ac28700e702a4032406b9cbe159401583d901ba1afc319845700ca02ac16e807707fe1ae43c881db13e50196040857c80c70eec019857d051a014c01583d900ca0b0c035806303ae0bf43d38073022601d40e4878708160a9a03ac169011a08dc1a5407387b216e4034807307b203ec21f835280e70a9c061814280c70194035802b07b2018c43083db033e161c2bb406b81a6200a032c7751cbe1594112404f81a6013a02ac06b028213da027cbcf00f21b82019c053005615f414680330392102c02783d900aa02a40558021050e01d43c385cd054d013e2be828d006600ac04284350862014c02740558afa0a3401581c908160f643c380b880a71694015404f8392102c1ec87870602334a020c0950fa500ce2be828d00660104027806502f9013e02080d30066014c039802b07b20e5402780550efa0cec1cf834880ab15f440182bd051a00ac04683d9047a02ac0458ca51b1235b467a826d01b5013e019805300e607ac015808b0afa0a3404e8054808300cc029807300560f642be828d08860104027809d0576329204ec1650fa206a4660408d89ee1d1414187a280ab32946bf87d1045a1a02027c0730066010401583d9088615f4161802b07b2397c2b2880306da087c046404180560f642be828d050e02a4027802b07b215f414680d30f8e0a1c02a403380e600ac1ec8033013a397c2b287c70642397c71a85350afa0a34179802b07b2110c16180ad061e010422b8cd2815b1edc3ed838e813b0214019802b07b215f41468e5f0a6a1e9419e87db06e20be4054804f0ee500ce26c805300e600ac1ec84470aee00ca046c02b07b2115c15340338afa0a3404680331cbd0236339882b02d2397c06d856507ae062c25b812b074e1a02019c56500560f64046803302d2200c1118142811b00ac652808b8812102c090408589b2086c72f40538afa0a342a48435092611d404285b500a60b0c08887db115d02162be828d00e611d413b802b086a152424983d9011a0214045817d0132048420585a119ea08bc3a9809f058621641dc8948811705940b4863c810b05f41ec8085194a31b41ee8447194d02160b281690f461dbc359888480e710c439d405785062cb4090404b81520d9400680e08057034c015403d8b2e037a015c57d051a042c025802b0fb602a43e3803d06da0b0c1e3403d80ae15f413b828d007a042c025802b02c601cc0c587db01521f1c1f58cb480e722e405f82e112a1015e085857d051a00f4025802b11e6208404a87db01521f1c1b682c30c8d00ae2be828d007a042c01580570096021404582bf013a02b445c88db11e2062c25b80bb016603e403980b119e902ce07480b281771f9440b8047109e03a465c40ad8afa0a3401e810b0056015c025808501160afc04e82c3015a207c4a88a1f012a062c13d88170be2011c14e888d01d207fc5878587017502b60b484b700e6368204ec82111e6254c5108a83012a05a440b8c6d1936011c136888f01d2324a045c57d007a042c015804b06da021614681370b7202a41ae8021001a008c0c9870900d220043f287f71042207c413818b02d20aa46b3404b8216397c29a804b0ef2047404280ab047a0b72042ce5f0a6a012c08e84f50afa042c3bc802b06da0b0c0308085015a0e2c105888e809715f4085828d00960a1c05487c701030f54027c2c306d9012e02582370af1012e2be87c70216012c161835d07a9012e0b08e5f0a6a135c0ca82ed05ca05dc0eb8057062615f43e3828d007a042c13b836d026e02ac045807500ee012c27d8119009e02fc34083d706ae12e40c58ddc809f013c04088f3148a29b41bf89a68103125c0c5887680af058402b8065836a397a02bc10b0afa0a3403287db01520db42be810b051a01943ed80a904ee00ac02b82c307a901962be8277051a042c0158057007a019416180630b72087c034845b103901962be8277051a042c015805700ca0d7404e40658afa09dc146810b0056018c02bc6f5015a064c3e3880301d21df401080a90716223c040884e8057042c0b0803d026a00ac05681930f8e2f3c401800f00ca015a09ace5f0a6a1e9442f877911be22fa015c57d007a0a3401587db037e042c02ac0a907a900ae0858161007a00ac02a80638afa01861b682c300c101562a480a901560034011806300ee0154025800109b21c3419b402b807a04d401583e2826b0cf40b0410b809a0582063c16902ca21f2027ccb5018e321a019c033015a064c5e780e9009e003c3454103815a057435040db84021fd404c87de813b0274171405780aa013c02b40bf917202543fb40bb8192)) (q (ReplayFast.packedGroup 6 0xb0c3ba8203001a014404e898c801b2bf400880430b0e16043d6817d0cae0ca4161800d0362325a006c5870b022bf42f687ad052a0b0c021800d008a0104425409d80a202462cc8988801b0b0c2c3858115fa1eb42f6801100860032011c04315fa161c2c0861f0c6600442f687ad0cae02440be8329013a159432e80a1058632a40588cf9001b0b7400381df001a2b8401140a18b0e16043d68011008605f400a854901420b2405a8775009e1e52050c5870b02029204ecafd002a187c31985870b021eb4008804302fa195c194809d074a194413080910a92028405180a5857a143c6c580b51b4a14ac23c40a385921ec43ba40a1858636043ba81a10206128c4c5409d842e361a048cafd0022195c02188d90f3624d203bc05105a901c62c9818280df20bc319406d941e23644c6842d10f101a6021806386ce236200ec647016209a4127401782ce2b6a008c011099e00541d6801700ee103a00bc011099e2012008c44f0022013400b80630039005e26780170e5d019e09086a30321005e00b8011009a02742074017802e007635f84cf0b4e15e400881d70c76047429a863f01220b0c13b8015031e0b94026809d0f3e100c22d805b02420da458840178022013404e819b05ca075c35f8287099e01b40b185e9073e160c3cf801500de15cc0268403042e1b2c0ea878703a62c6c0504011802a15e435f84cf09fe010c00885a7067e02ac0568573058601c420c80a70d261e7c051835b00d210042a0852f03a2047415d8ad30eba007407683810752019c3128117002e06241068cb080d31ccc0ef80a3099e005435f80430022169c2bc80ab00e2029c349879f015a0b0c3df823b086a0c140598077014a0a1c034845b101102ce00a80710086133c35f80110b4e029c349875c8147133c00a86bf008600442d3857900e2029c3498419015a0b0c2b9823b0a96000416c80a30b1101c62bc84cf0156010c35f833f0b4e0054119854b013a107c21c879f013e000422b858907260ef41e68071031e0dbc154806301da231c3ff8c7a815b133c2bc80ab00860cfc119863f0cba2f3c0d281d30ace018c0498a0b13e610fc13340ab802a0af431f84ab0a6a086c1e68194814f133c20683e700020b6a051c401086e228c07240a188e6252a04ec14901a500460088e7b0da20bc43014093870e29e2047c1c91586229c0448190811b236415488c68047195c071808f0046003415d81e708320d1a00bc0170639022e51c887f0372265a042c2e702d2085c05b85230a4a120c3c7823e8107026c10e825a810316643f8407d896e086203dc84b11b20c2c469407582ca0e12039c59f118101be2a5815911990196596895c80bb25044098057147d014e14b8aaf002a014c4828965052e2abc4f7841b083a294453a405392ca09fc14b8aaf0b76014c0c58aa680a70a342dd8122809f0fa443040138cba013c00982cb1006069c00d40138cba0b140d786bf0cba18fc2b380c50c7e013c02981f10a6615242c48e350ace0b1c29a865d0d7e004c02e86ff020a13bc376405d83c21b2a029c65d058a0692027c63f0ace0b1c68980b1199100ce0e48369006500fe264825c8077072c0f6803b0a4e1d6436086a90f261d6c12b803e80770bec093817102f205cc1c840298052017200bc0170b2a005c2ce87ae807305940504037820e131c0de401780a6013c00b828d0b760df42d1859900c9005e037803900e6005c01d803700ea388c2488785002a10643b84075802a00dc32482d10636035c159803b00ea107420d875f06321c0203ac0150e7201d403cc419087101d600a803b07b20c6420f86fb109a1a62039c01500761b5420c86d906321b1a01cc017002a100c01b803b00720f4c1e1864505ca0a7c03985fd07e61be437384cd0cda168a039c03b006e0f4c321862f080d01be00a806f0eee106c3a0406f8dba00540378763083a1d02037c6e30c6a0c5c579870480a71ea43c487af002a100c029870b039201bc3bd841902420264247406f802a100c01b8441014d01960e9871680a70a342dd82c50b46074c38b85990e15013e2cc87cc804f0d7c0e4401d8d4e0dea004c00907ee09ac13180a306461132004c691003a014c032807500120efc17d807305fa0bac1ac858700f6013c0138155051e01e403e806e80f7161c03280750012014c03983bf05f60d6403c81ff075603da03cc23709ba13d403c404f80420efc17d807305fa060200ec073077e0bf417d801d009d014e029876500ca1d5203cc28f03f2114a03ac3bf05f601942984073885201d40b684f3077e0bf4175802700e6098c1fb80a31c7a112c782820f163101ce35f807502da0efc17581ef05f6014c2a683b703ba0e8c2b384170f8e0bf401384f309820c8c03c80e700e602040f481c500f6020c20281df07a9020626082a30cf6077c0ba407986760fd40498ea3025205d203ac3bf05fa0bac214858a80e7079415e856e80d7002429840658ace39ba030c4d3046e104a029c4170a660edc29f853b0f39013e3488587030207f201ec6190ea900ce12a81c8805703340f18a92802b034c2be802b07b200cc029801500ca013c146803d021201d4030403d87b2110c18486570c6612f401e8e08809f200c37a804f067618cc22180f480cb00ac1ec807300ca013c19d406580560f6400a807300ca) (ReplayFast.packedGroup 6 0xb4088808300fe0b94201833481d714c423387c88137094c002c005013502ee08580ce8137026c05d4091848e0cc400482b901d502360488b0308d6023436640b58eaa13b4021811f0afe000c104805b086d00f635f81d8804302d4053400380060032004c021049a390c0aa8132800713ac01e8417076e002400183f70272139c2c3810d0899002630c84170e8e01fc03580090a62076411084e50b8a1964155812d136a1f241a2805281c301fc29884ed005b03842cc802d019d04be10b825c802f005c06b412d85ca0efc006412b85321f22094c4670a6100d601a80c081170d1404540e781ce166408440e1805a10aa069c0f100a102de0a2812c816b02d402380e0813702dc04d80b2819b034c2cc80cc824f166449f4125896e254208ec74b017e10ec061411b89fe1d52012c0110049028605084208233085c327403b83ae00ea055c043015614a208bc3170b9d02f63e58175017a06b416b4025804a003c3e1834e80ab05f43e5847b00aa044e0d38c92822320fc35b84830c6a148c4d0410d89e21442002c5990009042e2cc842a800b001428940a5800a0292050c00501410426002830680db00140364017800a005a047c005011d022e002808a8077001401d4105800a0922015c00500550406002828481fb001418a40fb800a0b7a07bc005056101fe002807e81eb001408d40e9800a06aa073c005056d0396002864a81c7001453f40e1800a24f206fc00510690376002888681b3001445340d7800a22c2069c005158d033e002896c819b001457540c9800a28f2062c00513a5030e0028a92817f001456540bb800a299a05cc005133902de002891c816b001443140b3800a2112058c005112902b60028824814f00143fd409584f6025407e405f95ce3c44102400580be0014006806b019e0bec2e88617025e20a4242406589d2054c34a40058b2a15ac3aa805f014e11ac267800d0e4e0b940328445000a1a52032c157051615ac0e380650d061674217862d1c8e2a02053c0ad00be15ac078856b0eaa003405382a109f902b6056805f019e1f1c2e886bf020e16740c880b10b2a2afa058c1570ad6049448182110f9102b62b580f10ad61d54028805f099e029c21b807a815705fc219806b0219029e02d800c814b085c196807e8147025c32f8409154502860b98422806700cc128409d80660672048c0330b5d0236019842480f700cc33840798066057a03bc0330cf901d6019858880e3158c377406f94762542036c91d0486274a035c06b05ea0c941ba406b8a3e1d52033c169046901962ca814b0ae1017e2b5806a80bb00043a94053801a1794026805300ba1664036405d80ba01bc2f2828d0b760b1402f894d03a6024a02fc21700a6111c02f895d12c210fc25b8e0080bf0b14223809f00be074c21e405d80a60d9c029805d0b32257202ec5e5002a1074037805300ca00cc120805d00e210fc23982170132019c24980b7144d01c62af85e5002a100c2cc8121013e0852037c0530bca29ac00a841d152a111c1118a4f00de23f44c9895e80df29ac2f2828d12be151c10b8ab480db1794008883880d300cc249406385ce0a2411f405d88be1d3c02e800c80bf0b1c688405d802a107420d805f00ba014c031806480bf014c02f836680cb166453440638b32019202fc44f0bc9016e267849f0f020bdc178828101b1007e26b80150cda066400f4041824202640e440338f4211c402087a10a92153c147854b0a9e08dc0be8549006501062a4854f03f100ce0578b7c805f0d142f3400d95fa003402f8656804702644e5400d95fa0054034800d0832008c04c832e8047010402d8afd02d209742f982ad002a100c1978e691116014a006cafd00d205a400a800d0872107c01780230086010402d806313f624c401989890bd60aa422a402f88722bf400a8403001a213422b8063126220244f68095005d018e19982830b32203a02dc5dd15f901060208afd00b6017e00886a480b7010c0318657005a0cfa018c495058a09e2011c0010725003630880430b0e160457e800d0522008c31980110bda1eb432b832908ce085c01888d9109622d4046855f04fa09142ff8601063e0cac02f8481039a09c2018cafd0086195c0188565042e00541218f11047228142f585e10bfe198c2fb805b126a05ac42b405b8cae119c02d81b904fa0ba4265836113b5016e121821715fa21e443782a9093a181c03c88708063085c0188593096e282c4998875008b085c32785eb1dca09f2018c07b1169008e1da800d0086008c25e807080470ed400682910086161c2c086570192165c036400d804600340188041941616644f940318b0e160457e84b7097201bc32b400d8046161c2c0800d0c6612f432b80c900ee008c0068633097a165c32b84d50b02161c06480430c66236443c880f02ca085c04a825d0be2167c02f89d900ea21ca006cafd0046197402185870b0200442f687ad0cae05f4194800d0082014401888d913b624d443c880f020227ea018cafd0022195c2c385810f5a17b402180310872186418482bb193a32140d98141055d00c657e80110cae011401888570fa60a0c43940458086166402d403191ee157457e8565042e027c12082310b3228142f589d9101217842fb8031034609d2020c0911319003657e80110086161c2c087ad02fa))) (q (q (ReplayFast.packedGroup 6 0x1974162801b0d7e00440be802f002e00f43a28d870e4a251c4a2849b093201f201ec03b02fa085c01780170016027c0338cf2805f00ec01e8921000600ec0e4802f0092011a017c03b0392005c2618003007600bc0e48015080618243158637009e029c01d88c4805f000c01d81c9002e00f402280150806238446d805d002223e447882e70bfa00bc029403d807a00ec0e4805b0f65017601d804503e9016e02e8002807b000c022803b002e00f4006806300b6004424f87c700ca23843f288f5012622e404b84b90e29019601d81c9008a005c03287e311ce23a445b81410972027c0c58d5306ba340a032c03b0392020401d821703920504051807280b700ec10b81c9008a005c02d40638076003410b81c9007a011400b878100b723c447287eb00b622f201ec03d0076005c35f81eb0392085c261803b010200ec23b817d008a050404b806301f232641618c8480c705042cc80a3118900f6022803b002e072410b803d11ea23a43f781410146230202dc1410145013e01d8366809300441aa404780761ef2022c00300870134006403d838600ee2278002807321641b98888806f06340d881ad192d00b60018015005a00042b9809d009e00dc0d68174806f0504642402d88f606b4089401d85861aac2828646800f03cc0a08477005a32443ed82c30d56001c282801c805b050464882c3031900ae0018017051a0104001828d002e0c02014c003002e0a3413b8029135e005c13b82410c1a17ac2fb802b102201c40c386468057000c13b860d0be60ab42f585f704820054201851d078a0ec44008647030e09c4154882680531fd43ef87f30ff21acc3fb401980f2083a009c2170026014200bc003002a1074006400b8006158c04f8241042e005420180990d5a171c2fc80cb027e09ca004c65d0005001612180470111000e3aa8005000601ac0064003800a1afc00b800b00060024057817d00521f2407482210032111c1a1805280330d4400c80d1027500a635f800b001202bc298803d044213b410b87c9008a1aec010c119048606e42f88239005a0a7c1b083628013005c26780050d7e2c0c3b08003059e002c06087270b8611ac0e8817b0a220024278867f00a60474223802b0f92314c0458c62802f1d5400b80050042185c2a0814d000a000c0504021800a0bec006401781c2002e0028043007614c4035800301e20e84054800b01a600a4029811d088e024400b80fb03b2059c67b809f0041005e2988005000630ac623810102ce027c058400b800a000c021803b01e20e84054806b0156076401580a110be1f240028003006e014c08e844718a630ac0dc80f6800b046c21780490132005c27680cd001609dc35f81d9085e059412e85f10be60a7c15687c9000a08840428531099e014c1d98e69068a016c16989b700fd001606686bf000a005c0ec816509a200e421a817d161a01d2023c1f302dd011605f80cf006b01140c84005802e1fb427280cd002e13b421786bf03b2002c13b816504ba17cc15680530e5a00d400285fa806b1394066842f0016005c27682770d7e07640b2825d0bd600d42cc819100c6014a01ac06d017e17d4029402b83b2139402382208017005c06686bf005605f406680170d7e0194015800b0fda085c01a400b819a1afc00b802b0016133c024807b017600c403f82cf0fb220ec28882b50d9d00d60ec87c9020e00d465e4065819a1afc015801702fa1f24028804902c6085c000820900a620ec115808f00ca037404480b880cb17d42cc806c8093005c276402b802e13b406686bf005605940ec402b842e005c1868c98802f005c01585fb042e00ac2a3842101ce343a01ac0e5037203fa015c049008600ac01a813c80570414369802b003501260828043022a00d4091802b81fa02940854017885e033400b8049017e033c071876908420424029811d088e01946928c0b00561c6402540658812097c0db4049817e1afc13b80430f92001406c8191019e021c154827d0abe091403f85ff0c020cac14f8271030e1a5458c861b0a6100ae04b80de802f03342088083012e00ac2cc8016806b0c9c068401785de010c05987c9002e0004024871900fe0c9c06881cf011a058c04d8530802f1afc000871900ca00d429880170135019638c80c90d7e0014062842b01ae010c0b1809b0a620194029847d00fd026e07a80ef00a500ae0668083012e10440158599016610ac06180d3018a026c31c80a79576014a04dc3b10c5a19d4723846305ca185c07540838b32020c021809b08220bbc13b86bf0166035c21580d300a603141d98605048a18ac31a8e631dca18dc1668abb01860c9c3e480d102de029c22e83c105fe0322053c0cb000209bc04681290425020e13b86bf0282166405380050105026e13b80b5013605042cc80a78856028c061409b816a108403f8411013601fc0698103082a029c73880ac816b01fc35f800501371664024842b018a091402983b30c0a18ac10984690f91020e062819700a5018e77280d50255016e38e866d02c60b94375403987f20a8430b4027878a178c013402d80720462002c0d3005a000c2bf80b50eaa094c2178063041214c4057800500b5018e0168003086d016e09785f10be609941568063044100b605a80030eaa02ec120805301360034129800300b614c4057842f09ca) (ReplayFast.packedGroup 5 0x6c161801f008e004411b802b00a9007e00f8021804a16640104025800600340268005006200bc00b883314fa015c4b54021800600340268005006200bc00b88431302015c548401f80060024161803b000a00bc00882370132015200dc009000a00ac323400f800600140048277005e0054201803b0e8a013c1e484f6800b000c0008017000a1d4c1b58003001e002400080050ea601a4018802f049609dc47f8599000600c4006804d1521003e0018005001200043a98031005e01a4125827711fe00340268a7c800b000c00b802f007600d400f8011000a0484020801b010a00340268b2d14ed0016007801f0a2e000c010802f013200d4042801f0d7e0044004827700760b0c02883030b3217ac16089c5115a2b5477280048043000c00f86bf002200d40288599002e013c0048277005e297c4cf88890042298a007c01f0d7e0144004805304ee003c0228190801f000c00f80150012010c11d82c30076004435f817d004a0164007820f017a116c1f6804a804b000c004801f00860b0c01d80110d7e05f401980030076002400886bf02fa00542b98025041e04c405e40338006005400480010ae600ec006804d0672111c01984a508b5010e001803b003e004435f817d0a320144021805b044e1dd202dc0030592002408786bf007600440be80b709e22f3c3ba404380120afc1148f010cdd007e0018035002e00c40048277005e016c3188635053e0c5c02189490e2602640428f1512e224a4028801f12f625dc0298345136e2602021c05b0c6a0c5c00b804300ba0482021c00300b618d418b862b0c6e00c400b805d00a62aec0218a4680bb2bcc017405b800600bc018800d009a011c04c860b0c4500d60018017006200540178403006a286404c805b1cd2014a02dc02f0062002449d80171432026434b40358006004401786bf018e016c028805d0132261c2f982ad0c1626b401a8043144900d60178599006a21ea02ec0171361016e09389388063005c01881c0809f00bc01d801700cd00c6001859f0b2e00bc4b78b2d07062a0200dc02f12ce021449c400b813200ba004c0090016005c01d801b07ae00bc01880da8037002410b8cc90362069c65f8803003500fe10b802f0d1e00fc0b48970809300bc01d888d0d461dba023c01706d5004e00180431045002e0058013000500f64c780851349002e10b80030c7e159c01e829b002e00f41b5802f0d4600bc0c8800b0b3224b2022c003005e0054201803b002e010434e8120807b000c00b84ab0006013402d863f0096154400186bf0cba0044017803b042e0b140be803d0126074c03781251b0d00f6001803b042e)) (q (ReplayFast.packedGroup 4 0x100c0114005800a0084004c0030002004435f800e800b000c00480050076005c06d800104ee00bc00a84030a0e001e09085990006003400b8121009a0014017894b10360a0c525400185ca0014004801b002600ac00180090002011c0f580110016056c002801700320b24030801d009e0a5464d814700710006001800b001200041d7801704ee0054201803b000e0104013400b80120014000854502b603b40158018800f00bc04c80070012001401d801704ee00bc2d880190c6a0b2418b801d031a06b402f40078006002400680010a8a0ebc0ad8187009a00c413b802f002a100c00583c50c6a0c5c00c8f1501da26a40088006803339fc01b40078006003402680050012005413b802f080600a400383c503d618d408b803c8003000c0028015001200042b980190d5601da003c003001209dc00a8403005e0034026800500761474014803112ae2a1c4d4814103ee001c04a81b1052632ea009c0030012056c002801700620054000857300760b0c15e866b013a200c1d78545160a03b400f80330d020094016803f002500ce0018017000a002413b802f002a100c01d82370066017c2f982ad09b500ce001800d009a002413b802f02d20594024401f8006005c006804d000a00bc09085991296206c02b8a4a8037000c004803b000a) (ReplayFast.packedGroup 0 0x2e001c0018021001200bc0028001002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27525 : (runProg 6 (evenMask 217) (s27525,get4 s27525 0) p27525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h64 h74 h76 h84 h91 h94 h96 h104 h109 h112 h116 h117 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s27525 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4970,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,(R Z5696 u36 36),Z1129,Z1129⟩,⟨Z2241,(R Z6668 u116 116),Z2241,Z2241⟩,⟨Z3594,(R Z7766 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z368 71),(R Z5267 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u20 Z1403 20),(R (R Z5801 u112 112) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7055 u74 74),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3858⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5393 u109 109) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1755,Z6080,Z1755,Z1755⟩,⟨Z2884,Z7224,Z2884,Z2884⟩,(R Z4331 u91 91)⟩,⟨⟨(R Z914 u84 84),(R (R Z5507 u91 91) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1977,Z6368,Z1977,Z1977⟩,⟨(R u126 Z3197 126),(R Z7520 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4611⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5024,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),Z5720,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6905,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3675,(R Z7852 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z519 u3 3),(R Z5292 u112 112),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1497 u94 94),(R (R Z5827 u109 109) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2634,(R Z7089 u74 74),Z2634,Z2634⟩,Z4084⟩,⟨⟨(R u7 Z719 7),(R (R Z5423 u91 91) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1792,(R Z6160 u74 74),Z1792,Z1792⟩,⟨(R u57 Z2945 57),(R Z7278 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4388⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R Z5551 u109 109),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u71 Z2023 71),(R Z6432 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R Z7562 u116 116),Z3318,Z3318⟩,(R Z4662 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5053 u117 117) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5754 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2413,Z6952,Z2413,Z2413⟩,Z3735⟩,⟨⟨(R u12 (R u4 Z560 4) 12),(R Z5324 u91 91),(R u12 (R u4 Z560 4) 12),(R u12 (R u4 Z560 4) 12)⟩,⟨(R u96 Z1640 96),(R (R Z5847 u112 112) u117 117),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u20 Z2684 20),(R Z7124 u74 74),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z4248⟩,⟨⟨(R u12 Z771 12),(R (R Z5465 u91 91) u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1873,Z6236,Z1873,Z1873⟩,⟨(R u121 Z2961 121),Z7398,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4483 u36 36) u109 109)⟩,⟨⟨Z1047,(R Z5570 u112 112),Z1047,Z1047⟩,⟨(R Z2131 u109 109),Z6496,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3390,(R Z7595 u116 116),Z3390,Z3390⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5218 u91 91) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5782 u127 127),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2472,Z7015,Z2472,Z2472⟩,Z3801⟩,⟨⟨Z626,Z5373,Z626,Z626⟩,⟨(R u65 Z1703 65),(R Z5867 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2830,Z7188,Z2830,Z2830⟩,(R Z4286 u112 112)⟩,⟨⟨(R u65 Z856 65),(R (R Z5483 u91 91) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z6304,Z1931,Z1931⟩,⟨(R u57 Z3033 57),Z7489,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4556⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5670 u36 36),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2212,Z6576,Z2212,Z2212⟩,⟨Z3530,(R Z7638 u104 104),Z3530,Z3530⟩,(R Z4940 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4995 u36 36) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),(R Z5700 u36 36),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2246 12),(R Z6688 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3613,(R Z7813 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z398 1),(R Z5276 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u12 Z1410 12),(R Z5806 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2605,(R Z7071 u74 74),Z2605,Z2605⟩,Z3862⟩,⟨⟨Z693,(R Z5398 u112 112),Z693,Z693⟩,⟨Z1759,(R Z6108 u74 74),Z1759,Z1759⟩,⟨Z2888,Z7235,Z2888,Z2888⟩,(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u20 Z922 20),(R (R Z5525 u36 36) u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1987 7),(R Z6384 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7535,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4623 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5029 u109 109) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R (R Z5731 u109 109) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6912 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3696⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z5297 u112 112) u127 127),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1566,(R (R Z5832 u109 109) u117 117),Z1566,Z1566⟩,⟨(R Z2661 u116 116),(R (R Z7093 u74 74) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4116⟩,⟨⟨(R u71 Z733 71),(R Z5428 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1805,Z6180,Z1805,Z1805⟩,⟨(R u121 Z2949 121),(R Z7290 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4402⟩,⟨⟨(R u20 (R u4 Z982 4) 20),Z5556,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R (R Z2053 u8 8) u36 36),Z6448,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z3326,(R Z7576 u116 116),Z3326,Z3326⟩,(R Z4667 u112 112)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),Z5194,(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨(R u121 Z1270 121),Z5759,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6958,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3741⟩,⟨⟨(R u12 (R u4 Z566 4) 12),Z5331,(R u12 (R u4 Z566 4) 12),(R u12 (R u4 Z566 4) 12)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5851 u112 112) u127 127),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7135 u74 74) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4256 u91 91)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5470 u91 91),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1893,Z6252,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7409 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4494 u36 36)⟩,⟨⟨Z1070,Z5578,Z1070,Z1070⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6516 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3439,(R Z7603 u116 116),Z3439,Z3439⟩,(R Z4727 u127 127)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5228 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1347,(R (R Z5789 u109 109) u112 112),Z1347,Z1347⟩,⟨(R u57 Z2518 57),(R Z7037 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3809⟩,⟨⟨Z646,Z5379,Z646,Z646⟩,⟨Z1739,(R (R Z5871 u117 117) u127 127),Z1739,Z1739⟩,⟨Z2842,Z7198,Z2842,Z2842⟩,Z4292⟩,⟨⟨(R u20 Z879 20),(R (R (R Z5490 u91 91) u112 112) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6320,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3058 121),Z7493,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4564 u112 112)⟩,⟨⟨Z1108,(R Z5678 u36 36),Z1108,Z1108⟩,⟨Z2219,(R Z6596 u116 116),Z2219,Z2219⟩,⟨Z3550,Z7675,Z3550,Z3550⟩,(R Z4945 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5012,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),(R Z5705 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2255 12),(R Z6712 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3645,Z7831,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z431 65),(R Z5281 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5815 u127 127),Z1447,Z1447⟩,⟨Z2611,(R (R Z7080 u74 74) u116 116),Z2611,Z2611⟩,Z3875⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5402 u112 112) u127 127),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1763,(R Z6124 u74 74),Z1763,Z1763⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7254,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R (R Z4356 u91 91) u117 117)⟩,⟨⟨(R Z966 u84 84),(R Z5535 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),Z6400,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,(R Z7541 u104 104),Z3231,Z3231⟩,(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5038 u112 112) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z1210 96),(R Z5736 u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u126 Z2391 126),Z6920,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3712⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z5312 u127 127),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R Z1577 u32 32),(R Z5838 u112 112),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2665,(R Z7098 u74 74),Z2665,Z2665⟩,Z4211⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5447 u36 36) u91 91) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1817,Z6196,Z1817,Z1817⟩,⟨(R u121 Z2953 121),Z7298,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4416⟩,⟨⟨(R u20 (R u4 Z989 4) 20),(R Z5561 u109 109),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R u57 Z2086 57),Z6464,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,(R Z7586 u116 116),Z3372,Z3372⟩,(R (R Z4672 u112 112) u127 127)⟩⟩,⟨⟨⟨Z284,(R Z5201 u112 112),Z284,Z284⟩,⟨(R Z1282 u91 91),(R (R Z5767 u109 109) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6978,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3775⟩,⟨⟨Z605,(R (R Z5356 u36 36) u112 112),Z605,Z605⟩,⟨(R u1 Z1672 1),(R Z5856 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2812 126),(R (R Z7161 u74 74) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4271⟩,⟨⟨(R u1 Z827 1),(R Z5475 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1919 u109 109),Z6268,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3018,Z7419,Z3018,Z3018⟩,(R (R Z4510 u36 36) u127 127)⟩,⟨⟨(R Z1075 u117 117),(R Z5585 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2185 u74 74),Z6532,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3456,Z7622,Z3456,Z3456⟩,Z4921⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5248 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1363,(R Z5793 u109 109),Z1363,Z1363⟩,⟨(R u121 Z2547 121),(R Z7041 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3830⟩,⟨⟨(R Z651 u109 109),Z5384,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1744,Z6040,Z1744,Z1744⟩,⟨Z2857,Z7204,Z2857,Z2857⟩,Z4303⟩,⟨⟨Z899,(R Z5496 u91 91),Z899,Z899⟩,⟨Z1968,Z6340,Z1968,Z1968⟩,⟨(R Z3095 u58 58),(R Z7499 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R Z4587 u127 127)⟩,⟨⟨Z1115,(R (R Z5687 u36 36) u112 112),Z1115,Z1115⟩,⟨Z2224,Z6628,Z2224,Z2224⟩,⟨Z3568,(R Z7728 u116 116),Z3568,Z3568⟩,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5018,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),Z5714,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2271,(R Z6890 u74 74),Z2271,Z2271⟩,⟨Z3665,(R (R Z7846 u104 104) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5285 u109 109) u112 112),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5819 u109 109) u112 112) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2620,(R Z7085 u74 74),Z2620,Z2620⟩,(R Z4063 u91 91)⟩,⟨⟨(R u7 Z710 7),(R (R Z5414 u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z6140 u74 74),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7264,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R u20 Z971 20),(R Z5541 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2018 71),Z6412,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7554,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5046 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,(R Z5748 u117 117),Z1224,Z1224⟩,⟨Z2401,Z6933,Z2401,Z2401⟩,Z3718⟩,⟨⟨(R u12 (R u4 Z554 4) 12),(R Z5318 u91 91),(R u12 (R u4 Z554 4) 12),(R u12 (R u4 Z554 4) 12)⟩,⟨(R u96 Z1582 96),(R (R Z5842 u112 112) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u20 Z2673 20),(R (R Z7105 u74 74) u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R Z4228 u112 112)⟩,⟨⟨(R u71 Z749 71),(R (R Z5457 u91 91) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6216 u104 104),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u121 Z2957 121),Z7322,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4475 u36 36)⟩,⟨⟨Z1032,(R Z5566 u112 112),Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z6480,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z7591,Z3384,Z3384⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨Z296,(R Z5212 u91 91),Z296,Z296⟩,⟨(R Z1312 u58 58),(R Z5771 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u64 Z2462 64),Z6993,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3782⟩,⟨⟨Z620,(R (R Z5362 u36 36) u127 127),Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z5861 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2818 126),Z7174,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4279⟩,⟨⟨(R u65 Z847 65),(R Z5479 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6288 u116 116),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3022 57),Z7449,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4543⟩,⟨⟨Z1082,(R (R Z5656 u36 36) u112 112),Z1082,Z1082⟩,⟨Z2189,(R Z6552 u104 104),Z2189,Z2189⟩,⟨Z3503,(R Z7630 u116 116),Z3503,Z3503⟩,(R Z4930 u112 112)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5257 u36 36) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1396 20),(R Z5797 u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2563,(R Z7049 u74 74),Z2563,Z2563⟩,Z3839⟩,⟨⟨Z657,(R Z5389 u127 127),Z657,Z657⟩,⟨Z1751,Z6056,Z1751,Z1751⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7213 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4311 u127 127)⟩,⟨⟨Z910,(R (R Z5502 u91 91) u127 127),Z910,Z910⟩,⟨(R Z1973 u104 104),Z6356,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3120 u128 128),Z7512,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4594 u112 112)⟩,⟨⟨(R Z1124 u94 94),(R (R Z5691 u36 36) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2237,Z6652,Z2237,Z2237⟩,⟨Z3574,Z7742,Z3574,Z3574⟩,(R (R Z4959 u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4975 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),(R (R Z5697 u36 36) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,⟨Z3596,Z7767,Z3596,Z3596⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z5270 u112 112),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u12 Z1404 12),Z5802,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7059 u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3859⟩,⟨⟨Z680,(R Z5395 u109 109),Z680,Z680⟩,⟨Z1756,Z6092,Z1756,Z1756⟩,⟨Z2885,(R Z7225 u116 116),Z2885,Z2885⟩,(R Z4334 u91 91)⟩,⟨⟨Z915,(R (R Z5508 u91 91) u127 127),Z915,Z915⟩,⟨(R u7 Z1981 7),Z6376,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3198 126),Z7521,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5026,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),Z5723,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6906,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3677⟩,⟨⟨Z532,(R (R Z5294 u112 112) u117 117),Z532,Z532⟩,⟨(R Z1498 u94 94),(R (R Z5828 u109 109) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2635,(R (R Z7090 u74 74) u104 104),Z2635,Z2635⟩,Z4088⟩,⟨⟨(R u7 Z720 7),(R (R Z5424 u91 91) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1796,(R Z6168 u74 74),Z1796,Z1796⟩,⟨(R u57 Z2946 57),Z7280,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4390 u109 109)⟩,⟨⟨(R u20 Z977 20),(R Z5552 u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2024 u104 104),Z6436,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3319,(R Z7564 u116 116),Z3319,Z3319⟩,(R Z4663 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5055 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),Z5755,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2425,Z6953,Z2425,Z2425⟩,Z3737⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z5325 u91 91),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R u96 Z1649 96),(R (R Z5848 u112 112) u117 117),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2735,(R (R Z7126 u74 74) u116 116),Z2735,Z2735⟩,(R Z4251 u127 127)⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R (R Z5466 u91 91) u112 112),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨Z1876,Z6240,Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z7400,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4484 u36 36) u109 109)⟩,⟨⟨Z1049,(R (R Z5571 u112 112) u127 127),Z1049,Z1049⟩,⟨(R (R Z2157 u46 46) u58 58),Z6500,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3425,Z7596,Z3425,Z3425⟩,(R (R Z4718 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5220 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5785 u117 117) u127 127),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2507,Z7024,Z2507,Z2507⟩,Z3805⟩,⟨⟨Z628,(R Z5375 u112 112),Z628,Z628⟩,⟨(R u65 Z1704 65),(R Z5868 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2836,Z7192,Z2836,Z2836⟩,(R Z4287 u112 112)⟩,⟨⟨Z864,(R (R (R Z5484 u91 91) u109 109) u117 117),Z864,Z864⟩,⟨Z1937,Z6308,Z1937,Z1937⟩,⟨(R u57 Z3034 57),Z7490,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4559 u109 109)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z5671 u36 36) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2213,Z6580,Z2213,Z2213⟩,⟨Z3531,Z7639,Z3531,Z3531⟩,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4996 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),(R (R Z5701 u36 36) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2249 12),Z6692,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3620,(R Z7821 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z424 65),(R Z5278 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5810 u127 127),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R Z2607 u116 116),(R Z7073 u74 74),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3864⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5399 u112 112) u117 117),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1760,(R Z6112 u74 74),Z1760,Z1760⟩,⟨Z2897,Z7244,Z2897,Z2897⟩,(R (R Z4343 u91 91) u112 112)⟩,⟨⟨(R u20 Z926 20),(R Z5527 u36 36),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1990 7),Z6390,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z3219 64),(R Z7537 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5032 u109 109) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z5732 u112 112),Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),Z6914,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z5301,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1568,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1568,Z1568⟩,⟨(R Z2662 u116 116),(R Z7095 u74 74),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4191⟩,⟨⟨(R u71 Z736 71),(R Z5429 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1813,Z6184,Z1813,Z1813⟩,⟨(R u121 Z2950 121),(R Z7292 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4404⟩,⟨⟨(R u20 (R u4 Z984 4) 20),Z5557,(R u20 (R u4 Z984 4) 20),(R u20 (R u4 Z984 4) 20)⟩,⟨(R Z2054 u8 8),Z6452,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z3328,Z7578,Z3328,Z3328⟩,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R Z5196 u36 36),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,⟨(R u121 Z1271 121),(R Z5760 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6961,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,Z3754⟩,⟨⟨(R u12 Z569 12),(R Z5333 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5852 u112 112) u127 127),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7141 u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4260⟩,⟨⟨Z811,(R (R Z5472 u91 91) u127 127),Z811,Z811⟩,⟨Z1894,Z6256,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7412,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4499 u36 36) u117 117)⟩,⟨⟨(R Z1072 u117 117),(R Z5580 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2164,Z6520,Z2164,Z2164⟩,⟨Z3443,Z7612,Z3443,Z3443⟩,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5229,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1349,(R Z5790 u109 109),Z1349,Z1349⟩,⟨(R u121 Z2535 121),(R Z7038 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3820⟩,⟨⟨(R Z647 u109 109),(R Z5381 u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1740,(R Z5872 u127 127),Z1740,Z1740⟩,⟨Z2849,Z7199,Z2849,Z2849⟩,Z4296⟩,⟨⟨Z882,(R (R Z5491 u91 91) u112 112),Z882,Z882⟩,⟨Z1955,Z6324,Z1955,Z1955⟩,⟨Z3071,(R Z7496 u104 104),Z3071,Z3071⟩,(R Z4575 u117 117)⟩,⟨⟨Z1109,(R (R Z5679 u36 36) u127 127),Z1109,Z1109⟩,⟨Z2220,Z6600,Z2220,Z2220⟩,⟨Z3563,(R Z7676 u116 116),Z3563,Z3563⟩,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5013 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1148 7),(R (R Z5706 u36 36) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2258 12),(R Z6884 u74 74),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3647,(R Z7842 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z436 u74 74),Z5282,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1461,(R Z5816 u127 127),Z1461,Z1461⟩,⟨(R Z2612 u116 116),(R Z7082 u74 74),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3881⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5406,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1764,(R Z6128 u74 74),Z1764,Z1764⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7255 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4360 u91 91)⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5537,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1996 7),Z6404,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3237 u61 61),Z7542,(R Z3237 u61 61),(R Z3237 u61 61)⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5039 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z1217 96),(R (R Z5737 u112 112) u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u126 Z2393 126),Z6923,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3713⟩,⟨⟨(R u12 Z550 12),(R Z5313 u91 91),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1578 u32 32),(R (R Z5839 u112 112) u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2667,(R Z7101 u74 74),Z2667,Z2667⟩,Z4216⟩,⟨⟨(R u71 Z745 71),(R (R Z5449 u36 36) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1846,Z6200,Z1846,Z1846⟩,⟨(R u121 Z2954 121),Z7308,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4420 u127 127)⟩,⟨⟨(R u20 (R u4 Z990 4) 20),(R (R Z5562 u109 109) u117 117),(R u20 (R u4 Z990 4) 20),(R u20 (R u4 Z990 4) 20)⟩,⟨(R u57 Z2089 57),Z6468,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,Z7588,Z3375,Z3375⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z293,Z5206,Z293,Z293⟩,⟨Z1288,(R Z5768 u112 112),Z1288,Z1288⟩,⟨Z2459,Z6979,Z2459,Z2459⟩,Z3776⟩,⟨⟨Z606,(R Z5358 u36 36),Z606,Z606⟩,⟨(R u1 Z1675 1),(R Z5858 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2813 126),(R Z7167 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4272⟩,⟨⟨(R u65 Z840 65),(R Z5476 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),Z6272,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3019 57),(R Z7421 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4524 u109 109)⟩,⟨⟨Z1076,(R Z5586 u127 127),Z1076,Z1076⟩,⟨(R Z2186 u74 74),Z6536,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3458,(R (R Z7625 u104 104) u116 116),Z3458,Z3458⟩,(R Z4925 u36 36)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5251 u36 36) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1364,(R Z5794 u109 109),Z1364,Z1364⟩,⟨(R u121 Z2548 121),(R Z7046 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3833⟩,⟨⟨Z652,Z5385,Z652,Z652⟩,⟨Z1746,Z6044,Z1746,Z1746⟩,⟨Z2858,Z7205,Z2858,Z2858⟩,Z4304⟩,⟨⟨Z907,(R Z5497 u91 91),Z907,Z907⟩,⟨Z1969,(R Z6344 u116 116),Z1969,Z1969⟩,⟨Z3107,Z7503,Z3107,Z3107⟩,(R Z4588 u127 127)⟩,⟨⟨Z1118,(R (R Z5688 u36 36) u112 112),Z1118,Z1118⟩,⟨Z2233,Z6632,Z2233,Z2233⟩,⟨Z3569,Z7729,Z3569,Z3569⟩,(R Z4952 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5020 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),(R Z5716 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2276,(R Z6892 u74 74),Z2276,Z2276⟩,⟨Z3666,(R Z7849 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z459,(R (R Z5288 u109 109) u117 117),Z459,Z459⟩,⟨Z1487,(R (R Z5820 u109 109) u112 112),Z1487,Z1487⟩,⟨Z2623,(R Z7086 u74 74),Z2623,Z2623⟩,(R Z4064 u91 91)⟩,⟨⟨(R u7 Z713 7),(R Z5416 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z6144 u74 74),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u57 Z2939 57),Z7266,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4376 u36 36)⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z5544 u112 112),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u71 Z2019 71),Z6416,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7555 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5047 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 Z1228 96),(R (R Z5749 u117 117) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2402,Z6937,Z2402,Z2402⟩,Z3719⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R (R Z5320 u91 91) u112 112),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5843 u112 112) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u20 Z2675 20),(R Z7107 u74 74),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4231⟩,⟨⟨(R u71 Z751 71),(R Z5461 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6224,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u121 Z2958 121),Z7326,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4476 u36 36)⟩,⟨⟨Z1038,(R Z5567 u112 112),Z1038,Z1038⟩,⟨(R u121 Z2119 121),Z6484,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,(R Z7592 u104 104),Z3385,Z3385⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨Z297,(R Z5213 u91 91),Z297,Z297⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5772 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2463,Z6995,Z2463,Z2463⟩,Z3783⟩,⟨⟨Z621,Z5364,Z621,Z621⟩,⟨(R u65 Z1698 65),(R Z5862 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,Z7175,Z2825,Z2825⟩,Z4280⟩,⟨⟨(R u65 Z849 65),(R (R Z5480 u91 91) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z6292,Z1924,Z1924⟩,⟨(R u57 Z3029 57),(R (R Z7481 u104 104) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4548⟩,⟨⟨Z1088,(R (R Z5662 u36 36) u127 127),Z1088,Z1088⟩,⟨Z2194,Z6560,Z2194,Z2194⟩,⟨Z3512,Z7631,Z3512,Z3512⟩,Z4931⟩⟩,⟨⟨⟨(R u71 Z333 71),(R Z5261 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u12 Z1397 12),(R (R Z5798 u112 112) u117 117),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2564,(R Z7050 u74 74),Z2564,Z2564⟩,Z3840⟩,⟨⟨Z663,(R (R Z5390 u109 109) u112 112),Z663,Z663⟩,⟨Z1752,Z6060,Z1752,Z1752⟩,⟨(R Z2876 u127 127),Z7217,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4315 u91 91)⟩,⟨⟨(R Z911 u84 84),(R (R Z5503 u91 91) u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1974 u104 104),Z6360,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z3121 u116 116),Z7513,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4595 u112 112)⟩,⟨⟨(R Z1126 u94 94),(R (R (R Z5692 u36 36) u112 112) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2238,(R Z6656 u104 104),Z2238,Z2238⟩,⟨Z3575,(R Z7743 u104 104),Z3575,Z3575⟩,(R Z4964 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4991 u36 36),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),(R (R Z5698 u36 36) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,(R Z6680 u104 104),Z2243,Z2243⟩,⟨Z3609,(R Z7768 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z387,Z5271,Z387,Z387⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5803 u117 117),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7068 u74 74),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3860⟩,⟨⟨Z682,(R (R Z5396 u109 109) u127 127),Z682,Z682⟩,⟨Z1757,Z6100,Z1757,Z1757⟩,⟨(R u64 Z2886 64),Z7226,(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R (R Z4339 u91 91) u109 109)⟩,⟨⟨(R Z916 u84 84),(R Z5521 u36 36),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u7 Z1984 7),Z6380,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3204 126),Z7525,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5027,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),(R Z5724 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6909,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3689⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5295 u112 112),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1553,(R Z5829 u109 109),Z1553,Z1553⟩,⟨Z2658,(R Z7091 u74 74),Z2658,Z2658⟩,(R Z4092 u109 109)⟩,⟨⟨(R u7 Z722 7),(R Z5425 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,Z6172,Z1797,Z1797⟩,⟨(R u57 Z2947 57),Z7287,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4392 u109 109)⟩,⟨⟨(R u20 (R u4 Z978 4) 20),Z5553,(R u20 (R u4 Z978 4) 20),(R u20 (R u4 Z978 4) 20)⟩,⟨Z2044,Z6440,Z2044,Z2044⟩,⟨Z3320,(R Z7566 u116 116),Z3320,Z3320⟩,(R Z4664 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5056 u127 127),Z247,Z247⟩,⟨(R u57 Z1248 57),Z5756,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2427,Z6955,Z2427,Z2427⟩,Z3738⟩,⟨⟨(R u12 (R u4 Z563 4) 12),(R (R Z5326 u91 91) u127 127),(R u12 (R u4 Z563 4) 12),(R u12 (R u4 Z563 4) 12)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R (R Z5849 u112 112) u117 117) u127 127),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7133 u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u96 Z787 96),(R Z5467 u91 91),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1879,Z6244,Z1879,Z1879⟩,⟨(R u121 Z2963 121),Z7405,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4486 u36 36) u112 112)⟩,⟨⟨Z1051,(R Z5576 u127 127),Z1051,Z1051⟩,⟨(R (R Z2159 u46 46) u58 58),Z6508,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3427,Z7601,Z3427,Z3427⟩,(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5221 u91 91) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5787 u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u57 Z2509 57),(R Z7025 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806⟩,⟨⟨Z631,Z5376,Z631,Z631⟩,⟨Z1712,(R Z5869 u117 117),Z1712,Z1712⟩,⟨Z2839,Z7193,Z2839,Z2839⟩,(R Z4288 u112 112)⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6312,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z7491,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4560 u109 109)⟩,⟨⟨Z1103,(R (R Z5672 u36 36) u109 109),Z1103,Z1103⟩,⟨Z2214,(R Z6584 u104 104),Z2214,Z2214⟩,⟨Z3533,Z7666,Z3533,Z3533⟩,Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5000 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),(R (R Z5702 u36 36) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2252 12),(R Z6704 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3642,Z7822,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z427 65),Z5279,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1433 96),(R Z5811 u117 117),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2608 u116 116),(R (R Z7077 u74 74) u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3866⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z5400 u112 112),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1761,(R Z6116 u74 74),Z1761,Z1761⟩,⟨(R u64 Z2898 64),(R Z7246 u116 116),(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R Z943 u3 3),(R (R Z5531 u36 36) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1992 7),Z6392,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z3220 64),Z7539,(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5035 u109 109) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1195 20),(R (R Z5734 u112 112) u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6918,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R Z545 u91 91),(R Z5302 u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1571,(R (R Z5836 u109 109) u127 127),Z1571,Z1571⟩,⟨(R Z2663 u116 116),(R Z7096 u74 74),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4192⟩,⟨⟨(R u71 Z739 71),(R (R Z5430 u91 91) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1814,Z6188,Z1814,Z1814⟩,⟨(R u121 Z2951 121),Z7293,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4408 u117 117)⟩,⟨⟨(R u20 (R u4 Z986 4) 20),(R Z5558 u127 127),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R (R Z2055 u8 8) u36 36),Z6456,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z3333,Z7584,Z3333,Z3333⟩,(R (R Z4670 u112 112) u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z5198,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨(R u121 Z1279 121),(R (R Z5761 u109 109) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z6965,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,Z3756⟩,⟨⟨Z599,(R Z5336 u117 117),Z599,Z599⟩,⟨Z1659,Z5854,Z1659,Z1659⟩,⟨(R Z2745 u61 61),(R Z7154 u74 74),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4266 u36 36)⟩,⟨⟨(R u1 Z817 1),(R (R Z5473 u91 91) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,Z6260,Z1895,Z1895⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7413,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4500 u36 36) u117 117)⟩,⟨⟨(R Z1073 u117 117),(R Z5581 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2173,Z6524,Z2173,Z2173⟩,⟨Z3446,Z7615,Z3446,Z3446⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5231 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R Z5791 u109 109),Z1358,Z1358⟩,⟨(R u121 Z2541 121),(R Z7039 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3823⟩,⟨⟨(R Z649 u109 109),(R Z5382 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1741,(R Z6032 u74 74),Z1741,Z1741⟩,⟨Z2850,(R Z7200 u116 116),Z2850,Z2850⟩,(R Z4299 u117 117)⟩,⟨⟨Z895,(R (R Z5492 u91 91) u112 112),Z895,Z895⟩,⟨Z1957,Z6328,Z1957,Z1957⟩,⟨(R u64 Z3088 64),Z7497,(R u64 Z3088 64),(R u64 Z3088 64)⟩,Z4579⟩,⟨⟨Z1112,(R (R (R Z5680 u36 36) u109 109) u112 112),Z1112,Z1112⟩,⟨Z2222,Z6604,Z2222,Z2222⟩,⟨Z3564,(R Z7695 u116 116),Z3564,Z3564⟩,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5015,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1149 7),(R (R Z5707 u36 36) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u12 Z2261 12),(R Z6887 u74 74),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3651,(R (R Z7844 u104 104) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z452 12),Z5283,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5817 u109 109) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2613,(R Z7083 u74 74),Z2613,Z2613⟩,Z3886⟩,⟨⟨Z705,(R Z5407 u127 127),Z705,Z705⟩,⟨Z1765,(R Z6132 u74 74),Z1765,Z1765⟩,⟨(R (R Z2928 u104 104) u128 128),Z7256,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5538 u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1997 7),Z6408,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7543,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R (R Z4646 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5040 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1222 96),(R Z5742 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u126 Z2394 126),Z6926,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3715⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R (R Z5315 u36 36) u91 91),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1579,(R Z5840 u112 112),Z1579,Z1579⟩,⟨Z2668,(R Z7103 u74 74),Z2668,Z2668⟩,(R Z4224 u109 109)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5453 u36 36) u91 91) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6208,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2955 121),Z7309,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4472 u36 36)⟩,⟨⟨(R u20 Z992 20),(R Z5563 u109 109),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u57 Z2095 57),Z6472,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,Z7589,Z3380,Z3380⟩,Z4683⟩⟩,⟨⟨⟨Z294,(R Z5207 u127 127),Z294,Z294⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5769 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u64 Z2460 64),Z6986,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3778⟩,⟨⟨Z609,(R (R Z5359 u36 36) u117 117),Z609,Z609⟩,⟨(R u65 Z1689 65),(R (R Z5859 u117 117) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2815 126),(R (R Z7170 u74 74) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4275⟩,⟨⟨(R u65 Z843 65),(R (R Z5477 u91 91) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6276 u104 104),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3020 57),Z7428,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4531⟩,⟨⟨Z1077,(R Z5654 u36 36),Z1077,Z1077⟩,⟨(R Z2187 u74 74),Z6544,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3469,Z7627,Z3469,Z3469⟩,Z4927⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5253 u36 36),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1365,(R (R Z5795 u109 109) u127 127),Z1365,Z1365⟩,⟨(R Z2556 u117 117),(R Z7047 u74 74),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3835⟩,⟨⟨Z653,Z5387,Z653,Z653⟩,⟨Z1749,Z6048,Z1749,Z1749⟩,⟨(R (R Z2872 u117 117) u127 127),Z7211,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4306⟩,⟨⟨Z908,(R (R Z5498 u91 91) u127 127),Z908,Z908⟩,⟨(R Z1971 u104 104),Z6348,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7506,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4590 u109 109)⟩,⟨⟨Z1121,(R (R (R Z5689 u36 36) u112 112) u117 117),Z1121,Z1121⟩,⟨Z2235,(R Z6636 u104 104),Z2235,Z2235⟩,⟨Z3570,(R Z7732 u116 116),Z3570,Z3570⟩,(R Z4956 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5022 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1165 71),(R Z5718 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2282,(R (R Z6899 u74 74) u116 116),Z2282,Z2282⟩,⟨Z3671,Z7850,Z3671,Z3671⟩⟩,⟨⟨Z493,(R Z5290 u109 109),Z493,Z493⟩,⟨(R Z1495 u94 94),(R (R Z5821 u109 109) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2629,(R Z7087 u74 74),Z2629,Z2629⟩,Z4068⟩,⟨⟨(R u7 Z714 7),(R Z5417 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z6148 u74 74),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u57 Z2940 57),(R Z7267 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4380⟩,⟨⟨(R u20 Z974 20),Z5549,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2021 71),Z6424,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z7559 u104 104) u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5048,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1231 u84 84),(R Z5752 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2404,Z6946,Z2404,Z2404⟩,Z3722⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z5321 u91 91),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R u96 Z1637 96),(R Z5845 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u20 Z2679 20),(R Z7108 u74 74),(R u20 Z2679 20),(R u20 Z2679 20)⟩,(R Z4239 u117 117)⟩,⟨⟨Z754,(R Z5462 u91 91),Z754,Z754⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6228 u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u121 Z2959 121),Z7329,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4478 u36 36)⟩,⟨⟨Z1044,(R (R Z5568 u112 112) u117 117),Z1044,Z1044⟩,⟨(R u121 Z2123 121),(R Z6488 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,Z7593,Z3386,Z3386⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨Z298,(R (R Z5215 u91 91) u112 112),Z298,Z298⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5773 u112 112) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u64 Z2464 64),(R Z6996 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3784⟩,⟨⟨Z623,(R Z5366 u112 112),Z623,Z623⟩,⟨(R u65 Z1700 65),(R Z5864 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2826,Z7179,Z2826,Z2826⟩,(R Z4283 u109 109)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6296,Z1925,Z1925⟩,⟨(R u57 Z3030 57),(R Z7484 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4551 u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5663 u36 36),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2196,(R Z6564 u116 116),Z2196,Z2196⟩,⟨Z3519,(R Z7632 u116 116),Z3519,Z3519⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5262,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1398,(R Z5799 u112 112),Z1398,Z1398⟩,⟨Z2576,(R (R Z7051 u74 74) u116 116),Z2576,Z2576⟩,Z3841⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5391 u109 109),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1753,Z6068,Z1753,Z1753⟩,⟨(R (R Z2877 u117 117) u127 127),Z7220,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4316 u91 91)⟩,⟨⟨(R Z912 u84 84),(R (R Z5504 u91 91) u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1975,Z6362,Z1975,Z1975⟩,⟨(R (R Z3123 u116 116) u128 128),Z7516,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4596 u112 112)⟩,⟨⟨(R Z1127 u94 94),(R Z5693 u36 36),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2239,Z6660,Z2239,Z2239⟩,⟨Z3589,(R Z7754 u104 104),Z3589,Z3589⟩,(R (R Z4965 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4992 u36 36),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u7 Z1137 7),(R Z5699 u36 36),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,(R (R Z6684 u104 104) u116 116),Z2245,Z2245⟩,⟨Z3610,(R Z7794 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z392 1),Z5275,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1409 20),Z5804,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2596,(R Z7069 u74 74),Z2596,Z2596⟩,Z3861⟩,⟨⟨Z687,(R Z5397 u112 112),Z687,Z687⟩,⟨Z1758,(R Z6104 u74 74),Z1758,Z1758⟩,⟨(R u64 Z2887 64),Z7227,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R Z4340 u91 91) u109 109)⟩,⟨⟨Z917,(R (R Z5524 u36 36) u109 109),Z917,Z917⟩,⟨(R u7 Z1986 7),(R Z6382 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3207 126),(R Z7529 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5028 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),(R (R Z5725 u109 109) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z6911,Z2310,Z2310⟩,Z3691⟩,⟨⟨(R Z541 u76 76),(R Z5296 u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1564,(R (R Z5831 u109 109) u127 127),Z1564,Z1564⟩,⟨(R Z2660 u116 116),(R Z7092 u74 74),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4096 u112 112)⟩,⟨⟨(R u7 Z725 7),(R (R Z5427 u91 91) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1799,Z6176,Z1799,Z1799⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7288 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4396 u112 112)⟩,⟨⟨(R u20 (R u4 Z980 4) 20),Z5554,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z6444 u116 116),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z3322,Z7568,Z3322,Z3322⟩,(R Z4666 u112 112)⟩⟩,⟨⟨⟨Z267,(R Z5193 u91 91),Z267,Z267⟩,⟨(R u121 Z1268 121),Z5758,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6956,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,Z3739⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z5328 u36 36),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5850 u112 112),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7134 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4255 u91 91)⟩,⟨⟨(R u96 Z798 96),(R Z5468 u91 91),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1888,Z6248,Z1888,Z1888⟩,⟨(R u121 Z2964 121),Z7407,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4490 u36 36)⟩,⟨⟨Z1054,(R Z5577 u117 117),Z1054,Z1054⟩,⟨(R (R Z2161 u46 46) u58 58),Z6512,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3433,Z7602,Z3433,Z3433⟩,(R (R Z4720 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5225,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1346,(R Z5788 u127 127),Z1346,Z1346⟩,⟨(R u57 Z2512 57),Z7026,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3808⟩,⟨⟨Z637,Z5377,Z637,Z637⟩,⟨Z1729,(R (R Z5870 u117 117) u127 127),Z1729,Z1729⟩,⟨Z2840,(R Z7197 u104 104),Z2840,Z2840⟩,Z4291⟩,⟨⟨(R u20 Z877 20),(R (R Z5488 u91 91) u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6316,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3047 121),Z7492,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4562 u112 112)⟩,⟨⟨Z1105,(R (R Z5673 u36 36) u112 112),Z1105,Z1105⟩,⟨Z2217,Z6592,Z2217,Z2217⟩,⟨Z3534,(R Z7673 u104 104),Z3534,Z3534⟩,(R Z4944 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5001 u36 36) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5704 u36 36) u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2254,Z6708,Z2254,Z2254⟩,⟨Z3644,(R Z7830 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z428 65),Z5280,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R Z5813 u117 117) u127 127),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R Z2610 u116 116),(R Z7078 u74 74),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3868⟩,⟨⟨(R Z702 u94 94),(R Z5401 u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1762,(R Z6120 u74 74),Z1762,Z1762⟩,⟨Z2908,Z7253,Z2908,Z2908⟩,(R (R Z4354 u91 91) u117 117)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5533,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1993 7),(R Z6396 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z3221 64),Z7540,(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R Z4639 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5036 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1206 u8 8) u32 32),(R Z5735 u112 112),(R (R Z1206 u8 8) u32 32),(R (R Z1206 u8 8) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6919,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R u12 Z547 12),(R (R Z5309 u117 117) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1574 u32 32),(R (R Z5837 u109 109) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2664 u116 116),(R Z7097 u74 74),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4208 u36 36)⟩,⟨⟨(R u71 Z740 71),(R (R Z5443 u36 36) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1815,Z6192,Z1815,Z1815⟩,⟨(R u121 Z2952 121),Z7294,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4411⟩,⟨⟨(R u20 (R u4 Z987 4) 20),(R (R Z5559 u109 109) u112 112),(R u20 (R u4 Z987 4) 20),(R u20 (R u4 Z987 4) 20)⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,⟨Z3341,Z7585,Z3341,Z3341⟩,(R (R Z4671 u112 112) u127 127)⟩⟩,⟨⟨⟨(R Z271 u8 8),Z5199,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u121 Z1280 121),(R Z5762 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6976,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3763⟩,⟨⟨Z602,(R Z5353 u36 36),Z602,Z602⟩,⟨(R u1 Z1663 1),Z5855,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2809 126),(R Z7159 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4268 u36 36)⟩,⟨⟨(R u1 Z823 1),(R (R Z5474 u91 91) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z6264,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7417,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4503 u36 36)⟩,⟨⟨(R Z1074 u117 117),(R (R Z5583 u117 117) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2183,(R Z6528 u116 116),Z2183,Z2183⟩,⟨Z3454,(R Z7621 u116 116),Z3454,Z3454⟩,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5247 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1360,(R (R Z5792 u109 109) u117 117),Z1360,Z1360⟩,⟨(R u121 Z2542 121),(R Z7040 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3824⟩,⟨⟨(R Z650 u109 109),(R Z5383 u112 112),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1743,Z6036,Z1743,Z1743⟩,⟨Z2851,Z7203,Z2851,Z2851⟩,(R Z4300 u117 117)⟩,⟨⟨Z897,(R (R (R Z5493 u91 91) u112 112) u127 127),Z897,Z897⟩,⟨Z1959,(R Z6332 u104 104),Z1959,Z1959⟩,⟨(R u64 Z3089 64),Z7498,(R u64 Z3089 64),(R u64 Z3089 64)⟩,(R Z4586 u127 127)⟩,⟨⟨Z1114,(R (R (R Z5686 u36 36) u109 109) u127 127),Z1114,Z1114⟩,⟨Z2223,Z6620,Z2223,Z2223⟩,⟨Z3566,(R Z7723 u104 104),Z3566,Z3566⟩,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5016,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),(R Z5710 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2270,(R Z6888 u74 74),Z2270,Z2270⟩,⟨Z3663,(R Z7845 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z453 12),(R Z5284 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5818 u109 109) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2619,(R Z7084 u74 74),Z2619,Z2619⟩,Z4060⟩,⟨⟨(R u7 Z707 7),(R Z5408 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,(R Z6136 u74 74),Z1779,Z1779⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7262,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4367 u91 91) u127 127)⟩,⟨⟨(R Z969 u91 91),Z5540,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2016 71),Z6410,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7545,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,(R (R Z4648 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5041 u112 112) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1223 96),(R Z5746 u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2396 u109 109) u112 112),Z6932,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3716⟩,⟨⟨(R u12 Z553 12),(R Z5317 u91 91),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u96 Z1581 96),(R Z5841 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u20 Z2670 20),(R Z7104 u74 74),(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z4227 u112 112)⟩,⟨⟨(R u71 Z748 71),(R Z5455 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6212,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u121 Z2956 121),Z7314,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4474 u36 36)⟩,⟨⟨Z1023,(R (R Z5565 u109 109) u127 127),Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z6476 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,Z7590,Z3382,Z3382⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨Z295,(R (R Z5210 u36 36) u91 91),Z295,Z295⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5770 u112 112) u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2461,Z6988,Z2461,Z2461⟩,Z3780⟩,⟨⟨Z615,(R Z5361 u36 36),Z615,Z615⟩,⟨(R u65 Z1692 65),Z5860,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),Z7173,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4276⟩,⟨⟨(R u65 Z845 65),(R Z5478 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6284,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3021 57),(R Z7442 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4539 u117 117)⟩,⟨⟨Z1079,(R (R Z5655 u36 36) u109 109),Z1079,Z1079⟩,⟨(R Z2188 u74 74),Z6548,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3501,(R Z7628 u116 116),Z3501,Z3501⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5254 u36 36) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1394,(R Z5796 u112 112),Z1394,Z1394⟩,⟨Z2560,(R (R Z7048 u74 74) u104 104),Z2560,Z2560⟩,Z3837⟩,⟨⟨Z654,Z5388,Z654,Z654⟩,⟨Z1750,Z6052,Z1750,Z1750⟩,⟨(R (R Z2873 u117 117) u127 127),Z7212,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4310 u127 127)⟩,⟨⟨Z909,(R Z5500 u91 91),Z909,Z909⟩,⟨(R Z1972 u104 104),Z6352,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7508,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4591 u109 109)⟩,⟨⟨(R Z1123 u94 94),(R (R Z5690 u36 36) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2236,Z6644,Z2236,Z2236⟩,⟨Z3572,Z7738,Z3572,Z3572⟩,(R Z4957 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5023,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),Z5719,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6903,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3674,(R Z7851 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5291 u109 109) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1496 u94 94),(R (R (R Z5822 u109 109) u112 112) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2632,(R Z7088 u74 74),Z2632,Z2632⟩,(R Z4076 u36 36)⟩,⟨⟨(R u7 Z716 7),(R Z5421 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u3 3),(R (R Z6152 u74 74) u104 104),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u57 Z2941 57),Z7275,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4384⟩,⟨⟨(R u20 Z975 20),(R Z5550 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u71 Z2022 71),Z6428,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7561,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,(R (R Z4659 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5050 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5753 u109 109),Z1235,Z1235⟩,⟨Z2407,Z6947,Z2407,Z2407⟩,Z3733⟩,⟨⟨(R u12 Z559 12),(R (R Z5323 u91 91) u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u96 Z1638 96),(R (R Z5846 u112 112) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u20 Z2681 20),(R Z7118 u74 74),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4243⟩,⟨⟨Z758,(R (R Z5463 u91 91) u127 127),Z758,Z758⟩,⟨Z1871,Z6232,Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z7359,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4482 u36 36) u109 109)⟩,⟨⟨Z1046,(R Z5569 u112 112),Z1046,Z1046⟩,⟨(R u121 Z2125 121),Z6492,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,Z7594,Z3388,Z3388⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R Z5216 u91 91),(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨(R Z1336 u94 94),(R Z5778 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u64 Z2471 64),Z7003,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3789⟩,⟨⟨Z625,(R Z5372 u127 127),Z625,Z625⟩,⟨(R u65 Z1701 65),Z5866,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2827,Z7185,Z2827,Z2827⟩,(R Z4284 u109 109)⟩,⟨⟨(R u65 Z853 65),(R (R Z5482 u91 91) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z6300,Z1928,Z1928⟩,⟨(R u57 Z3031 57),(R Z7486 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4555⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5665 u36 36) u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2207,Z6568,Z2207,Z2207⟩,⟨Z3527,Z7637,Z3527,Z3527⟩,(R Z4937 u91 91)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5266,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5800 u112 112),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7054 u74 74),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3854⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5392 u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1754,Z6076,Z1754,Z1754⟩,⟨Z2878,Z7223,Z2878,Z2878⟩,(R (R Z4322 u36 36) u91 91)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5505 u91 91) u117 117) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1976 u104 104),Z6364,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7518,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4607 u117 117)⟩,⟨⟨(R Z1128 u94 94),(R Z5695 u36 36),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2240,Z6664,Z2240,Z2240⟩,⟨Z3593,(R Z7764 u116 116),Z3593,Z3593⟩,(R Z4967 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27525 ok27525)
