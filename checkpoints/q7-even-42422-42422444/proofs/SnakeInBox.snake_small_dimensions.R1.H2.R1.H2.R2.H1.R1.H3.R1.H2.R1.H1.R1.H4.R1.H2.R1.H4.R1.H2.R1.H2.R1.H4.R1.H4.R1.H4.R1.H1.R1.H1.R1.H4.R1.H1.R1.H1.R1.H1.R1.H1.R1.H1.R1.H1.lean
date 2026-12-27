import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s44106 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 972858890352525332) (lf 90117)) (node (lf 14966579355) (lf 864776894657544220) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 1026937269984591930) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 108203214782563847118798918) (lf 1130500273559961622) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1400971) (lf 100064618528822) (lf 8781541985277836836906) (lf 1400971)) (node (lf 11208532105) (lf 11543199788) (lf 11208532105) (lf 11208532105)) (node (lf 99740291179273090748661770) (lf 1116998268758081600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507124760752) (lf 1130507971483648042) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812111379) (lf 9329164374) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 819754095341912116) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579089) (lf 8855464088253328293964) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293443) (lf 8190984947447971807240) (lf 3293443) (lf 3293443))) (node (node (lf 18143619751945) (lf 864774697379168280) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 864791192469504054) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 1117019159479009382) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522871) (lf 999900281473581064) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 10201686040) (lf 7969930271034297679894) (lf 1335431)) (node (lf 87046201075363972785569808) (lf 864776897476165660) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5033746499) (lf 1080987063388209210) (lf 5033746499) (lf 5033746499)) (node (lf 58830516477995) (lf 138001058578458) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6346382602072256233604) (lf 125353654517818) (lf 130854232637544) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 8412580083304722071596) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 136353669906516) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 1130525564072607792) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 125353654730852) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 8855301945472603127860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 8855473099850629562452) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 7231799291609604079624) (lf 3260685) (lf 3260685))) (node (node (lf 828746454143238280) (lf 8412670144302153367576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 918834387998048310) (lf 12416639129) (lf 12416639129)) (node (lf 105785658223678075989245982) (lf 1130496974085505032) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391821) (lf 666609712812425228) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630618117) (lf 810742500255236140) (lf 8781559990880253329434) (lf 4630618117)) (node (lf 11611185315) (lf 1026906483659030556) (lf 11611185315) (lf 11611185315)) (node (lf 125908377247941) (lf 116561118134336) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574823) (lf 138001863180320) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302673) (lf 105561572507659) (lf 1071975465952804952) (lf 1302673)) (node (lf 3288703019) (lf 11543756844) (lf 3288703019) (lf 3288703019)) (node (lf 5436465227) (lf 1032282) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 138001460822078) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136348821) (lf 702645108646051864) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174817457) (lf 1026919677798563892) (lf 16174817457) (lf 16174817457)) (node (lf 52232641470487) (lf 126450951569494) (lf 52232641470487) (lf 52232641470487)) (node (lf 3490073) (lf 8191047997842755108872) (lf 3490073) (lf 3490073))) (node (node (lf 85232590957989897410068490) (lf 6715389547731715719196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 100064014712886) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709958062288) (lf 1130493675819008012) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277151) (lf 909804095509102604) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1630343) (lf 12080701492) (lf 8781415882289246978086) (lf 1630343)) (node (lf 1368103) (lf 810742494819418156) (lf 1368103) (lf 1368103)) (node (lf 12027736550504854511682) (lf 105560230510656) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131957436039342) (lf 1130525563267301412) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 3288473613) (lf 1138814) (lf 3288473613) (lf 3288473613)) (node (lf 1062944631225090188) (lf 8855473077860397006892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 16107044970) (lf 16040714443) (lf 16040714443)) (node (lf 136905573990584) (lf 1130534361910591562) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10256777044239291965458) (lf 810731501582188568) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 101716973625493) (lf 1026920777309962294) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 136347898544218) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227943) (lf 8781397851398063046664) (lf 3227943) (lf 3227943))) (node (node (lf 120956816408716) (lf 98966515908636) (lf 120956816408716) (lf 120956816408716)) (node (lf 35738356211759) (lf 704570) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603336999258325028) (lf 1130494775867523092) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211631) (lf 8191029990041315360788) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 8191048005539336503318) (lf 286731)) (node (lf 999903581552459926) (lf 85767678803996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592289) (lf 123151745466426) (lf 4362592289) (lf 4362592289)) (node (lf 1108016365720846534) (lf 1130512368188047382) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 42333143965709) (lf 100064887128118) (lf 891817192172601406) (lf 42333143965709)) (node (lf 12416589989) (lf 94564040261676) (lf 12416589989) (lf 12416589989)) (node (lf 927853687049044106) (lf 13690912844) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 1130517867088445482) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 126453166162010) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 918833285130829876) (lf 12819226791) (lf 12819226791)) (node (lf 1080978823360118928) (lf 1035940072937799756) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3482023) (lf 828743704423596040) (lf 3482023) (lf 3482023))) (node (node (lf 10330573015638421454868) (lf 864774699795087384) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653869361651925158) (lf 12214550582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 1117019159881777254) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 7453340364479616499720) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 855768595756744730) (lf 1597579)) (node (lf 2886000675) (lf 10469687324) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1080989262411497530) (lf 15235326147) (lf 15235326147)) (node (lf 16175177957) (lf 1130514567479771162) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046286980775231620) (lf 9329000506) (lf 8191327250706466537534) (lf 7527046286980775231620)) (node (lf 58827831894059) (lf 9150449846254446313516) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 15301640278) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056518695862450) (lf 138001998348358) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190675) (lf 1080990363735162982) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 12080300084) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522401300) (lf 123151745499222) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211535) (lf 7969669054559328321544) (lf 3211535) (lf 3211535))) (node (node (lf 972878684850667656) (lf 9150539907251877609496) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288703129) (lf 1026920777310191670) (lf 106115288703129) (lf 106115288703129)) (node (lf 123160269275294) (lf 1130511267736879112) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342673) (lf 7453151215494289850380) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000343173) (lf 11543830572) (lf 130854232637472) (lf 10000343173)) (node (lf 125905692565667) (lf 85770363420700) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 125357211287616) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076833871) (lf 138003205521440) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 14228185172) (lf 1433739) (lf 1433739)) (node (lf 3288703013) (lf 94564040491052) (lf 3288703013) (lf 3288703013)) (node (lf 5302214727) (lf 131956428636256) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 1130517868833275972) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957885309074) (lf 702645113209454616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466419) (lf 8486529193584326639668) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 136347898544214) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277083) (lf 999873890375434248) (lf 3277083) (lf 3277083))) (node (node (lf 85772310036618) (lf 7822194192156302082076) (lf 85772310036618) (lf 85772310036618)) (node (lf 483373) (lf 918839882200645690) (lf 483373) (lf 483373)) (node (lf 7181475939) (lf 138001058463756) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 828755799320117260) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188963496839159812) (lf 98965375369268) (lf 7453376409769309945894) (lf 1188963496839159812)) (node (lf 1324114368627269666) (lf 810742496966901804) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 126457193447558) (lf 1080969471202115648) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856913489) (lf 1130500274633703462) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957257) (lf 1035940073810214988) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 94566456573996) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 16107159664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 137455329968348) (lf 1130534362850115672) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 6715326495144419672198) (lf 918817891968040984) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098977826827436180) (lf 1116992771199549494) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762026649) (lf 1026943868799320160) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195179) (lf 7305676339897124077576) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 8855247889082935050268) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705591) (lf 15435874362) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260036) (lf 1130507970007253012) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342703) (lf 7010456383720266088468) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 9518817198302440800260) (lf 3408255) (lf 999881586956828694) (lf 9518817198302440800260)) (node (lf 53328528777241) (lf 1080949679992553500) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624272048) (lf 123151745499194) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108016365720617126) (lf 1130525562327777302) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000833945388945089052676) (lf 105557411708939) (lf 104465953521726) (lf 81000833945388945089052676)) (node (lf 828759099600830600) (lf 94565114003500) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113263322349706) (lf 136353133035596) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007267) (lf 1130534359763107882) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 136348770959450) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 98963160514612) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 116555346788436) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 7969660047360073564168) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507029) (lf 123155503644696) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 12214681654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 1117024657439916144) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 7453367386077380771848) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 10470088732) (lf 8781415875692177211418) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 126454307012636) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1080990361923141690) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 137999044902938) (lf 15906676909) (lf 15906676909))) (node (node (lf 647185) (lf 9329164346) (lf 1071964470836527172) (lf 647185)) (node (lf 90068884532267570048622602) (lf 11543429164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886822541) (lf 16643981398) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 16845832296) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283283) (lf 126453166358630) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607919) (lf 126455917625396) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834406084) (lf 8456454230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326223) (lf 6272586614173472079880) (lf 3326223) (lf 3326223))) (node (node (lf 50029725442067) (lf 1026904285038542872) (lf 50029725442067) (lf 50029725442067)) (node (lf 136901614280857) (lf 1008906378532306998) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690018337) (lf 1130522262853320712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359063) (lf 6272586616372495335436) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 1026915282100977708) (lf 828755800930730020) (lf 11074117765)) (node (lf 12148056197) (lf 1026906485403975708) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276964839556) (lf 136352327729216) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826438291535) (lf 1130494776941264932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 15301959780) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 94565114265644) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 15301689444) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 1130517868967493702) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 1080962875072053300) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 1117015860944044122) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244321) (lf 7305649318299359805448) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 8486276978811053899804) (lf 18143888236557) (lf 18143888236557)) (node (lf 532509) (lf 1026926274868150330) (lf 532509) (lf 532509)) (node (lf 15369789635) (lf 1130514566540247052) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 855785093665898508) (lf 3391845) (lf 3391845)))) (node (node (node (lf 684626317392527492) (lf 1080962875944468532) (lf 7969786166841337839658) (lf 684626317392527492)) (node (lf 12282290339) (lf 810742499382820908) (lf 12282290339) (lf 12282290339)) (node (lf 50033081294923) (lf 1008911878103760960) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792662138960) (lf 1130512369261789222) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731940489) (lf 9328869462) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 819754092120686644) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540220432) (lf 954875278302806092) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1720444884563509310) (lf 5534653800828964536328) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 819742003734659206) (lf 1026904284635545624) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578662) (lf 7822284278442500816950) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454554264) (lf 1080987064327864416) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211569) (lf 7010555456314998652936) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 100066027552796) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 1032250) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099008066820014244) (lf 1130517865612050452) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359091) (lf 747678904554356756) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 774702708119928856) (lf 855785094336987158) (lf 1335429)) (node (lf 87045020344130017658339344) (lf 864776896133988380) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953518256) (lf 131948912263226) (lf 12953518256) (lf 12953518256)) (node (lf 66528037642343) (lf 1130493676758532122) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479126669) (lf 112159514787898) (lf 111063023288394) (lf 112710479126669)) (node (lf 101166882275464) (lf 105564659515436) (lf 101166882275464) (lf 101166882275464)) (node (lf 42336231399437) (lf 123159530176596) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 1130512369932877872) (lf 2023635) (lf 2023635))) (node (node (lf 29138736029715) (lf 1035951068926492768) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695672337) (lf 864790090541957172) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839151123) (lf 9150593983432754987092) (lf 5839151123) (lf 5839151123)) (node (lf 3293449) (lf 6272568599774962565128) (lf 3293449) (lf 3293449))) (node (node (lf 101715094446217) (lf 131951596797976) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297269) (lf 918834385313693750) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364451407) (lf 1130488177992351752) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244363) (lf 8191264170624869285896) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 1035913685531148316) (lf 7305766421785276301338) (lf 2483101701)) (node (lf 15235113123) (lf 10470015004) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 8456585274) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929895) (lf 138000118136864) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647215) (lf 105562445135936) (lf 8781650089261079969866) (lf 647215)) (node (lf 94569476931722) (lf 126455380754476) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132620) (lf 15435874394) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 1130514569895690302) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235077) (lf 1117024658312331376) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751766673) (lf 12080627764) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834291348) (lf 123153758814294) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227927) (lf 7305604282303086018568) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 8855473066865280729112) (lf 50031738707987) (lf 50031738707987)) (node (lf 9150449853405433594008) (lf 1035927976967716918) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123710025179345) (lf 1130484879725854732) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391835) (lf 8781343810401557757964) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 1116987274916986924) (lf 7305766427282834440228) (lf 13221798021)) (node (lf 125906229502117) (lf 1080949679992946716) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762757849154) (lf 954868679890862144) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 132507192058031) (lf 1130507971080994852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600842271574581133446) (lf 16107266160) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 8486529189186280128556) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 15435907174) (lf 14966989007) (lf 14966989007)) (node (lf 136905708437720) (lf 1130517869235929162) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 47832446984211) (lf 774702705905336344) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388627) (lf 954863182198292534) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 126452293746778) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178789) (lf 7010510420318724866056) (lf 3178789) (lf 3178789))) (node (node (lf 2214830093) (lf 774704906270769180) (lf 2214830093) (lf 2214830093)) (node (lf 1564735) (lf 1116998268757737530) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1130485979774369812) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 5682272796012252938260) (lf 3457383) (lf 3457383)))) (node (node (node (lf 352267) (lf 864791188308672523) (lf 999900283755282474) (lf 352267)) (node (lf 127005875298467) (lf 819749695953223724) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174300739) (lf 1035933474525855808) (lf 58829174300739) (lf 58829174300739)) (node (lf 132507057660081) (lf 137999850209318) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940553) (lf 126450683002891) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 819754094268170292) (lf 7449600047) (lf 7449600047)) (node (lf 132505178595533) (lf 112158642487372) (lf 132505178595533) (lf 132505178595533)) (node (lf 3219847) (lf 6493884492663606050824) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346069) (lf 83571339903000) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 8412580088802280210486) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 9150621013826612281444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 855785093397463048) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 8264961085922410414108) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 112157300195386) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731273252903) (lf 137998775877654) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375481) (lf 891794094777696276) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 693636808134836246) (lf 155653)) (node (lf 12819095703) (lf 10469457948) (lf 12819095703) (lf 12819095703)) (node (lf 105015575691422) (lf 116555346772026) (lf 105015575691422) (lf 105015575691422)) (node (lf 108203214782563847118798886) (lf 138001058545686) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1663115) (lf 100064886997046) (lf 8781650071668893925418) (lf 1663115)) (node (lf 12416589991) (lf 918828887084318764) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385855918090) (lf 105561572851776) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132506990543024) (lf 1130511270018580522) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1812127763) (lf 123154631229530) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 8855256909476329340980) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353681) (lf 9150611993433217990732) (lf 132506252353681) (lf 132506252353681)) (node (lf 3318163) (lf 5534689829625983565832) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233365) (lf 8412580072309605793816) (lf 48930482233365) (lf 48930482233365)) (node (lf 100617327796375) (lf 112162400469046) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 126452293779558) (lf 15101305045) (lf 15101305045)) (node (lf 3244351) (lf 1071957875511640072) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597575) (lf 954846693215076376) (lf 972859989864153110) (lf 1597575)) (node (lf 1335331) (lf 8855301932278463594524) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1117015860944044090) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 1130507970409906202) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7526974222789667537028) (lf 126452897726522) (lf 7305793463174249873470) (lf 7526974222789667537028)) (node (lf 58827026571307) (lf 8486367059599694495788) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082829) (lf 14228111444) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 138000521297968) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 126450951569419) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494649641645491191824) (lf 9150449850652492824628) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522516036) (lf 9150621005030519259220) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293453) (lf 7305586267904576503816) (lf 3293453) (lf 3293453))) (node (node (lf 972861642219094152) (lf 8486457120597125791768) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16711622839) (lf 954863182332723254) (lf 16711622839) (lf 16711622839)) (node (lf 15034212558) (lf 1130500272620437512) (lf 15034212558) (lf 15034212558)) (node (lf 3178833) (lf 6272559594774731063308) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 819749699509993516) (lf 104465953177632) (lf 2483200005)) (node (lf 12148056227) (lf 85770363387932) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289221) (lf 12885606464) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856897103) (lf 138001997414432) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433745) (lf 105562445430848) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 8265060173910305767468) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 125359358771296) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 1130534361105285182) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283269) (lf 7084252369413516525592) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686353) (lf 1116991671688151092) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 126452293746774) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 101164196823048) (lf 3162395) (lf 3162395))) (node (node (lf 711654513434574986) (lf 774704901707366428) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 32439015923739) (lf 1080963974583681078) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709823844560) (lf 1130494775330652172) (lf 123709823844560) (lf 123709823844560)) (node (lf 3318163) (lf 972854491231813644) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 12080734260) (lf 855785095410728998) (lf 1122313)) (node (lf 56628540137507) (lf 7084360466799689891884) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007486173379) (lf 1008911876090445888) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080995317645164718) (lf 137999715991588) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957261) (lf 112159514902604) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693858444) (lf 1035922480751755308) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 16643981418) (lf 14966972615) (lf 14966972615)) (node (lf 2056429) (lf 1130525566220091472) (lf 2056429) (lf 2056429))) (node (node (lf 100615582834835) (lf 8412526029114077249560) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098979476296319140) (lf 1035927976698921014) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769369) (lf 8486529217773582450784) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260711) (lf 6494019600652427411464) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 8412526031313100505116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823350956087) (lf 737338) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603338648727093284) (lf 1130496974890811412) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244399) (lf 693635708623208468) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 101165136347158) (lf 286739)) (node (lf 53328528793629) (lf 85767947239452) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738356162593) (lf 125351037157434) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 1130514567211335702) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42333143932933) (lf 1116992772475125814) (lf 909831590682116158) (lf 42333143932933)) (node (lf 11879620745) (lf 1008900880973905964) (lf 11879620745) (lf 11879620745)) (node (lf 927853687049044106) (lf 13690945612) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 1130522265135022122) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 7114276875) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1008905279020417076) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898670224) (lf 9150666036628746534988) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3514795) (lf 7305577260705321746440) (lf 3514795) (lf 3514795))) (node (node (lf 10330573015638421454856) (lf 112160387203096) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 1117024657037197418) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 8191210127429340741640) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 810733704162213916) (lf 891797393312579610) (lf 1335443)) (node (lf 11208532131) (lf 10469720092) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1117018059967332410) (lf 13624729795) (lf 13624729795)) (node (lf 16175177933) (lf 1130517866014703642) (lf 16175177933) (lf 16175177933))) (node (node (lf 139275) (lf 131950724382778) (lf 972881980096708670) (lf 139275)) (node (lf 58827831861283) (lf 864785694911365164) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323589) (lf 15435874390) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040053) (lf 138002266783818) (lf 2040053) (lf 2040053))) (node (node (lf 117108257235091) (lf 1117019160754192486) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 12080332852) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 126450683035734) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 8191029983444245594120) (lf 3244303) (lf 3244303))) (node (node (lf 972878684850651272) (lf 83571340165144) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 136902151184565) (lf 1035927976699150390) (lf 136902151184565) (lf 136902151184565)) (node (lf 123160269275294) (lf 1130512367248523272) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375445) (lf 7969660049559096819724) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074084997) (lf 11543863340) (lf 999917870841004064) (lf 11074084997)) (node (lf 125906229436579) (lf 8412724189696705167388) (lf 125906229436579) (lf 125906229436579)) (node (lf 954875284410613892) (lf 126456722931776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076833839) (lf 138003608223776) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695883) (lf 1106006) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 1008900880974135340) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 136354475212896) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 1130525565414785092) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230218758660702340) (lf 6641602569237720039448) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 8855464075059188760628) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 1035951066443415642) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293467) (lf 6272631650169745866760) (lf 3293467) (lf 3293467))) (node (node (lf 86871821664394) (lf 774704903586414620) (lf 86871821664394) (lf 86871821664394)) (node (lf 483357) (lf 954868679756480570) (lf 483357) (lf 483357)) (node (lf 7181492323) (lf 1130507969470382092) (lf 7181492323) (lf 7181492323)) (node (lf 3490145) (lf 7969759128750899150860) (lf 3490145) (lf 3490145)))) (node (node (node (lf 145136608681988) (lf 1026919680415924276) (lf 909818391173873702) (lf 145136608681988)) (node (lf 1324114369164140578) (lf 8264952087519248678956) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 126457663250566) (lf 105561572720704) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856913457) (lf 138001058676774) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288604689) (lf 1080976070084001868) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 9150666019036560490540) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 16644030584) (lf 1712209) (lf 1712209)) (node (lf 69826438225983) (lf 138003608305758) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 711652314142883974) (lf 83568655548440) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098979476296204436) (lf 100064014319670) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136904298930329) (lf 8855473106447699329120) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244331) (lf 7453250292487068925960) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 810733703289798684) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705583) (lf 868410) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099008066820260004) (lf 1130511268542185492) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408241) (lf 7305604288900155785236) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 7969732112650693017622) (lf 1106053)) (node (lf 53330676293661) (lf 1116978477548388380) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624272048) (lf 125351037190202) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870067985174806694) (lf 137998776467478) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 105562444922938) (lf 1071961177267748926) (lf 81000834017446539126980612)) (node (lf 101166882275492) (lf 1080958476085575724) (lf 101166882275492) (lf 101166882275492)) (node (lf 1679437) (lf 13691240524) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 138001058758704) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 9060728922) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622125) (lf 1080962874132086836) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 1080980466318360660) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 8191020976244990836744) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 125354526933016) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 131953610063926) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701915) (lf 1130480481410842632) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293511) (lf 7453376393276635529224) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 855785094605422618) (lf 1089541)) (node (lf 11476983971) (lf 10469851164) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 126452293746746) (lf 15235375299) (lf 15235375299)) (node (lf 15906480301) (lf 1130534358689366042) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 12886007872) (lf 909835983359918150) (lf 385035)) (node (lf 90068884532267569981440010) (lf 11543461932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132676) (lf 1032278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523817079) (lf 138004682702958) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339658901) (lf 131950724382826) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 12080463924) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406036) (lf 123152416637014) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195157) (lf 6493947543058389352456) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 8855464059666025971736) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526425) (lf 1035927976699183158) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 1130525561388253192) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408215) (lf 7010456379322219577356) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221601413) (lf 1035922481624170540) (lf 7969759141945038684196) (lf 13221601413)) (node (lf 15369412773) (lf 1035913683316555804) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 12885934144) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 1130496975964553252) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (node (lf 130303739125925) (lf 1116987273641672748) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 131956697071716) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 1130525565549002822) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 30238247673875) (lf 7822194189957278826520) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170915) (lf 864791188308705334) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 123153758814298) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277089) (lf 7453223270889304653832) (lf 3277089) (lf 3277089))) (node (node (lf 2214830107) (lf 774704904928591900) (lf 2214830107) (lf 2214830107)) (node (lf 434221) (lf 1035933474257109050) (lf 434221) (lf 434221)) (node (lf 15369789603) (lf 1130517865075179532) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 999900281742016524) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1138699) (lf 1116991672695062580) (lf 855785095679164458) (lf 1138699)) (node (lf 15503515811) (lf 819749694074175532) (lf 15503515811) (lf 15503515811)) (node (lf 58829174317131) (lf 8486529200181396406336) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657386792662138928) (lf 1130514568285077542) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11879456909) (lf 123151745466379) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 7084369478396991160372) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 112156226535500) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162371) (lf 5682227753418909384712) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 83569997725720) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 864791189785149494) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354006204568) (lf 1117015861346893920) (lf 136354006204568) (lf 136354006204568)) (node (lf 3244337) (lf 7305703361494888349704) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 7527091322972686172188) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 112156226453562) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1892455) (lf 1130525562193559572) (lf 1892455) (lf 1892455)) (node (lf 3391859) (lf 765693303332274196) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597573) (lf 810731505138958360) (lf 972878684648833046) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 864776896402423836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 136347495645242) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 1130494776270176282) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552868493) (lf 9060433978) (lf 1071971072872398928) (lf 112711552868493)) (node (lf 101166882259080) (lf 7527136367765052981292) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388872717) (lf 126458065109076) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 1130514568956166192) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 1080987065200279648) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446929) (lf 8412580087702768582708) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916739) (lf 8486529211176512684116) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 6493929528659879837704) (lf 3178765) (lf 3178765))) (node (node (lf 119307280490633) (lf 136349643374616) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526455) (lf 918834385582129206) (lf 12953526455) (lf 12953526455)) (node (lf 69825364418639) (lf 137997836353544) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260747) (lf 972852293282758664) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 85771235967004) (lf 8191210137324945391642) (lf 4630585349)) (node (lf 1351717) (lf 918820091662532636) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 1117024657037197370) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574827) (lf 138000520839200) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9961593105864873607178) (lf 1035933476740448320) (lf 1071967769371410506) (lf 9961593105864873607178)) (node (lf 95668988559498) (lf 11543593004) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854107422429315212) (lf 868442) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800679) (lf 1130517868430622782) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136316053) (lf 131950724497520) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607917) (lf 8486421107193269551156) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775721031) (lf 1035953265466703958) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277079) (lf 7453178234893030866952) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 1080947480969691160) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341803) (lf 8855473083357955145782) (lf 4228341803) (lf 4228341803)) (node (lf 123709890961617) (lf 1130485979237498892) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440987) (lf 765688905285763084) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122439) (lf 94567329153068) (lf 828755801064947750) (lf 1122439)) (node (lf 125905692565637) (lf 85770363551772) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229558850871362) (lf 8412670166292385923136) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 131957436235982) (lf 1130512369127571492) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187857) (lf 16644104312) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 1026915280154820652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 131956831289446) (lf 16040730831) (lf 16040730831)) (node (lf 136905708437688) (lf 1130522267282505802) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10256632915856673923090) (lf 774702707247513624) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1482805) (lf 100061329965110) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 131948912394330) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195173) (lf 7305658325498614562824) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 6715425576528734748700) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 105561572507706) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 1130488178797658132) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391851) (lf 6493929535256949604372) (lf 3391851) (lf 3391851)))) (node (node (node (lf 614411) (lf 864791193341919286) (lf 101166479114282) (lf 614411)) (node (lf 8486322024707295297670) (lf 819749697295401004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 8855473088855513284672) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124990160) (lf 1130534359494672422) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14027202705) (lf 126453166162006) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 8264961099116549947444) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353743) (lf 8486511192379956658252) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227907) (lf 7010393326728413020168) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 105563317338136) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091735) (lf 8486367065097252634678) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 1117018059967381604) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522869) (lf 891813890416492552) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 8412535038512355262492) (lf 6375858207) (lf 6375858207)) (node (lf 105565935550638) (lf 1080976068271767610) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808365607) (lf 1130493676490096662) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408249) (lf 909808493555613716) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 7010456384819777716246) (lf 286725)) (node (lf 14966579351) (lf 918820090991296540) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 1080980466318344250) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 1130507970141470742) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 1026920779927552054) (lf 972878686393663536) (lf 1155085)) (node (lf 11879637129) (lf 954857684640153644) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385788735498) (lf 1080969472141819968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 1130512369530224682) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 125353654517850) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 864790088797077556) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670284) (lf 8855473095452583051340) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3350935) (lf 5682263782215928414216) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 864774698452910104) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 116560447045686) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 9150666050922397696102) (lf 15101305037) (lf 15101305037)) (node (lf 3277119) (lf 7231979435594699227144) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204363) (lf 1035911486507892760) (lf 747682203089240090) (lf 1204363)) (node (lf 2617548835) (lf 864776898818342940) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 123153758814266) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 1130511268944838682) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046280383705464964) (lf 126453166161978) (lf 8781532989073698357310) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 864785693569187884) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 737366) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 1130534360165761072) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840616371454885892) (lf 126453166194790) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11216124835161333678096) (lf 864790092957876276) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531272257522515988) (lf 1080980466318524500) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326221) (lf 7453160220494521352200) (lf 3326221) (lf 3326221))) (node (node (lf 972878684850667668) (lf 954846691000483864) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 136901614297241) (lf 8412670160794827784246) (lf 136901614297241) (lf 136901614297241)) (node (lf 123160269275294) (lf 138001058430984) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211601) (lf 7010429357724455305228) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630814725) (lf 94567328596012) (lf 118759604551712) (lf 4630814725)) (node (lf 15369281699) (lf 1035913683048022044) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311429) (lf 12885639232) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574799) (lf 138002265882656) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695889) (lf 13691314252) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 954857684774584364) (lf 3020251173) (lf 3020251173)) (node (lf 6376005711) (lf 126458870415456) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 1130512371275055172) (lf 7986667575) (lf 7986667575))) (node (node (lf 6641530511650192507012) (lf 85772107743256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607889) (lf 1080962874132348980) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426780905495) (lf 8456585302) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195163) (lf 891787497707929608) (lf 3195163) (lf 3195163))) (node (node (lf 711654513434574986) (lf 7084324429206577840156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 532539) (lf 1116992771602710582) (lf 532539) (lf 532539)) (node (lf 1859683) (lf 1130496974353940492) (lf 1859683) (lf 1859683)) (node (lf 3375457) (lf 7010501415318493364236) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13745036271621) (lf 954862086377865268) (lf 7231979452087373643814) (lf 13745036271621)) (node (lf 56628540203047) (lf 98967589650476) (lf 56628540203047) (lf 56628540203047)) (node (lf 113263053914246) (lf 1035933474257322048) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407076245678) (lf 1130534359360454692) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731785) (lf 1008918476045942860) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 1080958476085968940) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1032298) (lf 16040714439) (lf 16040714439)) (node (lf 2056413) (lf 138002668781648) (lf 2056413) (lf 2056413))) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098979476296319124) (lf 100062672142390) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930389) (lf 8855464099248444571744) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309863) (lf 828755799051681800) (lf 3309863) (lf 3309863))) (node (node (lf 120956816359564) (lf 8486313007608072929308) (lf 120956816359564) (lf 120956816359564)) (node (lf 69823350956063) (lf 15033172026) (lf 69823350956063) (lf 69823350956063)) (node (lf 125909316706469) (lf 1130500273425743892) (lf 125909316706469) (lf 125909316706469)) (node (lf 3285391) (lf 6125012668180596998164) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 909809593067241494) (lf 548883)) (node (lf 35736342749209) (lf 1026906483658801180) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362477601) (lf 7114244154) (lf 4362477601) (lf 4362477601)) (node (lf 1071983720075411622) (lf 1130517865746268182) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 42334217805837) (lf 100064014286859) (lf 972881985465417790) (lf 42334217805837)) (node (lf 12416491657) (lf 1026915279751823404) (lf 12416491657) (lf 12416491657)) (node (lf 113263389532298) (lf 123158993305676) (lf 113263389532298) (lf 113263389532298)) (node (lf 1666396739890462770) (lf 1130525563669954602) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 9329000538) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 1026919677798334516) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898653840) (lf 1026937269984608340) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3547567) (lf 7453151213295266594824) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 125356540198966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 131949851967594) (lf 14832738461) (lf 14832738461)) (node (lf 3211591) (lf 8781505937789120135176) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 85771235573788) (lf 972862187813208090) (lf 1597587)) (node (lf 11476967587) (lf 123155772080156) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 125352782102586) (lf 14161600707) (lf 14161600707)) (node (lf 16175177901) (lf 1130522264061280282) (lf 16175177901) (lf 16175177901))) (node (node (lf 253969) (lf 136348770959418) (lf 8781623061066245931070) (lf 253969)) (node (lf 90067113590792198824411146) (lf 112161729380396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 868438) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 138002669437008) (lf 2007269) (lf 2007269))) (node (node (lf 99516339626131) (lf 126452897923174) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 123157382692916) (lf 12953460911) (lf 12953460911)) (node (lf 119311307415701) (lf 7114276950) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 8781325793804024987656) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 1008889887871205400) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1116992771199778870) (lf 12416622745) (lf 12416622745)) (node (lf 14966964382) (lf 1130514566271811592) (lf 14966964382) (lf 14966964382)) (node (lf 3391829) (lf 5682272791614206427148) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 94567328825388) (lf 118754235842592) (lf 13221568645)) (node (lf 12148121765) (lf 1008892086894460956) (lf 12148121765) (lf 12148121765)) (node (lf 1026932878448541828) (lf 12885770304) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438324303) (lf 16845176864) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302663) (lf 1138778) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 94566456410156) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 15033417824) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 1130534361507938372) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 774702702684110872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 1026919679543509044) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215052822) (lf 123152416637018) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178785) (lf 6493992579054663139336) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 774704903854850076) (lf 1286173) (lf 1286173)) (node (lf 532533) (lf 105558888153146) (lf 532533) (lf 532533)) (node (lf 7181459523) (lf 1130511268005314572) (lf 7181459523) (lf 7181459523)) (node (lf 3514795) (lf 7010555458514021908492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 145137145610249) (lf 1035926879670681652) (lf 8781559997477323096102) (lf 145137145610249)) (node (lf 1324114369164197927) (lf 8486313016404165951532) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1035941177349128326) (lf 8412724209487914467392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856716849) (lf 1130507971215212582) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 1117004867103031372) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 1080958477025542188) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 954875276960628812) (lf 62128917192781) (lf 62128917192781)) (node (lf 1720444884563640414) (lf 1130534363252768862) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 819738705199775878) (lf 83568923983896) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 136354476007636) (lf 1035951068054077536) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309867) (lf 8191120055436793167880) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 819740897981153308) (lf 4228128799) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 16107044922) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099004218327990436) (lf 1130512368053829652) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457393) (lf 7969687075554907602964) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 7453250300183650320406) (lf 1138821)) (node (lf 35736342700049) (lf 105563585773596) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953567416) (lf 126450683035706) (lf 12953567416) (lf 12953567416)) (node (lf 62129454243941) (lf 1130534358420930582) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017453136398098442) (lf 1105978) (lf 1071965575314260038) (lf 81000834017453136398098442)) (node (lf 96768164659336) (lf 1116987273641410604) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921925) (lf 14227783764) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 1130507971886301232) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 9329164378) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605713) (lf 98964502691892) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 1117009263874195540) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 5682272789415183171592) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507017) (lf 126454038577176) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639157) (lf 136351656640566) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701911) (lf 1130484879457419272) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342663) (lf 7969885227341442498568) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 85771235835932) (lf 972878684917268506) (lf 872488965)) (node (lf 12013854883) (lf 131951865233436) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 131948912394298) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080994217999302828) (lf 137999715434528) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 647179) (lf 12886040640) (lf 8781560015069509140550) (lf 647179)) (node (lf 783720904639398026) (lf 123156845821996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8117504253868195217548) (lf 15033172058) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147495) (lf 1130511271360757822) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525703317) (lf 136348770959466) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686289) (lf 131953475846196) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 1080987063388209238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227925) (lf 828747002958528520) (lf 3227925) (lf 3227925))) (node (node (lf 50029859659795) (lf 1026904286380720152) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711688377) (lf 100064014581814) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457315920) (lf 137997836943368) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424599) (lf 7305604284502109274124) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 94567328989228) (lf 7010555471708161441828) (lf 11074183301)) (node (lf 15369281669) (lf 8855473069064303984668) (lf 15369281669) (lf 15369281669)) (node (lf 56630687883331) (lf 8265060184905422045248) (lf 56630687883331) (lf 56630687883331)) (node (lf 110621361578709332567638062) (lf 1130500274499485732) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695903) (lf 15435874315) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 94566456442924) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 136354743648356) (lf 14027448523) (lf 14027448523)) (node (lf 206716307046488) (lf 138001997692998) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 30238650343447) (lf 774702704563159064) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 12214288438) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 126450951569498) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293473) (lf 7969732104954111623176) (lf 3293473) (lf 3293473))) (node (node (lf 15944730714125) (lf 8855211860285916020764) (lf 15944730714125) (lf 15944730714125)) (node (lf 434205) (lf 105560230330426) (lf 434205) (lf 434205)) (node (lf 15504007363) (lf 1130525561656688652) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 1071957875780075532) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106507) (lf 1116991672963498036) (lf 891813892698193962) (lf 106507)) (node (lf 12282355879) (lf 7084369473998944649260) (lf 12282355879) (lf 12282355879)) (node (lf 50032947060803) (lf 1026926275271098432) (lf 50032947060803) (lf 50032947060803)) (node (lf 1657386792259289136) (lf 1130517866820010022) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14026940557) (lf 123154631229526) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 100067638165556) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078771728) (lf 1008918473160212556) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3187075) (lf 6051162634893771505672) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768341) (lf 1080947480969297944) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 864791190053584950) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007576) (lf 1035953265735155812) (lf 136354476007576) (lf 136354476007576)) (node (lf 3260721) (lf 7453277314084833198088) (lf 3260721) (lf 3260721))) (node (node (lf 6375596059) (lf 7822239228152575868956) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 1008918473160097850) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029942616135) (lf 1130534358286712852) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424627) (lf 101165002129428) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138823) (lf 83572212318232) (lf 1071957876451164182) (lf 1138823)) (node (lf 87046201075363972919820304) (lf 8412580074508629049372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 8456454202) (lf 4765294659) (lf 4765294659)) (node (lf 61030076801099) (lf 1130496975293464602) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293049477) (lf 9328869434) (lf 118759604682840) (lf 95118293049477)) (node (lf 1400875) (lf 7822284272944942678060) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 14227947604) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056419) (lf 1130517867491098672) (lf 2056419) (lf 2056419))) (node (node (lf 46731190542357) (lf 1117015862219309152) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 8486367063997741006900) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 8855464092651374805076) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 828744803935240200) (lf 3195149) (lf 3195149))) (node (node (lf 119309428007061) (lf 10201579544) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719513) (lf 8486421108292781178934) (lf 106115288719513) (lf 106115288719513)) (node (lf 105784551419033653416149022) (lf 1130493675550572552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293515) (lf 8781650052977196253192) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 1080949681536499740) (lf 8781505947684724785178) (lf 1409392645)) (node (lf 55528894341157) (lf 8486421093999130017820) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 131949851967546) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929871) (lf 16845832224) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187979) (lf 105560230330379) (lf 8781650092559614853200) (lf 1187979)) (node (lf 1417261) (lf 131952938975276) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 16107044954) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800663) (lf 1130522266477199422) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626117) (lf 136348771008632) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833297) (lf 8412670159695316156468) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 1080989262411497558) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293463) (lf 7674539163777948139528) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 1116976278525526040) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341787) (lf 1035927978309894198) (lf 4228341787) (lf 4228341787)) (node (lf 123709958095064) (lf 1130488178260787212) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473755) (lf 855760899175350284) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1237127) (lf 819754097556504628) (lf 7305676356389798494246) (lf 1237127)) (node (lf 125906229436549) (lf 1080949680932519964) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468229559387742274) (lf 8855392024062220468288) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 131957436235950) (lf 1130514568150859812) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1140957193) (lf 16644137080) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907620) (lf 9150611975841031946284) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 136354877866086) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 1130525565817438282) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777031044749778962) (lf 7084360455804573614104) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1387137825643986964) (lf 100061598400566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 8456585306) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 7453232278088559411208) (lf 3162407) (lf 3162407))) (node (node (lf 86321998758028) (lf 810733698726395932) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356244527) (lf 13690830906) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603338648727339076) (lf 137998641659924) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3441003) (lf 828744804740546580) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1155211) (lf 12214951990) (lf 7453340383171314171946) (lf 1155211)) (node (lf 11879637157) (lf 819749698637578284) (lf 11879637157) (lf 11879637157)) (node (lf 58829979607107) (lf 1035933475868033088) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507124990128) (lf 1130500274902138922) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1204243) (lf 7114244107) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 8412535051706494795828) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 9150593979034708475980) (lf 132506252353741) (lf 132506252353741)) (node (lf 3252619) (lf 7305541231908302716936) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233367) (lf 7822284261949826400280) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107859607) (lf 864791191127326774) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 125352782151780) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359031) (lf 909828288926007304) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 8486322014807327686684) (lf 10671579287) (lf 10671579287)) (node (lf 105565935550622) (lf 1117004865827602490) (lf 105565935550622) (lf 105565935550622)) (node (lf 65428391780391) (lf 1130494776001740822) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424633) (lf 972858889278324756) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 7969687076654419230742) (lf 548869)) (node (lf 14966841503) (lf 954848888547131420) (lf 14966841503) (lf 14966841503)) (node (lf 4362592305) (lf 6040502330) (lf 4362592305) (lf 4362592305)) (node (lf 131407143297191) (lf 1130511268676403222) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 24740957921293) (lf 1035927979182309430) (lf 8191327243009885143088) (lf 24740957921293)) (node (lf 12416508041) (lf 94563771826220) (lf 12416508041) (lf 12416508041)) (node (lf 113813212455107) (lf 1116998269160849472) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 1130514568553513002) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 126452897726554) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 12080070708) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 9150621000632472748108) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3449251) (lf 6493920521460625080328) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233353) (lf 9150449835259330035736) (lf 48930482233353) (lf 48930482233353)) (node (lf 7010591510958326464662) (lf 12214517814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 1080990362862747750) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 1116976279800709144) (lf 765696601867157530) (lf 1335435)) (node (lf 2885984291) (lf 116558702215196) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 125351439925306) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 1130512368456482842) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980976582794) (lf 7114014731) (lf 8191246185913173721150) (lf 7527046286980976582794)) (node (lf 32438747488291) (lf 8855301941074556616748) (lf 32438747488291) (lf 32438747488291)) (node (lf 112713566560397) (lf 15033172054) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 138001461477438) (lf 1728691) (lf 1728691))) (node (node (lf 86321931657363) (lf 1080990361923141643) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124835161333661712) (lf 116560312827956) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1531270608053633044) (lf 1080980467258097748) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 7674521149379438624776) (lf 3162383) (lf 3162383))) (node (node (lf 7969822186296669536392) (lf 8855392002071987912728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526453) (lf 100061598629942) (lf 12953526453) (lf 12953526453)) (node (lf 15034212510) (lf 1130507969201946632) (lf 15034212510) (lf 15034212510)) (node (lf 3244369) (lf 7305577262904345001996) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 864785695783780396) (lf 122058139484192) (lf 9463472261)) (node (lf 99517413499043) (lf 85769021243420) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 123158187999296) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 138002668584992) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302667) (lf 13691347020) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 8265096202707324796972) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 15033253984) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 1130514570298343492) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822122132367603810436) (lf 702645111867277336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320592) (lf 8412724202890844700724) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151174) (lf 131949851967574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244315) (lf 972852292208558088) (lf 3244315) (lf 3244315))) (node (node (lf 86871888846986) (lf 94568469331996) (lf 86871888846986) (lf 86871888846986)) (node (lf 483381) (lf 12885426234) (lf 483381) (lf 483381)) (node (lf 6913040483) (lf 1130500272888872972) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 7969732107153134878732) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188963496839159812) (lf 98965375336500) (lf 8191210143922015158310) (lf 1188963496839159812)) (node (lf 1324087980348203042) (lf 7527082324569524437036) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1035941177349128326) (lf 105560230543424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 1130496976098770982) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 1026932874555457612) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 1116987273641803820) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 136355548954736) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 1130534362313244752) (lf 1941725) (lf 1941725))) (node (node (lf 100615985488019) (lf 10201022488) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 1080963973643714614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622493337) (lf 9150612004428334268512) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162411) (lf 7010528434717234380808) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 810733701947621404) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 15301640250) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307497435301) (lf 138001058529300) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309935) (lf 6272586620770541846548) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 972859988789952534) (lf 548899)) (node (lf 35736342732825) (lf 85769020981276) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691389105) (lf 8456421434) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 1130522263792844822) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 80999653353768227677749252) (lf 100064887291958) (lf 999903583229689918) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 1035922479140782124) (lf 12416589961) (lf 12416589961)) (node (lf 112163810721930) (lf 126457528238156) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056437) (lf 138000118644778) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 131950724382810) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 1035926877187293236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1035944469373567060) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 7674512142180183867400) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462613) (lf 10201251864) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 126456051843126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 136347898544234) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 7305793433487435923464) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 864776899690758172) (lf 7010510430214329516058) (lf 1597603)) (node (lf 12013838499) (lf 125354795368476) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 126450951569466) (lf 15235342531) (lf 15235342531)) (node (lf 15906676941) (lf 1130525562596212762) (lf 15906676941) (lf 15906676941))) (node (node (lf 385041) (lf 9060728890) (lf 8781650082664010203198) (lf 385041)) (node (lf 90068884478223274941366282) (lf 116559775957036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 16107044950) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007253) (lf 138003608961118) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 126452293746699) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686383) (lf 125356405981236) (lf 16174686383) (lf 16174686383)) (node (lf 121510330671253) (lf 136347495645270) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293455) (lf 6125012661583527231496) (lf 3293455) (lf 3293455))) (node (node (lf 32437539397651) (lf 8486529178191163850776) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622837) (lf 100064014549046) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1130517864806744072) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 6125012663782550487052) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 94567328858156) (lf 7010510435711887654948) (lf 10000375941)) (node (lf 15369347237) (lf 8855464061865049227292) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276495052932) (lf 131954281152576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438324271) (lf 138004682096672) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433735) (lf 15033491552) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 1035922479141044268) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 126459138850916) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264484952) (lf 1130514570432561222) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7822230220957885309060) (lf 7084324427007554584600) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 8855473082258443518004) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1080987063388209242) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 7010501413119470108680) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 8412490002516081475612) (lf 18143888236565) (lf 18143888236565)) (node (lf 532525) (lf 105559156588602) (lf 532525) (lf 532525)) (node (lf 15504023779) (lf 1130512367516958732) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 7969786150348663422988) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10268844169) (lf 98965375500340) (lf 828759099868315690) (lf 10268844169)) (node (lf 10847144912193109418018) (lf 9150395803058917769260) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 1130511269750145062) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 9060434006) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 1116987274044571692) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 8486457149184428113996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1720444884563640382) (lf 138004682096744) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 819742003801809030) (lf 1008889885857628184) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 34638307581975) (lf 7527136373262611120182) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866671256) (lf 123153758896224) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178801) (lf 8781415865796572561416) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 7084369465202851627036) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608856825886) (lf 16643981370) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9003074083391570215076) (lf 1130514567077117972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3482023) (lf 8191048004439824875540) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 702645114081869848) (lf 7969786155846221561878) (lf 1204357)) (node (lf 53330676293657) (lf 7822284264148849655836) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953567408) (lf 7114276922) (lf 12953567408) (lf 12953567408)) (node (lf 66527500755045) (lf 137999044313114) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293082253) (lf 1138746) (lf 999910180299456586) (lf 95118293082253)) (node (lf 101166211170440) (lf 94566456180780) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921869) (lf 14227816532) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 1130511270421233712) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1026943869671735392) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 105565196386356) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151171) (lf 8855446078252865290324) (lf 5839151171) (lf 5839151171)) (node (lf 3260681) (lf 6051207670890045292552) (lf 3260681) (lf 3260681))) (node (node (lf 119309428007063) (lf 10201415704) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 12214845494) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451415) (lf 1130485978969063432) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195211) (lf 8781541966586139164680) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 1026906486276390940) (lf 999900282681540634) (lf 1409359877)) (node (lf 12013887651) (lf 136349911810076) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 136347495776314) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 137999849668640) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 105562445103168) (lf 1071965570348154950) (lf 385055)) (node (lf 95669055742090) (lf 125355869110316) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707800064226900869260) (lf 15301640282) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147479) (lf 1130512370872401982) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516071190661) (lf 9329164394) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686381) (lf 136351522422836) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 1117015860944044118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162391) (lf 7010456377123196321800) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 1035911484293300248) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 1026920779055136822) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457315872) (lf 1130534357481406472) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490135) (lf 7969687071156861091852) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 1116987274648551468) (lf 7969786163542802956324) (lf 13221666949)) (node (lf 99517413499013) (lf 1035913684658733084) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687948871) (lf 9150503900445091135552) (lf 56630687948871) (lf 56630687948871)) (node (lf 110621361578709332299202606) (lf 138001058660388) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695919) (lf 1138794) (lf 1695919) (lf 1695919)) (node (lf 130304007577741) (lf 8486511174787770613804) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 15301853284) (lf 14027448519) (lf 14027448519)) (node (lf 136905775325369) (lf 1130534361642156102) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47832447000599) (lf 774702704831594520) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 918834384642457654) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 1080990361923141722) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326241) (lf 6272640657369000624136) (lf 3326241) (lf 3326241))) (node (node (lf 18143888187405) (lf 9150359765465805717532) (lf 18143888187405) (lf 18143888187405)) (node (lf 368669) (lf 1080969471201902650) (lf 368669) (lf 368669)) (node (lf 15504007331) (lf 1130534357749841932) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 1071933684510949388) (lf 3506533) (lf 3506533)))) (node (node (node (lf 221195) (lf 100064886734902) (lf 972878685991010346) (lf 221195)) (node (lf 15503646887) (lf 100067101294636) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 1026926276613275712) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507191877809) (lf 1130525563401519142) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456905) (lf 126452897726550) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 7527091336166825705524) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 112157300310092) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 6272523563778688778248) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 1116976278525132824) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 8265006136212335362102) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454554264) (lf 8855473108646722584676) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309873) (lf 7969786148149640167432) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 819740899860201500) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 1035940071326974010) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616103) (lf 1130488178931875862) (lf 61029942616103) (lf 61029942616103)) (node (lf 3252619) (lf 855765297221861396) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 10201653272) (lf 8191210135125922136086) (lf 1204359)) (node (lf 87046201075363972919787536) (lf 8486367050803601473564) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 1026943867054456890) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 1130500273828397082) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 123154631229498) (lf 1071978769453793374) (lf 112711552966797)) (node (lf 25841543503907) (lf 864785692227010604) (lf 25841543503907) (lf 25841543503907)) (node (lf 1495239061920055308) (lf 131955623329876) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056403) (lf 1130522265537675312) (lf 2056403) (lf 2056403))) (node (node (lf 46732801155093) (lf 125353654567012) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678124) (lf 864790091615698996) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 116562394103954) (lf 1026937271729553492) (lf 116562394103954) (lf 116562394103954)) (node (lf 3244301) (lf 7010438362724686807048) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007049) (lf 7822338305145354944536) (lf 119309428007049) (lf 119309428007049)) (node (lf 136902151184567) (lf 918834386655871030) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658228184424664121374) (lf 1130494775062216712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342667) (lf 1071931485487693832) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 1116978478555529244) (lf 8781541976481743814682) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 8412670146501176623132) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 136347898544186) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929839) (lf 138001460477984) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187975) (lf 1116998270033264704) (lf 1071971067906293840) (lf 1187975)) (node (lf 26941055131685) (lf 136350985551916) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 16643981402) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 1130525565012131902) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670533) (lf 6346382606463792283672) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460881) (lf 8855392017465150701620) (lf 12953460881) (lf 12953460881)) (node (lf 48934106488855) (lf 125352782102614) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326231) (lf 7969687068957837836296) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 6641602571436743295004) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3959775259) (lf 1080963973644107830) (lf 3959775259) (lf 3959775259)) (node (lf 123709958095056) (lf 137998104789004) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490139) (lf 891789696731185164) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1368199) (lf 98965375107124) (lf 7453250308979743342630) (lf 1368199)) (node (lf 8412526040113556504708) (lf 6715425585324827770924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468229559387799623) (lf 1026926274868330560) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1080995317645164718) (lf 1130517866685792292) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214731789) (lf 1106046) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907596) (lf 1035922479409578028) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 15436071014) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521802424) (lf 138002266128458) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777044239291973655) (lf 98966247473176) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 99517816152213) (lf 1008906378532044854) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 131949851967578) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211559) (lf 8191102041038283653128) (lf 3211559) (lf 3211559))) (node (node (lf 120956816408724) (lf 7084360458003596869660) (lf 120956816408724) (lf 120956816408724)) (node (lf 69823350956091) (lf 14227767354) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603338648727339044) (lf 1130493676355878932) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457387) (lf 7969669061156398088212) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1269899) (lf 918834388870463542) (lf 8781505956480817807402) (lf 1269899)) (node (lf 12416508069) (lf 864785690750566444) (lf 12416508069) (lf 12416508069)) (node (lf 99739700883462732043010058) (lf 1080969471202246720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1085498367919390896) (lf 138001058709546) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 136348770959446) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 8486322028001467220020) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 8486529206778466173004) (lf 123709085556881) (lf 123709085556881)) (node (lf 3285391) (lf 7453115184498247565320) (lf 3285391) (lf 3285391))) (node (node (lf 48929945346057) (lf 864774697110732824) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669463) (lf 9150449851752004452406) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224275482) (lf 1080990361923174502) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424567) (lf 972878683709308936) (lf 3424567) (lf 3424567))) (node (node (lf 12819095707) (lf 819740902544556060) (lf 12819095707) (lf 12819095707)) (node (lf 105565935485086) (lf 112158642372666) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808136231) (lf 1130496975025029142) (lf 61029808136231) (lf 61029808136231)) (node (lf 3449251) (lf 972878684514615316) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p44106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af456989570dde433469a46ff909e45a45658e910182081c10181ff1dda38547198103139a3b8426e86fe8a7b10145658e91069a2a2456882a9109e45a403c853d2305256e249847e8dff3b5c2a18ac8869b45a45658e9100f21bfc42d8a9715d20aa48b5834d080a45d429ec0c301ae45f21a6c3fb226e2b2c74886ff22d60ffc18483fb15d22a5c8b4853d156e1a8434a8e15071a45041d18395074214545778a7112b61adc69a834d21a61fe48c2c80f0fe145ae103820303fe3bb470a8e330af23b8426e916b1dad45d65658e910dfe45d48bfc40f1d6545d62028acb1d222a5c57482a922d201e47529175040e3bb4727914b01d6456a8bac40322db0e6c20c516b8a862b32565c08122d51bfe8b684050dfe45d48b4807915963bb48c280c3019245fa8c2c07900ba100c1b6837b070a39ec11482ef04ce1d8437e872b083245a419f8e4f230a036425f84d9017603b477351859c9e1b9403e807f1bae078471981d110512b2e03c916d080a1bfc02e917522d2452c565840306da0e1473d822905de099c3b086fd0e5602ec06d8e4f01be03b46eb8ee700fa457c06c8e3309aa15e47704acba296032406b82e505fe457c7528e3322b615e48a980e115963b828c0c4a3091945b68b686fe9597123477384a31bad1bfe8ba8acb1dda1bfc1ff917b81ae16b28a0d17b01fa040c8a046ffa2ea45a420291810186032406b82e505fe0c147528e9100f21bfa8c0d17523052b2e70a917522d2165c565807b0af238cc03f81cb22d603f4748917b080a46048c1c40307363aca8c0c07f22d2030c8bfc0d705ca45f617f86ff1d4945ee1fd83ff06da0b9418481611cf645e639e822904ce45de38187649597164c2cb858f22ea1b94770808322d63a445658a87077e38cc0e5802d092213542df51758dca030406380d5040e07fc7768e331c9e165c2c98579229e3b8424689cb1596078425185bea2e720443edc80b0fb545c63b2916f81761c0c397516da26e0fea8b5c305056d45a6727916783ce07a40f58e331c2a459603f915ea2c702dc8b0c22904cd45762d68eeca2a344dc70a453d8a7a0fec8a291510192034c06b82e505fe0c147528e9100f245748b08e3303d2393a8b0c1cb0216393c0f58e14a2bf042c0e5515d880a1bfe37f8e4ea2b70c748acc0bb22af1dbc8aac8070e4d454e077831d0ede1bd439380bb0982130c8a446ff81d60c743b787750dea1bfc39387530176452c77685a90b5e08740e6914f038e38ca8a8c53d228a1b8c34e868f0806031c06a81e7040e080c0ff82b71dda38547198e91020627347708491084a17a24e6ce331c9e453c8a580770dca15e45688a89055227340de81e103be1d143a4804f014a1be437f84930e521e6c23f80bb083e03b476684ad1dcd453e0e681cf03a237d46eb914d809e02828a5c4cf0996452676b84dd1dc1451e06680cf0805451606080c3080514f629e86950d1e0e8c36d47ed8a5a052a384c7090fd9444620c83fe955b03c403847c58d661bbc387d0cd0d9d14f629e854f0dc61a7434783d90bd22afc8888abd0cf613ac2448ab315822aec77086b308ee1bbc556880d09fa1c3c55a87c50b2616d2888ceef0d3a1a5430c8ab92222182a8a1c69d0d2a09dc3055141a27a38ca29ed1370a7944fe1298d00a27b01fc0e5453d9dd23854558853d0a7e3bb476b82072277138c2d650d18d66434289cc3791d6544de1bd8eb287fb1a7434a860a87f70ff406983faa26b0c3433280d507fd44ce37183f506821e0633e868309b61992386c70d0f0144c635583b50db544be1e589cea25b1494895c7af0da61c2e3858802a2534464891d1231019449e03781a8a24b1acc378477990161de2890c6b12241448e38787f90da50e7e36486ab073e1b6a890c35106c9447e55083c51519447635586da8f8f1f1c2db46d98d561b6288dc6b30da508be1178030a2331afc378477d901e1df23e3c7ad10161f1a88bc15706e51fd63fa868c8e831c2c3a047078e0e1dfc1b947ab8f561ec640787b086630d1419880d8a22b055c2a451138d3a1a4486c51118c3209dc55c510f86060ad2886c5890c5e1104259510b8b6a14363fe87ff0f91141628280c50a19442635685e90dce14c2883c5110a45342e00b802d0895340e040822d060a0ad226ec08309ba10ac2484d018d620e9c1b14cff99fe340430a861b1a0d340668586171a0933fe6818d010c3233fa882c32122071d74880c8070edd43fe0308464a1fb1e4487dc7e50e7508c606580d1006108be11782310d5143e627380d8a1ef161425c46df8d8e1b7a87ac4c109e543ce0168427085205341af86a8a1e3161425e46e18d561b82877c78b21db201c3d150eb89b2142c06085a8a1d336b42bc8db2a1cf1ac412985f08913020c21284888b4f135c030842308cd168e2d380d50b45439626b850aa1c7016c26b8466a1c3016c07c80708913128426a8488a1bf135c23250dd84ba092c01850db8d72158c36950d98b1a1ba286bc6d10bbe43563fd87d190161f42869c5c90d19434636890cf8dde43363fc90cb901e203269ac6b70ab61b4a0e2c1130389345e8658d170aa634d2865c5570aba344a864c6b90da542be28d851d006118fe31e863f0175429e18b8674a0cf42bc85385ff20cd431e119830304f543162c885150af9430e5c385571715) (ReplayFast.packedGroup 6 0xa1c6ce51b980fa07340e780a1009e377a138c34d061201f48d98ad305e601e4101820703ce09c471d8e011d42134c8db8da3050e3a4a8dbc03901ca05ec8c5c06722ab02ec139d1550e2109c61a6830900fa46cc1388ad3044e0bcc03c81ff040e079c06a86e305ba017c34e8695057e09cc8c5837907f609ec202831d0c121dbc26e86f50ece0abc30f9190a317462c139c07d01d603bc1398e47230239128dac54302c1462e179807923161dbc37a872723633abc26980baa3170bcc03e83210cda3ab413991811d552b4e0ff820703ce39f470e8e8d1c720bb403b84d301d602ec39386f50ede39fc176837907f610141928ad18cd63a3a3a4c7e50e9109ce1798079099a187c56882af0ed21be439480bb01d6385c2bc8e4a84e300ac8b5802f00321b8c184807d23660b741a6827104e60fec8a28403080a028406a81e7040e080c0e6849108320a1c33e8ad3231638046fd8df71c16384415f861f0af22b428c5d1910c3e462c5748ae50c822b7a8c5c61f099a462c15f8e191cc2398c2bc866b1ab5462e71d8e1f1b463a840bd80e523152b4e5698dfea3430304888519185e601e474d8e5d1c8a3b7415f80eb09a6456a569ce391cfa38747468e8701d60bb403b810309a615e48c8434d8dc60d348d0807d15a6026c18491b105ba46ce11982baa363026c8d38eb2a35f089c03c84ad09463b347708045083e00428d6c5f308c1469e207916986f20fea04dd169013545fe1b684052351026e5698e651cf608948d0807d01360d348d38ea505fe0b3c748807905de46b48bf840307fe0db420782670ec21fdc564872b01b212fc05d517f869a46841678e9105de01e41038eed229602ec39586fd0ec245841b6917ea35b0d348d38ea51c9e03946db91ab040646b48bfd17f07f546b63508695051e0e328d5c2ff06660ffa8d3cad31cca39ec11291a100fa0d3415e86e306220b7418282bb005645ac7198077234e44e40758e4ea34f0c148d0807d0576008404d84bf229603641038eeca2730ba405d915b0e56101437e83fb0ec20db41334ad3a3420d3415e82d105aa3a44752807905ce2b4c0f382071dda393c8a580eb01761cac37e8761227239ec8ad916122cf10141b683faa2732b4c0f391a1069a0b44748807905aa3a9417382071dda452c72780eb01761c9c37a876f057a0c74202913907f52b4e8d0834d05aa2b4c8a8c3092283100c1ff837908312b4e72791a1069a0b5475291ab1b6e039c1688e911cf608a48a081cd229e38cc028809b00fa028c1738079057a459c56983fb080a0c748a9876f1dce1bd425684a30de61d9c7668ee1055a00ec20f81af002145067279141235636da8a0d1a1069a469c1848e7b019e0b547528ad307f610148a04ad3a3420d3416a8ea505a23a4411482e706da2b4c8a851ab851a3aca8d4c31d2206099a8d3d1a1069a0b548d2c40322da0ffa8d0d1a1018e46928d0cdd7069a0ce472780df00ea1b8c8d08e9105c24694103820303fe3bb470a8e3303a246a40bd91a6a353452c8b3917d01760bbc13e8e7aa34b0d3419c82ff2349469e1458db6a34b45fc1ff51a390121d128d0cdd7069a0ce472780df22ce0bfc03a82bd059a0aec732802b005e00fc8b58e3303a2023c38d86f50e8646841ff80d5040e080c2488eed1c2a3b840818579037946861a6917f06731b8c16f82e301020c148ce409b869a1b8c05e80c101860ffc19c809b05be467e171919d845a0aea04dc34d0182030c1ff83391d4a10148a280c5017a0af404d80f5091a3b9c72784191dc2459c1bc807b1cf60ba48a9519b8926137425384a31dae3b34773841d232a3bb48ccc4df0b59465e403878aa32b130c0fa80bb0e4e1cac37a86fd0f461e3c277859108b1464e4048728a32306f43a2918f8df2463639480ba869b0d34759518b820601e48be80bb05420a8c61c81bb182e1d0c2c986f50e9a086a8bec10322f920ee372807d00fe078441d82a5105946261ff80d9080a12fc10c9175817645543a6514f80fe071a8a3d14f03a201f46eb4ad587f6100c17f841895931a8434a805d00be0e348a3434d95963a441a6801d003e016c05f80cd019e44f46db83ff1c66103c727914f22ea3a921a6cacb1d22393c1a68ea5081e0fec1b6837b06f2385473d822905de0a2414782671cca36dc3ae803901ca05ec37a871100cd0d365658e91069a0afc73282c31bae014403e82e715aa393c8b3828d1b6e45d40e680a1018245140e3836d06f60de47198e151cf6040c1148ac8a2eb03ac8b382e700f245d4103820303fe3bb470a8e332296461e0bd9183820602ec8bec7270e521cac37a86f90dfa1d343a28739043606f42c8815ca2eb100c1ff837b080a38540bd9136a2d707fc89e4ad5869a2b2c74880c30192034c17f8ea5057e0b0c7328dd700a202840e68ad507f610147279141051a36da8a0d13702e606040bd8df51c2a04140b4513781d6459c10c875121a71bf438a806c95ab2b2c748834d05fe3a9415f8e65061239ec11482e506da0dec70a828d1b6e393c569c2670eba1bd438880e722ce2b240bd800300cd2b260bd815b139b099c4abc73b0e671f943b146ff82b6019c39b88070e2114f63a788090e650d361a686ff0a7a0fec89b834d15aa1bfc29e83ff06120fec8b48acb1d221a8434a83d91c2a0e348a083a30742)) (q (ReplayFast.packedGroup 6 0x9c434a869d0c26080c8b2834d01560bb437286e30672078491b9239058603845678a8f15be486491a89d10556035c33f81b310a6386c70b8ad7041644e291cc0791b8636f46df8ad501d607a48b8485390a62b3c5478adf246a274430f84fd036612347145237897e131c26984d1243e373c7688ed30106123416185a909fa48d656f8ae3244718ec569521985da2b3c5478adf15c618ec8af521784e20d3405582ed2446485c7338e851b421344073921924423712919c1e903a202ec04892318e4e201c38d5219a4464862917c0530149485e0408305056e485c19c52238406488c18283ff08060dec20c522384e21a5434e8613040645941a680ab0dc6387491180f9244e2b4433e8a54a45b01f402380a0a45718ec52b5229986618ec6174a559aae30c40d98a54a44f0174372922500e206340ef52258dca011c02481e2a4470d3413886950d3a184c05586e30cfe3a243368cdaa44300d4381806b04d21c4400786f50f16116a8c0c4d52301487e26684d11d9d1c163ca80bb0e0a1cc2381c75d0eca1bd438187110f26471290cc271242e01f434a869d0c26080c8b2834d01560bb47338e851b421344073921901ea487c06b91811d0e108422d878b0f261bd438187110eca01ac0028268a43f080c8b28e1d237e017420180d906da13641368e8d0ec207d490ec6fd24371cac05d52198dc619fc90a521780fa080c18282b708060b441bd8290a42b450417691bf1c3a3a147448da109a219b46ab8c31036e484e05d87270e561bd437e87110f1e47168e2806aa42302ec22d872b241f1fdc3c7520d860a39fa8afc20322ca0ffc201840506da0c943b786f50e4e1d7405d826d22bd482e16882b6a40f1d943e18792a3ff35fc61882a506413ac603c82ed1d62131c3368d7f1aae30c415283210ede1bd4393875d01762b548afc1b71c353ac673a8ed115aa13443b287030f26116c21091991db135d61348ae184460aea56ac22904d102ae138834d1cd23ac48af80ab01b635d410191ff1cfa481c5708ad51d3a470e0768e3a95ab011c114820322ca387c03e82f715aa1d7c37c91c31d42482626c85ac95ab080c17b91f306da2b528e1c07d23e21da43cb91c323023a6c30f8579055e120c15e84930149460603e91809aeb457c6ba92079b4647ee0728e3a9aeb09c41a68eb123f647fc8af80db1d262b860238e691cfa08a403e91f105ee1b8c34e86950d1e0a3433e860b1d4639542f582dd0bee029413487610dfa1f8c6ba8e9d0cd22b843299205854a30c26bac4ad09463a5c74d85db0c3e35d28fdce0122be036c0558eb1069a47c41388e6905ee1a7434a80d301aa081c0ff8ea11c3e38ec08180ed01ca3a746d19203051a182c75185f723f5480e3508695071a480620c83faa3f7011c03e86e31caa0894134875f0eca1be438186f70f2647ec017841b0576004416e8045014a12b474b51fb8922438c74d8e9923eb10842a18460a2bf3ac403e834d23e209c473482f722be034c0f381ff1c3e01dc05d872b0dfa1d8475185f704d2088c11482bb1cf9457e758807d04e239a41a691fb22be47d28ffc305234947f62ff845aa3f701dc03c8e1f1cfa47e689e830523ef00ac15d51f5a3e20bdc05d872b0dfa1d848f9836d08060c1473e822923ed47ce1339161044639f418282baa2bf01f48af4eb1869a47c41388e6905ee0ce46e38acb00ea39f475891f323f247d405d84030192457e71d81e903d6387c8af8e00a3f308a417b872b0dfa1d848fbc2690bee3a8a8f9d1f31b8d3ac61388e6906722b2c73e82291b8e0d348f882f706da099c3b086fd0e563ac48fac07503ce47d2758ce6906722b2c73e822905ee0db413387610dfa1cac6e3807523e23ac48fac0bb23e7037c71d51f1899a13448f7ce9b09ba3a628f6c0d9004a05aa8e1c4d309aa135c74d8e992323187c210857909093ac675891651c3e07a471d4eb19c0207ac71d4271861209c40f391a495db19b43358ee495a72b845768ae484e30d3456982711d61214e42d88550c8e214a576c64715d93ac6184919108320ffc1038e9305e601e46e482c301c23abc26980bb0e4e1bd43b783210cd63ac28c8c2f300f20c2413f8379050e0fec2018405040e080c8c891ed238636fc6dd8dc1236e364a8f6ce3b1caa368c8db8e00a38701e416180e12385464626684d309a246448f5c4dd1da52b4e138833915960c241a68e7f06f22b4c20151e98e72056a8f3c0fd020645ac70e51e59c4e137471451e380ce000c0ad51cba39602ea8e6d1cd098e36ba8f0c61f1d55477e047831d0e3a473e4048770a363020c26a80d884e309c413f8271061201f48d9834d239e079c103820303fe10641fd836d0502380c8d88e92a3bb475c05d51b1a37e46c28e9d1d30175476e3fb873898f7321463f864718f547662a18e02a3af1ce48eac7f70e5546c66d282ed01ce38f471091b102f6040c8e9c72d23a343ec0ad51cf861244428e6c2ed228236bc05d866d23971cbc19191c98e061dda8e3c1f103ea38428e2c00708b5470e176915aa383187c70551bf80ee01e470e514181de039c6d74271861209c48a051bd9c3a07c46ff51bb9cae0afc73f51838f2e1202138c6e3061201f48d982dd069a03040f38207040607fc569807905e609c472a8dfb1c3238d473080eb09a646e48c1817b1cae) (q (ReplayFast.packedGroup 6 0x38e4016841b09a217fc07581eb22d62ee44db815708c21e3c8df921ca4971374041840301aa081c248802f057635067428e8d0bfe150c6a052479d0e39cc0408305056e0aec15e802b0446480c722916b073603ac0f58e29080601dc103913909a63b728a2c0790482025c0558271069a1b8c34e86950cfa182c926924b2492491c0f58edf01d6451426e84d11da9128e04184dd091a373c2518ed0a49b39cc73c84dd0cd639c42fa8d7e9a0b03ac0738d9a848302ac138834d0482341430f924d01d6491a926c34d1a0a187c9268241099a01ec0558271228a07ac923525598f231ec3208c82a4a70ecc1d083faa48f1b8c34e86950cfa182c9248e4ca28b08a416091389a0b49349238241069a133403d80ab05da341456591451c7207ac05d872b0dfa1d849288da1051a3a3c72985f7044a09a2928c1eb01761cac37e87610e4e1bd4388817b00ce001474785f704d1451656591449a0b4934923834d099a01ec05582ed0dc60af468282dd051a3a3c6d0866b01ce45640f58e389a0b0ce403e82bd249a09041a684cd00f602ac13886e30d3a1a5418282bb0056088c8b5924f227203ac70b867d0c16393433585f71aae29546bf8477013e3412927c1eb03e2385a926c241069a133403d8097015609c49268dff01020c1415b82bb057a00ac1118df922d603ac6fb81e92271493630f924aa39f473c190524b8dc61a7434a867d0c16384c924c66b0bee35fa923c271012e480a921c2bf1b812efe5e08bbf0c822ee2120c271048239aa91dc03700cd09061388e37069a09c405580970482399c30f8dfd099a01ec17686e301d607ac05d87270dea1dbc33e8e790cd6456419282bf080a39441fd828d0742367c0bd89ba848337f4266807b05da020418282b705760af4015916b1c3607c471b80eb22b219ac73c409784e2090404b43199ce617fc7674097812e09c418c923b248639ca922c8090e3945668ac8320a48709c41a684dd0f9d490607780e1247f39d48c08dc2a47b460433f523b869a025c18c85f72476137476f523b869a46162ff85f71da917f61b69160863f386c71485ff09ba389a18cc20322ca025c138834d0632386c2fb8e3086330d3418c8203012e02ac138831f22ca46fc30f85fd1cee44ec3e7ce710bea39e22fec4cd0be6017417686e303ea15e46ae86411ab619fc2fe8e7109ae11aa2fec421090a1e5c37c8729017617ee0758e36863f0d3418c820322ca46fc04b80ab05820c7a2bdd0cb0f9d0f0e768913b1dc50c7e2fb85fb0bfa08a430f82ed0dc60abc3b387690dea1be43b7875f22c20db41fd8405063e19045748d5d18720b74127857b078608ec6be85df0d1a46143e75237877e305a18cc20322ca46fc04b834d01560bb41388e671c3a17fc74284dd227645147438e8d099a07d42bc80bb0e4e1ca439586f50df21bf43b787450f2e1d8418c923704ce0db41fd8405064a48e632086391ab948de15e85ff1d0a137474384cd0dc6002c0078225037a121423f8e53039a18e4323808d1abe24546e2867f243303d44e8c05101410c6626682ed01761ca437c87970e4e1bd43b791390642003c31c8484812f080c8b2834d01560bb4138809709ba44ec18c82411cce3a3470e8e8709a601ec8a2820322763a340fa89d10176456c39584050dfa0fec3b0836d04d945160758e3893a3080c89d8e8d0af207d403d9165057a274405d80db01ce03846d08dc515c7489c91649d1857a01ec394872b0df21bf43a287970ec209b4134836d0016003c8a28403037a11fc06481cd092602340538dc48483080c0408305056e0aec201824106f60a4a18cc203012e44ec8b2834d01560bb4138831913a2187c90b8e1b15c639da90bc07904522b54902c2af0ebe4756404876895c70d3413880ab012e080c18c89d10c3e1a7434a85790c1635524e8c079040644ec26e91651c5239cc76e81f50452134c4e84ad7808e01c218cc079227613748b282ed057a0afc1618ad70cda19ac18c8ae31c5239cc76e81f515aa134c8b85183a3aa1d82571c4cd0c3e2b8c03c91830dfa1d8456a8e78a3071cac05d81f503de385a571c0791baa398473b8ee300fa014407a80a515aa124c256875f1d961be420f918295af44ec8b282ed15ae133430f86530fc61bf43b08ae323ff2b5473b4ae38dc619f46ad8ad50af2386a56bc079227613748b282ed1c5239cc76e8ad509a607d43b086fd0e5602ec0778ed909ba459471482ed09ae16b476e84d303ea214c05d40978156485c1608096841748146bf40978416485c03c82710d2a1a74309820322ca0d3405582ed0dc6025c70d822915aa1d743af86f50df21dbc3b482af0c3e38a48c0867f1c5603bc33691fe812f1b8c90b8ad7041601e413886950d3a184c1a680ab15c619fc91b921915da025a8afc63b1ab1025e03e820322ca0bb452a8d7f1aae30c46c38097244e027c3269141091a035c8af521980f23b6490f8e7301de19b411491391aae06dc6184ae3a42e082c13886950d3a184c1019165069a02ac17680f52302486491b923914aa489c57152398cd63b7a91bc61f077e30ba90cc6e30cf92b8e7398dad15aa039c8824ad78416485c03c82710d2a1a74309820322ca02ac1a686e3159e2a3c56f8ae3246a0aac30f864d0cfe46047398e29036e274689c885381d63912105d21700f2) (ReplayFast.packedGroup 6 0xc4c15e928522ca229c7028e8125220afc1618e6d1cb2372c114828d03b60acc6d38de90ed649f40bb92a58fee1c5403352a3a2ca30e4350869508260e2c5ea92a196ca4a2e1f18ea6a4ff388470f83c92532388c4548c39057a49fc06180d301ae4a2c70c82bf059638746de82b9060e006471980a50dd638bc2d492a1186a0c5c20b8bd4a5431b8c27e867ea5170f2494c8e231c3e49fc45482bd04fe0a346cc80e72516386c06b8e231c3e0bac4538c391c3a0c3c114929f85661dac3b487f710121d843b8916115aa0f8c2f9929d864a199c32d527f85d60f2445388a918720af415b8e1d057e49fc70c8d9904fe039c70d8e3104520acc3b587690fee20243b0877122c22b541f185f30bee0c94719929b8cce197294cc2bd159649ec8998e1d1c42494c92e927f12e6385c94bcdf702f63662899d27b03fe44cc4298e92a52b1af42ca86f0a5273a9c948c27f0506396415f8e94a51f128c75c528d9d721334761528580fe4a12945c22d05714a2693d928783fe100a942c2b9056e00ac069913ca507088c15c5281807601aa731c23d0c36398a93fc28f051a387c15f8e18a2cb07f48b241db80fe076a93ec07f006a00dc6e58de903b7041c0ed81c8a4f70c3493cc2ff012d49de320834ca26707fc8b286a10d2a0c4404b830d10a6100c1ff9133071949d60bd81771bb92036407880d224949ce70e861f1c5149c68748d98a40313b423b8ed8a2231a0c3304ad795ae0c449008ad724d20c4404b830d0d421a541c68203222149be34e869524db183c332526b85ce0ba473352698622025c20c9260a26709dc899865ca36b3a3474291e703f246d2931c421002149861fd827722692b5e56583110dc62b5c04b830d24ba214c06a81e703fe081c3328661237e199c34184eb24c20a1c13b86071a0a0fec20283270ee61fdc38a92691bfe37e470882e724c64562934cd0524ca38e47258e4305ce133c8ac5265a4ce0b9c8ac926324ca36ca933cda124cb05ec0365263899e132c6d592491d9d498634e86951cce38dc73b860f05ce03ac26e9159099639ca120c4cf0996090292ec20306f6100a92cc10722d5453606080c72299495e92b92591b72073c6de525983ae07446ed52579bba385c0ea8dbe95af494c56b513981d636fa56bd25d00b6496492b830d1596214c89c80c101c203ac56b8dbea4bf377c0ba8dfaa4bb496492b8acb1a0a44e618682e904c21a7434a885301aa081c33286610cce07fc30791bf08a644e48ac924109963a32927c05d0406493a92dc65d0cca199c25f91caa2730c341748229227212fc33286610be6199c8828ad4a4b3495c18681e710a5495e1888096a4a339140f58e0aa49f0dec0b4524da49e37dc0f48df8a487079c71c81e903d638748b28dfea3a34744921524b82b6040c07f8ddaa4871cb43b180bb0ca209ba569cad324863712924c4dd0946382401a924782f6019a920ce8709ba3a1291ac081060a0adc15d82bd044644e28fcc48d0946124c8dec0350121451611485ff04dd45068b0826d0bfe3a1276ac0bb1aff460c8b04d779bfe378c6d08d4182ee056a569c2cb0586394a4dcc751136f1fdc38a492780e601dc03c8e1b1cce07fc8fc49238c3e39ca37ac4cd09a2090673984dd1ce1082e05d91d702c102ae07e81031245025e138834d0d3a1a54055809704821bd47398dfd248213743098e7124063504733820b1c6d1bf62a185ad1ced082e03c84d105da1b8c0f5867d1cf219ac2fa820b22b11bd604b82710dea480a37cc0ef01751bd637c8241012e0d3405582710dc61a7434a92530dea0a3433e860b0dfa382c6d68edf0cd617dc4dc817b1c891bf614684dd230a1bf491a8339049a46045768c31078e2d3a37ec4dd230a350437e82ed124e19ac91482a51d1d249e6c38927041619346d08dff24a238e237ac6f9048202ac138834d0dc61a7434a867d0c161bd472e8e631a8219ac2fb82dd1ca6082c91a46f58d3a1a3c37185eb052a494c4db86f51a820b74569866b0c723a3c15f923495a7020c56982bf05963a146e28e8f0bfe03c40238d77014a176c2538e829a83020c18282bb005e124406a885387fe1f8e1cd84028deb089417683191dbe1f8c134866b0eba1bd43b78853064126de02d84dd1dbe1f8c3358ad3067203c456b47e3857a0afc5658e868dfb039c07091412302364a37cc2710156090434a834d0d3a1f8c26e86130df21bf2491d16b1c351bf6371867d24991be613886950d3a0d340558241136e0fec1b680970dfa1f8c26e861300f20bb411491610ebe1be43b482af0dc619f492a9249062e3b542ff8d7e8fc71b8c34e86951ce619f430592491dbd1bf61a691450dfa3a1c7398081060a0adc15d83ff057a088c72281e7040e07fc0758edd1c52134c03b91388dfb0fec1b6834d05da1a7434a808309ba184c6a080d7060a12447338e85005a13442ff916b18f2248c13691bd0ec21bf439587e301760c6c3294d4189ba020c1ff80d5040e124401782bb1a82399a8a2ce0b1bfe020c18282bb07fe00bc06a8490936f090404b8271228a26dc7058dff0106492a4dbd1450482025c0558271069a1a7434a92470106137430989b71cce492e18282bb005e480c248839b241b035420149b78d421a544db838d241a492a4dbc4dd01060bb4929839b2496035c18284911d0a)))) (q (q (ReplayFast.packedGroup 6 0x1d42882d13d020e459493a8dd9220306046fc47258f521e1c39249d180fa03cc16a89d0860708cc18182ba9cc71db40088e498f861c02707d16501aa08043308d8d9c221bac70a427384e601a26c1c017008e35f60f281c89a0345d410e4c798fca1cb2574cae91bf2061c6cb4ae982fe05f46cd4ae59c1e39240bd8db095bf063c20a4adb8cee198242ac6370c251c2e38587ae8a1b14342db47fd881e0fea3dcc6b30da11eb640587b88ca31ffc3fe43398e5e02ea18ace2322ca3812189d1651c4108f640587ac838f08f4189833910aa19448b283151d2a381471f80eb03d6071c06980d504023afc56d8e81057646cc0178e6d09220ba475c807b099645643338661137b26f47614adb81d601e41738adb1d86198433286670be6456490b84cf1cda181c75b4adb89a62b6a0e3d165062a381471f81eb1d2a215437281cb038e00ac00f802d020e07945728e8115be2ba47618adb097e133463ac4911d712b6e173807901d62b6a574ce3f1c0a1b9457384db09ce139475d8ebf0b7e3adc2d985431a652b9e37180d90cc203d43414adf9d2a3a04173807901d6215406b84911d722b7c1858e6d242e08a42f982af0cb61da433391ce95bf3a5474082e700f203ac56f8ec295cb459470281eb01d64a1415d809f01ae0b94183848d1d863ae403d8adf899a2b6e8ac89bd8cd63b024acc27f1d4d22f615d8e80862b459418a88bd10aa1a8434a86e307220e2c13a91b304fe0e6c16e89bc862b215435086950dc610144de88a707220e2c13a91b30629194619c8e230ca22564453c4051a02229c61c4a7b8ece440418e495986260ce47118651117b105c4dd46518ca2034c1898e1f0672388c175823d0d421a541b682751c360e241cd8959060e38cc70b81ed081603ac45e8c8322b61bac2688e2f2276389a4deca9115d20f7c55249599c3a46fc114920522c1194619c8313047a25643288e1a92b3388c42a91b312b226f45488ae907be2a941cd8412937b1b8c4de49599c461b8c4ac89bd85ba09fc71049bb9a022f524acce6315211946189833904c2105c32848558dc6020403e82df10a919463288e1690a745841338ae11c39194642983391c360c4c70f8e2305d608f40f6840b01d62f5445e8c6719060c748ad83e90ee612fc2cc87f71c5e1d8489d826d24de194471948539c2e079c1898e1f0672388c175823d0d421a5420580eb17aa22f46338c831a02456c1c88599040a38ba19cc313047a49ec04b91331c3e0ce470d82e910a60fec1ff913506da03542f986611c2e09b433380eb2209214e189823d2266387c19c8097080a106470d82e924f6214c06a81e7040e385c9378e2f01d61374714807b0996456a19ccad7067201f493d86e3236649a418ac27f05b90c4e11e86a10d2a0c4c93d831512b2459494481ff10a60ffc1c68333068209dc572865d24ee2b7a4acc23d062625641fd89b1881e38824acc23d062a0c4c93d868f0d2a2564199840f06822b2c5728e1d136209dc36d8e3115be186457349b19c360bbc90b85f30c82197404d4959847a0c4c70b927b0d1e1a8434e86950dc60ffc1018df714f60e349298289051e0e8c6cc8e310bd605ec4d88959137a0cdc30d89ba94f749ec1ff82071c5e080c6fb81e7018e385c13e828524c246cc70c8d99069a38748df84d305e646da18ac31324f61a3c350869d0d2a1b8c5748337066636341fd83ff03fe080c63a8c7907190c4e189868f0d421a7434a86e3062a388c53d83370666340456d83df1b1a31d41c48c7984fa09dc71885eb1b0618546be4c758d1e1a743718289074638c42f58d8f0c3635f256dc313062a388c53d83331a020ca419b86a10d2a2b6c13b838918ea38c256dc65d24aa38ca53dc3151c460c4c34786a10d3a1a543718ae907be0fa45528a7b06820e6c572838904fa09dc71885eb15be185456d431586261a8434a9165062a0a0c1c88c791a020ccc731cae907d229ea680cd0107b60fa46414d0197820f7c5be4c79862a0c4c76083c518eb1a7434782890dc617ac68082830d2a2a9463a8337065231fc30a8c3718f1340619983b506822b9456d861b15cd0c568b283130d421a541c5831506662ba46808a7a862b1a8434a838b06260c545be8c831a030fa475343158d421a541c583131d4e0f7c1ed8bc086271a8434a8c3915220cdc1998329186a2f54189831522ca34041c592a09a0330d461c868f0d421a7434a86e305060a241c885eb16ca309c1f18ec10c2a30bc61bc60b0c1e1394330431598721a3c34e86e31c460f8c5b28e2105120e8c71885eb186e186c613431387fe07fc18a423d8d421a541e48c39062608f493d8d0122ca4a240ff885307fe0e341a08277186a30bc32e92769a0308f418983c9062b388470b927b24a60a3c92e929712e508f618983c918721a3c350869d0dc60c547118e21051238642f58c27047a2c44680839517aa229e1f18b648f0309f41c4431598721a8434a9165062a0e2c5b2841525162f5218ac68f0d3a1b8c14485eb184e0f3c5ea83b5074e0d0461b8b111cc630d2189c3c918721a3c350869d0d2a1b8c94c927f22ca4a8c1898e95082e2f541f18b6507220e5413f8b111caa17ac11e8c2686274a8c1898bd5074e0f4c5884313a546459461c86a10d2a1b8c18b8c3506260f8c5b2839104ee09d43c04313862a) (q (ReplayFast.packedGroup 6 0x1b8c333867d0c0e3a1474c8e431d6e0bc40738d7d88160c924b5c3f1035a071c06a80d3018e018c34e86950dc6137424684910c12124c016866103921a0c4b581cd2302150c6e7807501ba46f24b5c6e30d061a3c34a86db1afa459406a80c70dca1a7424684912302128427e802d05be17a40e4825f03ca04cc2ba8ae512d625541528e7ea35b0db41f880d501a6033406391c5235a4b9c115827f04f63aac2f984dd09223aa4975c41b08b54b9e06a80c71cba137424892e71cb54ba694c8e7f04fe394a8d6c3f103fe0db48e291ad2532035406392e91d0e49049738490a35b035406980cd018e3ae426e84911d6e00bc20d8543235a09ea974c079238a0fc40f380d5018e0bc48db8e4509ba124472192e78836150c22c51c5a5320fc40d681c703fe079c03d91c50c3e3a0471c82f91cfe09fc972d1b71ca547161b683f1238a4b3c2f991f525c6181c72d827f1d514b8e732827f1d654b3e06a80d3019a09ec332822b1cc9471603d929907e207fc0f380d501a64b3c332807b253217cc8fa86071d6e390c8e28e84a59f3b0c7278e91238b0bc48db43f1816606b40e3820103fe45940f38dfd1bf23814708929901ca4b2c6ff807905e202ec393872b100e1fdc388878f07e20db48e28e0b0c3e21e470a51c581aa034c06680c709ba1244704802f083609ec2f9845a87e345941008e11259607fc70280b31bfa4a646ff82f11bf203940f3807901761cb43f287850e561fdc3c78727100e1c4443c8e150dd60fc42058e030506380243cc0d501a6199430385f3238a382238bc5b309e902ce10081ff22ca079c06980b30e2e37e47028e1101ca0bd49658879259e02ec39587f70ec2223606980c722c2099c5708dfe90f345940ff87171c0a0bd46fc80e501661a8434a8261072206b40e384171c02102c43c8e0e8e2f018c446871722eb03946828e3a8e2f02cc100916503ce0354063871705ea4b6c880817b1bba392c0ed81071b7e072403a81cd25c21d943e19174a5c3034c063916104ce4b7e5708e38a5b7478c3e1876504ce002c00286fe911b02cc10081e701a6031c38b82f525b62234725817b23c61f0c3b2916104ce4b765708e8ca3c71c6439e91e2a5b71c5c17a80b303ce034c07280dd1b7e076c1678ddd1c7205dc07f916112ae056a446c71705ea02cc0f380d501a622343f2872d0ec6099c13680090be602ec33292d189a6452a446c71705ea02cc8b281ff0d421a541308391035a071c0f380d501a64b4496992db111a4b7419b86611786393c31c863f2307460c13652dd96d64a1453e82a51c714b6e059916503fe1a8434a82610722080406a80d30dca1bac2c98e4f0cc219dc2df8b8aa5a31d4c39d8717016645940ff86a10d2a09841c880d501a62ed496c86eb16ea22441a086611c9d1c5e059916503fe1a8434a8261072208040f380c724fa38fc75f80e502f6019c38887150e2e201c3fb87e50e6e1d44969815b02be2ed407e859525a14b665da83df16b94b5e72284dd1c854b4e3a9873b03ce031c0bd815b02be03f42c892d18392073410d52c99c720b3471a489183ce031c0bd815b043203f496440b3816606b40e381ff22ca37e470280e505ea4b4420b92c30816383c44883e91181383e8b28df903fe381420582011c224b2c0f380d30176456c39382bd100e4a143b78dff064a0a943338e0f17b54b468b282011c224b2c0ff8e0505ea37e407281ad038e079c06a80d3018e4b3c05d8727100e1c6c9688dbb006a4b4c8808dd9020e07240e68091011e124c15e848d250a382c6ff84970c3e4b567068adb1c294b4e8b292d11b7600d41008e11259607fc70282f51bf203940f380d3259e462a968d1650402384496581ff1c0a0bd46fc80e503ce034c96780bb0e4e201c38881db1bb200dc0c08066a59f01e403a8dff259b0b3c6dd52cb8996133c70584dd1c1102ce0ff80d3018e0dbc93e8e3f01ca05ec03387110e26201c40487270e6e1c7496280b305d20bbc74a8e81250a0b3c15d82bd1b9600ac04792c9839a0722962c1ff1c7e05ec07282011d7e079c9628de901fe05742a18eb709ba3ae403d92c7899602ea962c1ff1c7e03941008ebf03ce035406381db020e372c0e48075039a02ec26584c5099e47e475c52c39d2a0dbc70052c185fe4a1a8edc10303e201e41e0836f03764a248ed8746a57f229c5ea5193802202ec8c986f68edb1f0c3b652bd9caa39f4040919ca5770dec3fe52b98602199295ad2b51c650b3611682cca56f0174102816aa56b0f0474852b389223a6a958c2fb1ccd4abe082924ea55b1cc422f87958f0e1e52167c07d059e0ada955d231017543b605d84f521da1c9a954c3010cf54a9e0728e36a547040407f8e1b22ca37f2925d24b02b601fc07e81c8a54339f41e08e94a53302041815297839a07444e88dc8859b020416682b8a20305dc8804ae993720862572cae915c930de34e8695186d4a461e081baa51703749454ddf81ca037471d8e3513a236fa6dcc035006e377c6dc89d11bc94a2e0478069136e1c7a944c10302b549fe1e082aca4ef14542c8857ea4d307fc930c2ff07fd481603c82ac96230f341e28b10a39f44f408381e49afb01fc372801700aa01446be51b3a2ca1a8434a81a124b20e2a8bac72f0e4602ec26284cb099e47e4722513381ca07ac10c815b23b6) (ReplayFast.packedGroup 6 0x455403652658166388c081807702f6039406a80cd018e01a438888070de6004420d84911d7210842328eb6843702cc711810300ee0544104817b01ca0354063926500d21c4440386f30022106c24885a31d7216bc10d52658182031c01980350076372c8f48eb4843702cc711807701ca079c03487110e2a201c3fb86f30ea2004410d841f24ca3ad245ec0d3018e088c11488bca54716e42d152658182031c0e781d11bd2372c02791e9895a028a8eec17b01ca079c0e691e904361d443fb871523b9491e2118464a3d302cc1b683fb02a20fc410451dd82f6039403651758e8a20243a7910184360fc62d785a284d7101405a836d07f639b41ed83e317e102d60bd80e502a202cc0f380b502b2386c03b92890e6e1cec40387e50e221cb413580bb07e23944479c03900cd0fc607280c1018e019c01980351b8627440508e6905a249aa1eec03511e509ae06a80d30d421a7434a86f5048239ec73b8665040e0e4473692d9114e11ec73984dd0c1d05660bd80e50166079c69c81591c3e09ac70c82cd07ba3872135c17b01ca02cc0f380d501a6089496d91e305ee1f0c719876504d505660f38d3902b205ec07292890e6e201c38883f11b8e00d40334d3982f6039417492da87e305ec0f392890e761f943b18737100e1c4407280d501a60fc496d806705ee001401c86ff04d709ac4b5c5f30cc923ce0e8808e8dff3a441668e6487e305ec0f380e507bb0bbc96d415f8cca3a9205ac0b50dca02cc0f0815982f6079c0ac92890e6e201c388873b0fca1d8c0bd80e503ce035406992db00ce0ba417782f7000a00e495e826b059e17cc3328e9082b305ec07280b303ce034c96d82e905de387c1678e1c816b1b9405981e1039a05ec072815103ce03540638e1b00ee040c94487370e761ce440387e50fee1c443968747037606f405a8e73091a129c4b58e6e816b01dc0f386a10d2a15e473b8207072239b445383dd08f602ea059c1e701aa034c06386a10d2a45940ff820101660fc405a815907224a9c7368e771c6e46b49238e67250a0aec15e802b005e072424881cd1ce601ec0af840b25b239a496982cf0fca370c390808e82bf05ec8d692a7043244cc3a992a30fca378439081db011e370a0acc3f1040207fc06a80d30dc64a640ac845d02be132c26984c5099e452c92086650cc2181c7218eb71da23b3c33b84a32302105c16f8e9908160b0c54c445d8dca01e403a807b1c72371474392412302150c2df8e890b6623ca0afc159253202d41f8820103fe079c0af8e811c7203940bd86ff01761cac22e87f7000647a237fd2991c72035406986e505f20bac7488e7d0cca198433b86070b7e3a2474285b30a8634e41f58c0888bb0fc494c8e3902f60394139415f87e207fc8b281e7018e11740af910102f638f471f88911bba0bc401a81070176072439381cd100e1c6c04782c324c9057e22e80b507e207fc0f3815f000649f40ad82f123b9057e22e80b507e2079c063815f039203f437f445d80c6039468280dd08ba38ea0afc06302be45d40ff815f25de079c8c552ef85e20b9c74a415f82b20fc40d681c7040207fc0f380d501a61b940af845d04e602ec17882f3055238fc76186650cc219dc30385bf1d763adc8e2c5b30a863022448cdbf03b6377222ec1ad038e035406980e501d2391c6df9181238a39120afc1cd035a071c0f380dd02be0a8c8c5415f81ba056405a83f103fe079c06a80cd011e1c7c38e87f710121ce4394815f0176150c17882f31d6e3b0c303846a82b34a6405a83f1040207fc0f38ebf1c963a34072807905e2056405d87270e56201c3fb874d0e7222442058eaf05063a820acd29904023a3403c83f11c9605ec06a80d3018e4bb476e84dd09223b4c0168425098613440e48ecb1dc63bb40e6803b230219846ea867725160b0c75040b587e202cc10081ff03ce035406980cd018e0db405a8e771d7e392c94c80e502f63a34757807905e209fc7308039044e46dc0338711100e1e2c37992ed1dba13742488ed3005e106c13d80110be6056422e52ed81aa034c26484cd1da63bb4962c6070cc90f8630f8edc816b0fc405981ff03ce035406980c7016a4a9c7368e3702f609048d692471cce4a1415d82bd005600bc0e48491039a39cc03d83e110121c740478dc3059e39a420582eb22b50f86394874f01760f8410c5247816646b412083f11c6e05ec0ff8e6d254e079c03c82f1231546b601a80371b86076c6f0496b807601a205ac3f101aa034c063929912d602d426584d3098a133c8a592410cca19843038ecf1c863b4424884a302f619dc01680351d32072416181cd251525ae1f881ff235a1e2c403871112d600e496292471c7d4b164b58039235a1e2c403871125320fc49628e39248f039492352e985f23a42962d1ad0f1e1fdc39581e700c601e417892ed017603946829265850638ea8e2c61f15b6393a4b5d1ad0f1e1fdc39581ff03ce25ac13f92e91cb238d403c82f1238925ae8d6878f0fee1cac94c81ff03ce39fc4b5807925da39624b5c1ff07e24a6473f91ad0f221f9439d878f0fee1cac3c588070e221c6c1b681ad038e08048b281e701aa034c06680630dc608ac13d827d12d63aac03d861f25c6198430386670d0613ac9768e3f258a3a5407282a324c94bb61788e3d238b039405d51bda532))) (q (ReplayFast.packedGroup 6 0x1c9c394880710121c6c3b483ed1bfe0f0430f82b28c8718fc0598df700ee37e40728e0503ce0c4420b89bb226e3854324917c8c7f034c063822304520aec6ff4065800208141038e05016637dc6fe8df901ca019403b82f50d421a541c881e701aa034c3b2875d0f86201c397876f0c864b0c20b83251376199c31f86611c29190e10280011bf203940598df700ee37f41038e0505ea079c3b287c30e5e02ec3b087f70f061dac39180d501a61a7434a83ed1bfe08a41e083ef0566193470a86650cc219dc3078e0d09ba130470543ed816608146fb80771bf2039406980c7056e0b3c15e83dd1b75019603b82f503ce035406980c7111a1d943ae87610f86201c3fb872f0ede1e0c05d83ed078237fc15d82b7005e0af4248831d1c16380426684c125a900060f380d30d421a540a880010c861fcc03283d905ea0dbc1c89203254e0374969873725c236fc3b082cf0fee38e43c183e6a5a70f640a880b304114a9e1ec8151016608240f3836f05ea480c39b92e10eca1d843e187f70e321e0c1f683c125924a8e01c806a96fb133426892d68e6f0dbc90183d9082e02d439b8b7ca4a70af415b4b7581aa034c33286610be6199c5ba826ca40702cc70b406580ca000471f51e98c3e3a028bec2f701ce02ec393872b100e1fdc3b78761064a09a433386390be6495289bc2e901aa034c33286610be6199c1348b75a2060c92032c0d30002377c72587f30c8602cc06a8e1700ca2dd417482ef05ee38ec71c8e4f15960cec3304b7581aa034c0638e3d081e38ec0738b751c9e199433085f30cce0c943b987f70ec209a456a92de9d2f0aec71c4b758c6e025a3f9c00101662dd46ef87f31c2d377e1038e3e8fe700045ba8e4b080a019471f473390161fcc34640658c86000406a80d307f60db403282e905de0bdc71d8e391c9e2b2c19b866080cb040c3998e450af2132c03b81e701aa033403192e10eca1f0c39787010e7a1d2c05d928902c206f468280650a8607347218ddf044a395e232841b00211cce0f380d501a6031c26e84911c8600bc2a182bb02c238e439d82ef0e6645825bac6430002054405986a10d2a0f641b7839125b2229c70b82090e6f0dbc17a815103ce018c39b8ae516ea4a2269cc2290782249e15e82ac8e6f01dc4938e430e6e4a8c7234b758e761f943b192e08e6f079c07484c30e6d249e03b81e709ba39142d1847b0b72391c074873781761cac3fb876125c1190e0008e368b634b6410dc3db07c6307205acb7518d60fa45e740ab8b2e2f32000c0b5043600042d880ab06da1ff473540ab8b6202d410d8001040e39dc12080ab124e02cc70d817b01ca079c06a80d3251244cc39b873b03a2201c3f28dc30e9a1cb4167821f0176399c2d982f31cea2b6c73d45b18436081c05a80011cee02ac0bd80e502a2079c901806d02b31c4438a88070fee1cdc3a8815d1cae087a000c20702f6039469c925302b21d443a987f70fca1c5439c87610e5a1dd4033817b03ce000c0ae817b01aa034c0668001257a3a841778ad50a8617cc2358e98800300d40028001006603940f380d501a60ba474b8325017609a40e686670c86198489b41599a72081c0bd80e503ce087c10c81cd02b21cdc39d88070fca1c443b7872d0ec6019c0198001000a00d401d8e971d4216cc2d84e9783ce035406080d3018e0ba418e8325017609a415e86670c8602843308dd68b6303040638dc71d2e47a474e415983ce03940bd8219039a087c929815906da0fec69c8419040e02cc2d8917d1c5b434c3b945b19c3238bc2d88e571c5a057407e80ff1bb64a5e02a8361033a0512929c15906da0fec69c841902f6039405981e701a6031c47987110e2a201c3fb87370ea21dcc10f821922fa387c174831d057a0afc15b8e1ca2fb073410381e70206073c0e8815d1cae3a846ea8df305d20c748aac2bd2299395e2c8859524a626aa69cc15906da081c0bd80e50166079c06a80cd0ffa38847578077020634e472b8039044a23cc38888070de61cdc008815d0836150c2328ea89a7302cc710807702f603940f380d5018e0b3494b8e7f043245f4177875301761f9426284cb099e1c848fc8eaa843702d40bd80e50166079c10d91551a724a9c7118e9502064a248998737039a07444038dcb0e2201a44e880391cb14a9e0f3821b22aa05ec07282f525b5455610d81510166082405a817b01ca079c0698e1b1cda040c944915522661ce46e181cd039e1fdc6f08783229a4a9c73382f107cf0f041f6421b82a202cc10480b50436386c73681d307cd4a9e15e82cf05a239a472882eb00720c7403391dd936e1dca1f3d1551b8602cc70d80b502f603940f380d3018e0864135875307ce0f043f28e670eea0adc16782bd063a39a28aac0b31c3601dc05a817b01ca079c06980c703a20864135875307821f947338721056e0af401a808e84d7040c03b91750375086e0bd80e503ce0dbc753821b039a477410c84170ea21fdc38a806900720a2472c421b81660dbc7118077117a03940a881e70182031c10d8ebb24ca00cc01a80390076372c72c8eb50142028c4e882bd094e4b0c75c82e90982456a05ac17b01ca054405981e70182031c20280b506da0fec135836f1c4601dc8ee88bd04363aec9328033006a00e401d8dcb1cb23ad405189d1094e4b0c75c82e90982) (q (ReplayFast.packedGroup 6 0x1fcc03d8e28a5e346fc70e92d984521fca8f2c4cb099e479296bd17d01aa034c1ee86650be619840f3807725b23a5c96f87f30996133c96b52df81ce03a471d86771c8d3a5e06980c7044608a474b52d980ee00048be80d501a60f7433285f30cc2079c063869d0d2a0394307845309ba4b64111800b000a08a415d9241099615e405d87270e521cac396880710121fdc3f287110e8a1d843e08067038206f413683e90422167a96cc6670fe609a426284cb0eba3b6440386770ede35f474d52d58176102c8abd157064922f61e08c10800345f406a80d307ba19942f9863f0406019400081e7062a38fc45e8ebf00ee03943f992d38996133c75c91eb89ba3ada8bec0d501a60f74330863f0406031c8be82f505d20bbc74087371d2945f606a80d307ba198431f8203018e39b417882eb1cce39a439bc337056d0f7631f820307ba11b623682f705f239b2236ce7b05ea3b0a1eec7370c7e080c03280b303ce034c06383dd1cf638cc7278ec31dda452c03b80bb0e4e201c388846d1d220aec1168e6fa5463992391c341082d11b60598e3300ee079c8a580bb0e5220243b4874501aa030406383c104520ab415e9147037606fc00680030af23b8426e848d1dae124c9198dd72302465477343dd8e6e18fc101806501660f7473b8ebf1c5e11b474683c10e46133426888c1a3d63b72391c46d1d1a08a40598e2f00ee079c06a80c701761ca439588090fee1da43c782b30c3e3b7426e84911da6106c8fe446d816638bc03b81e701aa034c06680c7057600bc11184911dba13343f985f30bfe119c76943dd8e6e18fc10181e709a60f7420b8723118201dc05d872b0fee1e3c737846d1c6e39b47398e690dd645f2965c40b18d511b62368203082e034c0638223044a22f415d92bd0dd638e4743917d881615e4635446d89a6079c03b80bb0e561fdc3b08203082e1fcc13385ff06da11b437592cb22fa39142bc85b088db17cc06a80d3019a031c75b8e81057600bc23652cb8dd645f420592030b6145f603b84d318d645f4901c5791d35230631f8203082e134c05981e701a6031c70d8e231c2e387c70e86eb08160aec460822322f91c8e31f820307ba105c26980b303ce01e43918e1b1c46385c70f8229081645f21eec4d30e6e02cc0f380d5018e0f740e38e1b240646fc70e92730176187c26e84910e560c7c713841b25931fdc3c7845aa40702cc0f380d501a6033406382bb059e00bc1118dbd00ea1fcc2f985ff08ce389a1eec4d30e6e18fc0f380d3019a031c03b80bb0e4e1cac40387f70e221d8439183dd1c6e38e496482bb11e600ac970817306da05b21eec4d30e6e079c03b80bb0e561fdc3c787231cde1cb43f287c10e4e201c388871b0c7e080c06980c724064b4c37592cb0af23a1c15b82cf057a0f746e852d380ee034c0638e81056e0b3c15e83dd1b954b2e39b81e701aa033434e86950b3e4b2c74292cd8c1611aa965c0b301a61b9416782cd03c2292410881d111e63702901c4d30e6e079c03b80bb0e561fdc3c787231cde18fc101869d0d2a114c30992031cda39cc953c6eb0af248de1de8c1ca407134c0f3807701761cac3fb876101a6031c2ff8d7523f33a0474386eb0af23562737c0d501a6031c2378491005e106c15d8e6723fa4902391c4d30e6e079c03b80bb0e5a1f943c2872b0fee1d843c78727100e1c6c31f820301aa031c34e86950e46137424684910c26124c20d9203084a13ac8c092371cde49246e781d123f139be03b8e6f1b8600ec0e88090a49317fc56a5203818e035431f820309a6079c03b80bb0e5a1f943c287230922106c26e872b0fee1e3c90192379c6e47f4721520380ca18fc37285bf018e035410184d303ce01dc05d872d0fca1e14391848d09261c9c40387a30e36480c37583c107de30cc61282130b6647e42ff8e74a4073aec2d984ee8e47079c32191710e463ae28b8c6eb078210241f746438c8638fa446c61f182d1cde31f820300ca02cc06980e501ce03740748e171c7e392c7278e3b1b7e391c16791811c72190e72283c10c3e15e460b463f80ca000405981e701a6031c6fb8dfd1c2201dc31f92cb0c8637fc15d802f0e6e385417b888d0fe6039c06e92cd1c01223606a80cd0be617fc2338e088e6f00040598df700ca384406380d501a6190c6ff8dfd056e4b2c31f807703ce199433085f30e6e1fcc17483371c011fce8b882688c8700040328e11259637f431f80b31bee01dc0f380d501a60bbc3218e150cca19842f982690eca1f0c39780bb0e6f039c0748e010cee3832321c0011bfa0bbc0328e11259602cc6fb86431c161c8e2bc87198c3e48da321c0b31bee01dc0f380d5018e13742488e09083617fc22d878f0fee1cac05d80e51bf10fb670a869d0d2a0acc61787690c26202426e87291c16133405d4065800208146fe863f016637dc03b82071c0a0bd46fc80e50d421a541c881e701aa034c34e80650816229c2d88e0107da385433286610be619dc134860f1c1a1d9426e87c31c161cbc26080ba87db18fc0598df700ee0bd407281e701aa0fb43b287c30e5e1c6405d847b098e13449248e0a87db0bd413485f71c25019600082051bfa18fc0598df700ee081c70282f51bf2039435086950722079c06a80d300ca09a42f986430cca380470a85ff1c12137470584cd0176) (ReplayFast.packedGroup 6 0x31c06a81e700024a6405991bf01a619942f9815f243e019433086770cce1c5c92ace8905e2484a90fc7a70f521fdc3c3878f0e62116c05d841b08420bc48f3c4911d0d43b62d990ec82bf019400080b302be388c8d38e2082bf057c71f8065000245a68d38e3c82bf019406a80d30cc219dc33386650be6057c2c782070ee23aec8b4845b0f16477640387a307e213d28b4c007001e49920afc0650002057c75f8c75a34e3aba0afc06501aa034c33086770cce19942f981e718ea080c8b4810302bd31d606a80c71d7616cc27a87a70fee1e3c22d841b084231d28b4c065000202cc1049157a34e380a0afc17b22ad019600080b303ce035406980651c3e057c74a8203040e09c471d8e011d421994962817b020617cc74c84cf22af150c0ae90fd08bd057e000929900ca39f40598e1f01aa034c37286e30782057c8f88ea50cc24b143418e9909923a6c8c08ea39c7607846e381d11405057e000929900ca39f417880b31c3e0f048df81e701aa034c05d872910121d143b4815f1d32137474d92c51d4a321630f82b30562002c1eb81ba99070bc41e0800d001e070423e82b282bf02cc0009299237e019473e82f103ce02ec39587f70f1e03540638ea302be116c20d84212565057e06a80d30be617d40af4c7f8a861bac607406599060bac06a80d318fe198437180010d06199430385f300ca02cc94c91bf03ce385c71c8e430782484c2648e4523020b7c6df82c31501320e63f800101aa034c33286070be601940599299237e079c6ef8e391c7e390c72582e70406133c6fc80bb0a864ab263fc065000209c471f8c8300024a6413883dd00ca02cc8df81e71c9e2df405d872b1c2e38e420b87f707822f6c5ea878f0c3e31fa641c00100ca09c42038e3e98ff2df406a80c70c8e391426e849125d6390a634c0d5018e3b7426e849125d63b4a568c4dd1db926f62a1820a8c8b000494c8e81016646fc06a80c70072089c00882af0836187c63a40658002035406980650cc209c46348645081626f2322c06500020354069866104e2105c6348ad125320f7405991bf03ce1b8c63f86451c663a4495a863f179e2f5416f915b22a611ec77391811dc119160598001253246fc0f3864498ff02cc0009299237e079c7618645a2b618f631e864519052b4606a80d30cc226f418b80d501a61984000929901662b445ea89bb256a09dc92a4ad1862e0354069866100024a645688bdb0c763a4415f92e295a3035406986610166000494c92b5054a2b42634c00101aa034c032866104e2105c94c80b322ae45a46428c6917ae31fc1528e911c3a3a0437581b903660fa474682051bfe45f60bd9132a2d34a6420592931d01455e000929901aa034c032866104e20f7420b80b303ce1b9437191690816455c711808503a2078416f89d4a2d346fc8e58c8517ae31fc32692b51d85455e06a840b1d86455c26384cd09a24a3a8abc0b300024a648df81e722b1019637180650cf938b60bd928890f3487c76b84c91dc11dc675f82051c090c8e15f8e8080cb01940598001253246fc0f386e30d060c8c3b882e7057e0b0c43c8e2d040e375403691810e223b7440392ed22971c9c05d4879800221e41028e6104fe3aba716c06d06461dc416182e70dc6000434180d501a6199433380b3253246fc0f387110e2a201c3fb87270ee602ec8de8d7d0992372c4acd1811d7121e60bd8dfb04fe380a3b8c00100ca199c94c80631d1a081c10283dd1d0237fc6be91dd24cd0c8e37180010d06035406986650c0e019433380b3253246fc0f3895905be46041918e8d1d0a3a1c10384c907ba4562191c6e300021a0c94c895905be460406a80d30cca181c0328667016646fc0f382e70ee2081c43c83230816389c71484c923951dc600080d501a6199430380b3253246fc0f38ed31dba13248ac432385ce000494c80650cce02cc8df887908160f0419187730ee21fdc40487150ed20ab456bc00500d5256600080d501a61994032866725322b5c20b83dd10f2102c53f8aab07d209dc53a48799d7e0814702832102f638b231fc40b09a70f0453f406580024a6405980d501a61b943718065098a134c26584cf23ca452c92086650c0e1a0c76791810946078416f81d10586271a032c6670dc619f40598001253246fc0f3806507ba02ec0ac8727100e1dbc6be895887bb4bbc1758e8082b302ec8ac8727100e1dbc6be8e81057e3962032c00101664a648df81e700ca45a4202815905ce455c05d4159800245a420282032532079c0318dff23ce05ec0ac926680cb0004101929908320fec1b6806505ce39fa032c0b300024a648df81e701761c9c39588070fee1c443c7873910f205ec9448e20800302cc0f380d501a6019431f820307ba1984333917d0002386c71b8e6d1cee090403b80e501761c9c403876f25ae35f473452d7800238dc07280b31c3601dc8be81e700ca39dc12080bb0e4e201c3d180d501a60f7433086670cee1c5c73a4001a2fa035406983dd0cca17cc03280b3018e000496b8e2f1c9601dc07292dd25ea3a842059137044608a497952f581aa034c33086650d3a1a5433b860f1dc613742608edca5bb079c05d872b0fee1d8406980c70fe62b5496e52f385763a3296bd17d01aa034c1ee86650be602cc0f380c725ae385c07291e525e20aec01782230922))))) (q (q (q (ReplayFast.packedGroup 6 0x20243a281bd0206455c7025101835e4644250925502be02cc0009299237e079c0dc910101764c24986c20726173a041798ec2a613000494c80b303ce03540638209069a0bcc71c8dff1d1a150c2bc92fd1d0e1cec24887e508361e4422c51018942079c39388070e9a381c2c782070ee3377c3b8817b2201381e39587f70e721c9c403874d2322019400080b303ce08248d38e3d1c0e459e0bd821922ce4a22703d19101aa031c70885791c16124493284251c0d4646250925502be02cc0009299237e079c0a882030ee23a0476182f301761ca44048797260e464475c53078166000494c91bf24aa079c250815f1d863a0417980bb01aa031c982c49124ca109475a41af836606bc322820702be19141a6820300024a6497c92fb85e637fc74685431a5a193c69852f98c8a080c0328001234e49540599299237e079c05d872b0fee1ce471e8e0325fa150c7574645839a128492a815f00ca02cc0009299237e079c7408ec31c7e0bcc0e781d1017637a46e5872913a245344048e59057a1bdc3b48644894349540af80b300024a648df81e724ce02ec2508dcc9b1b46fc97c8c1d0382040c6c652f9a56a0f046ff8e8d0dd6150c2d052e781aa030406386e50dc60284053801b00a6124425952a78166000494c91bf055a0ac41138e651cc2187c97351558176394e39388070e2201aa6e6c15f0166035406392dd092249942128e24894312840598001253246fc92a81e702be499c05d872d0fca1f0439587f70e721c9c403874d1b9a45547488e891c72394c1358e8d0dd616cc2cf51559b9a02cc0009299237e49540f3815f24ce02ec39488090ed21d141e091550375394e6e684a10166000494c91bf24aa079c0af926701761cac3fb87390e4e201c3d1874d01aa031c7448e3904d63a342bc85b31d0e13bc6f5c493091937360598001253246fc92a81e702be499c05d872910121da43a280c1018e07346e68e5324ae46e41e0928f0382002c08082ad1bd60af402980a0a37338e40e78de29ca737340598001253246fc92a81e702be499c05d872910121da43a28e53078207048aac00b055a0af48dc4e53839a12840598001253246fc92a81e702be499c05d8727100e1e8c38880650182031c7448e3903a237144e8804f0146394c249803909de08440344dcd839a02cc0009299237e49540f3815f24ce02ec39488090ed2019418881b3254e4bec6e68005007236e47298dc122aa0ab26e6c4a10166000494c91bf24aa079c0af926701761c9c40387110dca4be42df82051b9a074c6fc8ddd260705dc0344dcd89424be42d78001253202cc8df815f24ce49540f380bb0e5220243b481b300ca4a9c97d81cd0e4e201c3d180c1018e37340e98e471b7e028c980c49309dd4be62d192f8a5ff05dc0ae4927844e249a97ec17b02b94bee0e88e391c6a089c16382aca5f301940af92550166000494c91bf03ce499c05d84a103664a9c0d881cd0e5220243b486f707b2035406680c70dca1a3c371869f04124be40e781d125fe04146e692fd25f64c04298843b092200c425c8223229a004415e8421055a3a1a980c1050d1e1a840a3814d031e0d8a97fcdf11bea37cc2d986eb18494bf603280010d1e1a8408281911b9a05141418362a5f7035406080c7091a028c6e885791ba93736000929902be499c92a80b3237e079c02b804f251e373297cc0012532057c93383d924aa02cc8df81e701aa031c7278e391c964a3c3218e41084a1242953c27d000112860598001253246fc92a81e702be499c05d872b0fee1ce439388070e9a128496e92f91d223a1c71c9293254e1c9c403871100ca000494c81cd13a24a8c72952f982be128496e80b300024a648df925503ce499c05d872910121da41e092fb055a0af497c52fb82be02cc0009299237e49540f3926701761c9c403871115ad4be60af84a125ba0f048dcc0b300024a648df925503ce057c93380bb0e5220243a28727100e1c4403280c104fa01ac0018035007206ec71a91b91b814bde019806aa5e70f5c15852eb983a303c2bc92e98a86382a96ec001253202cc96bc1c724e638ca959cdd11bae15e4956c61f09094a9e13592a71d1909ae0598001253238740f3826aa527000494c8e39016638740f386e51b8a07840e88a491d1a09ae1028dff02f64a2413583db0431292637585791491499e17892e8894349540af80b300024a648df81e701aa031c24684a12302124c9338e911d060be4947d2650175499e92a80b300024a648df81e705e202ec9328e251b9a00d49198e40a4cb1c9c4038711250149560af845300024a6405981e709a2133c26188791c663a441a68eed1dce460476182051bae0f047278e1503a231a60bd826a82bf019400092990166079c06a80d3018e1b94347869d0dc6198433b815f099e13242618ee31d1238ac7728ed9040e081424684911c8e3aec7068425078205ec2f48ec9097a09ac5f381cd0bb6274472f415f82be035406986650be602cc0009299018e31a492a845b083610842488e44a4ab46fc0f3878f0fee1cac05d82f11c7131a606380d503ce000494c80b3237e034c33285f302be487c330866724ca495427a85af18d21e3c3fb872b01760bc42d18e8c98d3116c21085a318d149560af806501aa034c33086770cca17cc0598001253246fc0f39254a4cb) (q (ReplayFast.packedGroup 6 0x81c72b80b3253246fc0f390d304d602ea032c64508ca081410380b902be02cc0009299237e079c06a81cd1b9a019449384dd22ea4a3408183c1183a305c0e0864d0e8e393c8a487f703a2130423986fb1bae3b9c5f991af25c5249e76b8e4310f2131c0e884a280cb07346e6864501a60354000815f08ca081c72b8205017201940599299237e079c06080bb0e4e1ca440388090e221d143b487971c0e249c26e8de7020607041e08e3f1d7205ec956800700d1379e7028e0b19064ab2493ceb70782249a6e6c64501a60354000815f08ca081c72b82052532434c880464581a60354000815f08ca081c72b820525324b1474281d31d6e0f046e6446580024a64232864501a603540af8e57069a0bcc0328adfa34e39fa232c645000201940af8de7017202cc94c91bf03ce02ec56f91a7069a46dc8c884dd0166000494c91bf03ce02ec39488090f2e02e423292ad1d55119606a80cd08c946de0af8ea8a32300048c3d2991cfd2b7e39687e50f821ca440487970ed21d148df81e701aa03041048adf037e06f4006918707823adc76184dd255a3ae28c3c72d0fca1f0439488090f2e3a049208e391d1a3a4423f86eb0926167c2d785b30a0e3a2256fc1e70182031c0e68adf1c0e461c75b8e3f09ba073c0e88eb91bd2372c30f804f0906124c05151878782249c60e8c1709ba1bac1f04e079c9e3b0c8a383c1057a070400582ac95bf3a0471c91b91d1a3a44375859f042608446358adf13551916000806502be379c0599299237e079c06a80d30c8a381c3d482030f0e395c8b3c731017545361e0861f25e525e670885791c151dc67768579229102e60af800103ce03540698979040e081405c8e570ee2459c0e984dd258a4a341e0917518d245328bace15099a382a0e9c205040e057c0598001253246fc0f38e431c12074c0bd9174a2cf4a6474292c521a5395e72b82f105e63adc9628ec29caf4a647408e85258a499a3b8c0b912f20814103815f0166000494c91bf03ce035406980bb0e5220243a2876903a61374962826b0ee206ec00581030566470470a477192f202e41358727100e1d34103858f03ce0f043b8426b8e561fdc39c8727100e1d34103800125323a041358e3883a738247428eb702064a4205cc979040a06cc0e980b91b9a395c8a6cb7d1c9d395e000929902be434c05c81b10366073403280b3237e035406080cd039e07448b384c7099a128c6f78dd11d9e27448a68e5d057a00e411382ad0ed61fdc37d8e5688cb106c232516783a202e40d881b32292451c6eb84c108f611c415e82d51dce2fe41588e65235e1dac8abc7f70df5434e92084cd1d2137360af80650166000494c91bf01aa034c9628e431c123a140bd892721a61daa0e9c979040a081c00092991b9a074c6efd2672615074e4bc8207040a37340d981cd02be01940598001253246fc0f380c1018e02ec39488090e8a1da43cb9101124e13740e98e4f1bbe3914641861f09020ac4249808d057a029c6df4927839a390c0e781d11bda373c4e8914d124e396a880c0b300024a648df81e701761cac3fb87390e4e201c3a6815f00ca3a049208e391bfe3a4494989d125c937360e6815f00ca02cc0009299237e079c06a80d3258a390c7048e851d6e07441788dcf13a246dc72d497982be01940598001253246fc0f381af1bce25e41048e07069a0bcc05d87270e56201c3fb874d0e7237348808e1122ce392a880cdcd00024a640af81af016625e41048e07069a0bcc0328de7237e079c2bc910109ba39148c38e0aa203057c0598001253246fc0f38e43230e38226e6c0b300024a648df806502be379c0f381af12f20824703834d05e602ec39488090ed207340d991011b9a3b4a880c1b3039a02cc0009299237e01940af8de703ce06bc4bc82091c0e0d3417980bb0e561fdc39c878f0e5220243b48579220213747228e0b039e07446f78dd113a2453415e92a6a20315e40d881b303ce03543728e431c123b3c97e81d1094616442cb84eb0b7e3092703c065000202cc10491a702be035406992c51d5125e6000806502be379c94c81af016646fc0f3820309420f0417880bb12f21ca440487450376000c0598001253246fc0f391549bcf03540698de725a23b4c9768ad09bcf198496286771da613147684979839a000494c815f035e080c25082f1078202cc8df81e701761c9c394872d100e20243f287a30ed21e1432289791da63bb46e6ce4b09ba073c0e88edd1be6375430f914d057a0ac24bcc4a105e20f042bc91490dd60fbc4bc8e4309ba190a4bcc6e5039e084c1078c2512f216f40cb81911bcd19160af8065000203540698661258a199c33b8ed31c861c5c76844a19d6e3afc26e85791d7106be92085791d19057e0598001253246fc0f3815f24aa06bc7198e1d1b9a0bcc05d41af8942057c0009299035e191460b8e07040e3a0476193070c3e3ae2703c1af0c8a305c60e919102be114c059869d0d2a08241a686470c123052322c1af232212840f386451c0e081c6ef8c691c09381e8c8925502be02cc0009299237e079c104834d1c0e02ec1799309020637fa703ce070c8b464492a815f03621914103930925f106be0d79191094249540af80b300024a648df81e72202455c05d930d04124bec1a65157a322128403280b300024a648df81e70e52) (ReplayFast.packedGroup 6 0x2b5405d8e73099e4b14767434580021b943718ae721a6020c1a251b797e2164c5f250d395ce198400e80990af200043728eb91db20ffc8698c090b7e39148b4c5b3113d434e371868298130cc42078ac895cf007404c85790dca13942708ecf21a625e497585430b2616fc60440998af20074000809909d6136c33086650cee17cc56b8ae7235e31a600084db0cc219dc56b925518d2036402f806124dd31a674d86e324c52b9e2bc81f500ee49040e980af099e0374175921295af020415d802122d1026600086e50dc6026404184e1068b1234248802315cd026604c82f1236e15e40fa801d00ee25e476c810301d2131405d87270e521cac40388090fee1c443d187450ed21e3c3b081bb068a198433286670be6479c76792c51ce60dbc114826e868b3b6407480cb018a2b5c63482ac813315e40fa807701320d1404184e1004612428dbc579003a0004371805d236e136c330867722d246547438e9b24aa0364931c07d1ba20b7c1618844a4ab3a6c74383d90dc603d472284172467374416f9203858618fa8cac083232a12328b4c6e301020adc15d80d9045a45a28dbc05d003a000437286e3068a0bc48db808309c212342488ae781b2109457384bca36f15e40fa80771db203a426280bb0e4e1cac40387f70f461e3c3b091b70cc2199433385f323ce3b3c9628ad51ce5479e26280e909ea164422f51b780ee15e476c80e903ea131405d872910121da43a28727100e1e8c388805d0002032c0628ad7055a31a40dd80fd000646460348dcd82e605aa634c1cd0dca1b8c15e8c690142029c02984b298d33b6426286e50dc612e46e8808d17fe164c27743458af207d403b8099220206e6634924081333b6426280b2803b06dc0d981b90132373400e80cf061a0d1475f401d9c22000400e8ebf08060ffc1b6840522fa392a720c667064900761e083451d1a008400e82ba9b9b06cc0db80771c823734275919105ca0c04186830704d63a049698e9501ba00d416192ab011d46466e684db000219848c891af8106123424885012343008c06c51919c8215e404c81b9036600044bc91911d71373672080770dca1b8c8d0808309c2123424884930836109425e8085235e0b94186826b1b9a12828d7c6e32342020c270848d0dca124421284bd0046000406c8ae781e62b9a8d0ce410af202640dc81b3000225e475c830d2323100c1ff836d080a45f47224e418af20f047208021003a008c06780d10576479a04cc1b9036e017404c83451d7e0c348bad25d1d5d3b567718077098245d474682ef1da945d677184c100ee020415b923506663a821a2c07700021b8c1e08e8d01020c0c18382b722020aec73b8edd044608b417a8e6100720d1477184db22e90d1607484c10fe602ec2f987290cca202427286f724c63b4a04cc05d1c820264250830d00020ffc92e857921a6020c27080d90cc20d148d0409980ba39042bc81b9036606dc03b800108a6133c8c8809909d6136c8d7826b1d72037401a8083091a1244249841b01221c7c38e87f710121bec3948011054e02ea8d7c4db0d3a1a5418684030cca0e1430740998af20174720845323221b9437190d30106138424684910926106c21284bd010a0264172830d1bce09aa04cc6e30af2434c04184e1091a1b942488425097a106c249805d000203640798099235e3aec92e91a0a35f06cc6f382a91465434e75c830d21a5464602e80012322136c7038e871d02020c246830d0cc2465628080d8a323017400086e50dc6464404184e1091a44042488e81084a0c3492e84bd01b203cc8d051919d0e3ae418290d3a4ba3aaa720c579036e01dc00086e3078239040d7808106060c1c15b82bb044608b48808ecf21a6135c8bac66101b219dc8b4c0f505c544060408307057600bc2708490a1a73b3c76c8e7309ca03a426282f51cc71994729c5f30fe539061e081b718d3133c229857900ee31a427584db1c0e3a1c71c81d3010612340728035092648cc17282eb015e1982703c4db0d3a1a540408303060e49b2634c4cf0af201dc00086e50dc602cc04184e1091a1244249802f0836109425e808518d2379c0e983070575379e03b8dcd81d24652634c2e505d6036415d80f31cf902ce7228e8701ca02041818307057639cc11682f51cba019605d80391ca5000606980d50166019407380dd01d2000470f8dbd1c56460456d92dc92b319849628e990cee3b423a3ceed0a863852322ce811bfe3a3474885430dd634c2321cdd523023b8a232cdd723023b9a135cebf1d76372c2bc895883a73a346e28e890af24604743415f8cee371c7509181240502be73e86771d11000603280e701ca000471d916900ca039406e8dbf01d2391c8c08e4500024a6471c815f1c9e187c71f80af0782107c60b8e4108ea12b45fc40af80ca039406e8dbf01d2391c8c08e4500024a6471c815f1c9e187c0738e3b015e02cc8df8e3f0c860f0472582051bf2040c0e9827d1c69074e01c82271cc60aca0afc06501ca035406992df0cc1019600080b301aa034c0af80651c4e137496292dc81733854761810307820702032c0b902be02cc0009299237e079c06a80d308ca081c1028e570c8a01940e984dd04d61d1c3a288090e5202ec8ba928d0782307460b8c690c9a393a3a3c1bd037e040c1e08e0484d7034c06a800102be))) (q (ReplayFast.packedGroup 6 0xb9400e8ee125a207d403b83c10dd64a7c17e8e9b01ce02ec39687e50f0a4b9620383eea53f00742bc8ee1036a3a1c04c82e525a207d403b930722e315e473982290dd60f040fa80770e521cb440487e50ed21e148b841b581320b9400e85791dc24b440fa8077060a0bec75c8e9b0dd6039c05d872d0fca1e140da83ef081639120dac0990af20c141de8eb8813306d400e85791dc24b440fa80770002026474382f325f6495475c840306da4bf405d87290e561cb440487f70fca1da439c87610f0a4b9494f52559d0e0f0437588b1115e036407d9254a5f700742bc8ee101323a1c17992d103ea01dc97d930781764bf60728e44a5f700742bc8ee101323a1c17981b503ea000439587f70e721d8497d8eb908060db48b092e51ce54bee39787c30fce3b8417992d107821bac26b8ecf1dc24bac333865725e717d476f52eb98721a7434a8c3d0c7243be3048c329d973b8434e869525e5026600e85791dc24b440fa80771d9602648774ecb81ce037474d82cf1ba106d600e857925a207d403b8ed901d23b2c17280bb0e5a1f943c292eb1d0e06d497cd27b1d7106d62bc81b51dc14bce309831918654bae76c8ee10dc60c1417d8eb90cfe3a6c375866d077a30f2765c5791db203a400e8ee125a207d403b80011d9643bc74382f301761ca4395872d10121fdc3f287690e721d843c2929f25c63ae4201836d25cb0e144bc8e2d1c894b8e77083c10dd64b7e76c86e50b7e391496ec5b318494a7e17980011ce64a7c75c85fd8bfa100a94fce7304520bcc0fa807707821bac8b8c2ad079e0fba877c08106060aec7398021005e088c17b87f30be6119c18c4ecb8af23b64074801d1dc24b440fa8077000213a422980991d0e0bcc05d872b0fee1d8476584a108060db48b08e7306f23aaa765c5791dc23b6437183c10dd619ec61e86691dbd06d60fa82f30af245c4722409981a2032c00e85791dc24b440fa807700020c0c15d8e730056088c11682f71cba02ec01c87270e56201c3fb87110ec2019c133817306da05a4201897906de3ae200ec0770002007404c81b501061374270848d2202124476984931d1a106c2128ecb007643bc77191811baa03748ca82e506020c2c7508e77058608a4156806b136e1daa8cac08309c212440119175a32a1982877c07701d2130c87782e5061a3afc0f99154a1df130c07486610cca199c2f984f121de116a0dac099003a01dc76e81b509b645d4172830106160c341838ea11cee3afc74680e7045207cc96e8ed325be11ec94f8c38a5bf02ec3f987270be6201c2d3871125023b2a96ec4c90fe617e47755175836a136c04c8edd003a01dc00080630cc219dc7508ad71d1a45d40f991c71d7e4974201922f870a0a628bac2e701ce19942f987671da64b1473b822915aa1fcc3b0847b0fee1dac159476781ce132490941b581323b7403b8ee301d213040da80d705ca0c04185830d060e3a8473b8ebf1d1a08a40f98344836b026477181b50ece3a348ba91ff83d2392a881c325220645828bac6650be6026476e84c101d201dc00091751d7e100c91791b71da64b1473b82ef25b146de260842108b545d633285f3098203a403b82f101761ca439588090fee1d143b4878f0ec2320c22d8ed3258a47fa3b3c66100021b8c04082b70576008406c833d0d0506d604c8edd1dc6032c06284e51da610848db8ebf036a3a343b39175238d4a9e8b0875d0e064a4e40385f30ede390432e476780020ffc20180991dba108426080e9003a01dc917845b0be61974333876705ce3a84948c40f1d5d1d9e26080bb0e4e1ca440388090f461da43b3522f86da3b7426080e900ee1e3c3c887f70fca1cac39d80bb05de39dc1c28e4b1c5a25e20dac00108060db41ff8ee301d201dc18182bb1cee088c1168e61007201ac38888070de600440da8ed4a36f02642728ed30842031406584c101d2007403b81f303723a3417880bb0e4e1ca4395880710121fdc3d187690f1e116c2f9865d0cce1d9e278849308ee125424b82b11d9637542ccc2bd245d06e618182bb1cee08b417a80651cc1026603b81f501320b94180830b061a06e42508e951cda2b9c76041b9837213ac04c830706160c0417280d7019215e40fa801d00ee1d9c26e848d2302124420d8ec7251e166427e91b68b33196c2f992911ce2166474c5291899e4842947c0e701ba371a763c57903ea01dc0e9924101ba00d426791548ecf0c1c185830105ca035c7438e9b1ce6039c11485990cb23b7c5738ecf0b4e3b1c01d806b0e22201c3b390d385820ab2573c0e7099e17e490945998452196c2f982690fe61d842cc87f7187a1dac3c182ad062e0fba0dcc099061a0b9406b80c90af206e42508eb91d76123424884930836379a0dcc09906160c0417280d7019215e40fa807703722b9c26e848d0922124c20d842521a617cc32d866725223a747688ec901ce133c947529183ea01dc07484c501761c9c40392638f4613c2869c1f500ee434c74e8ed101ce133c90950d383ea01dc07484c51bce4b647384ae79db23a6c73980e9098a08a41a2c0bb0fe61c9c2f988070cb61dbc33382c1064106e604c8307019e15e40fa81b8813315e40fa8077000202641a284db0cc2199433386770be62b5c8d78eb91d0e3a6c1ff80e705ce101419287730eee1fdc3e187610e5e) (q (ReplayFast.packedGroup 6 0x101c192426b81021ca440486f70e4e201c38d809900ee0bec16782b70576375415e8223006a06d6983808f08ea06c60d88010813300740008099036a22bc1f7846501ca0374074826b061246841384465836a007404c88af07de379c179808325a207d403b80bb0e4e1cac39788070fee1f0c38d87a30f1e1f9c23282711d2a128432a8ebb1d8e09aa52ac2c31cdd195652a866d07e61952232c01d25a201dc0fa81b5013222bc1f78de705e602ec39587f70f1e1c9c40387a300020bf48cd83bf08ca00048cd84dd0dca4c3c61c92dd07e7020c576863907e52bb6041927888cb3aec8d38eac87e713d427885910926116420d848e87df07d403b83c107e60bf4986808307e6035c248841b05fa0bc414e84dd25a21b8c05d91fd0e4e1cac396872f0dd6201c3fb87e50f861e8c3c787850fce4a3c1f78aed23020b7c54b84650cae116c18b8e9888cb1b8c61c86390cfa30f21f9c4dd07e6037407484650dd643bc07480010106017c06d80d909aa137476892eb8bea3b92877c69d0d2a43ba1f9c2f107e647f43758bf095db1b8c33f8e9d15da30f2947cc3909ba020c96886e309d619fc61e86390cda3a6493cc45b08be106c2c89301091d47f696882f101761cac3fb878f0e4e201c3d1871b09ba1b8c76b8ea523fa13ac52a867f187a48fe3378eeea3fb020c2328ee71d8f0b0c26a8e6f9bd64c1a1f9d2d101761cbc3e187e709ba0004371919b07e61bac61c8e6f0c7219ec61e4e6f8cae199c97543f38002466c96880bb0e5a1f943c2872b0fee1e3c39388070f461c4402f84dd1dae3b9c52a83f306da484c2f9827b045639ba457c1b5013200744578ec723fa039c06e80e904d60bfc94751fd803a02640da88af1d8e020c06b849108360b9496881f500ee02ec39587f70f1e49e400e8de7094247f47364ec78106035c248841b05ca1a5426e869d0c260a7496881f500ee0f641e0830f1d8e02ec06e80e9094611943758c330bfe48fa763c6950d3a184c76386eb186630e431c832f18793b1e39587f70f1e1a5434e861325a239ec76b8ec70b2e1162457c099000222bc07280e701d24a3c8d0d19b1c8d22be0da801d115e026426e91a126224b4403b81f51bce0bcc05d872b0fee1d8492480971cd94c4604b8eb6a3430074968807703ea06d44578de705e602ec39587f70ec21e3c39388070f461a5404c84dd0d3a184c00086e52336468498783bf186630e431c931125bb390c2df92dca62317fc38b8e36a61f13740008a5525f33adc1ff840f1d5146868d08ed0a43b000452ece6d14ba0ffa8d7c36d0805466e041919aa3430bcc0008e751d7608a42ff840306da09ba457c01d013206d40fa8077078246843758c390d2a137434e8613186618e461e86e3000246bc457867ea35f13548d748af8dd630e434a84dd0d3a184c6198639187a22bc04180010dca1b8c90e848d092203648d784bd884a03cc25e521d8dd630e434a84dd0d3a184c6198639187a1b8c26a867aa343468406e80e908c9468673d822905e21a5426e869d0c26020c96880bb0e4e1ca4395880710121fdc38887a30ed21e3c15691a11d4a499416184251bae129c24751a189ba3b5c04192d100023b1c52a8ee72337135407d91a109213b1e6198c258bf23bba52ac0830b2e164c22c84ef0836124c24741b58132007496881f500ee00040da8de714aa4a640d78e810612100c1ff92fb06da0e142028dff1c72040c2a1917d041606cc606864f181d295600e81b51bce4b440fa8077184a2954172830505f612847368e950bfe3b0e073921294ab309400e81b51bce026400092fb14aa11b417682f707fe39a452ec40f1cd5295604182bb005e123c249849109aa0adc15e869509ba1a7430992d103ea01dc37180bb0e4e201c38d87a3260e4be425382cf013e19fc52e85931d0629542798e750bfe3b42741c63b0c8248a40d98a529bcf0d347614c25836a026426e801d25a207d403b8e911cce3a0417b8de725f648746124de7803a3a4473382f7035e026404180d7091a1244249841b1bce3b1a612c7390002100c1b691b51bfe497473f41b58132020c00e92d103ea01dc0da80d705ca12442128c2525320bf47418e7d0076039c8aa4c258132020c0da80d7092200bc172919b05f60ae4612930d81ce03a4947d28f23023a72612c01d0d2a026426e869d0c26020c2488425091a4b440fa807701761c9c403871124ca1bac52e83bd187230cc31c8c3d09fa30942c88c0e94bb1b9437184bd0cfe027c52e81b3187230cc31c8c3ca4cb4a04766519b803a466c74841b58132007496881f500ee4bec0da929924ce02ec985848924ca3a0a985d2991d221bac1de930989ba1b8c33d92eaa5f7020c00080db01ce037407481d30576008406c84d51d3a0b3c6e941b5803a0f6423686950132137434e861301064b440fa80770dc602ec39388070e3606d4375919b056e0aec15e802f0922123c26a849325f606cc61c8c330c7230f433f82cf25f24c1e01a8092a5f7124c15e80bb0e4e201c38d86950d3a184c371809525f20b3c04f867f14bb297452d863914ad4be66e18dcf253f17fc909519b8dd6007434a809909ba1a7430981af1cce17fc1de8c32836b020c03b80011d220adc15d82bd005e08b42478e650926466c01c80931bad02662bc809925f215e40da8e870132) (ReplayFast.packedGroup 6 0x38dc30f8474915f3b64773861f115d4c9671c82cf1b7d4c8e6e982cf1d114c5e74882cf1bad4bae34e8695262d02c615880e901ba039c058801d09b24b9476c8e9d1ba610841678e89190a20243c692eb08b532163a28769190922be229869d0d2a22bc73a4ec986164442751c08309be1244212841b005a008c00085a9091a0f0414e83d90dc63b6c764918109fa0b7c20b8ea317da2a0418b8bc69d471b940d68ea29d930bc403b80011cea3b24114803b00d61c4440386f30eba00448b0810102060db46f88e0d02d2063c75642b1803a00048cc82b0a1e3020c24884250046123437182fd2336036407990f08563007400082b1097e16b2962c30b25894c7e1ec8e991c86105c96ec40b17a93b6e34e86950602199489d860e9373000425f85a90b5e0f040f984530992130c43c8ed90b7231a47228edb0602061c74d840b00da26e410f42b1a5ba0bc40f9801d00ee000405d872910121d143b482b1263e3214990d13b1d9d4c7e158801d00024c7698c85aca37b00042d485af0616198433291bd26370bf418889590cc2199c27a531989c6139c76b52f387ae0ab2158d2dd05e201dc0f980bb0e5220243a287690562321403b81f301761cac3fb878f0e4e201c388931525e6116a98ac00700d54b6618c92d8990b0f0417881f300ee3212158d2dd078200743719319262a0ac477084e7061619846348682a62b4b74178807703e602ec39587f70ec24c547398ad50bf23b7a98cd2dd05e201dc0f980bb0e4e201c3d183c1003a000498c82fd05623b84273866118d216a43338ed9261b16bc27a42b1a5ba0bc403b81f301761ca440487690e4e201c3d1871107820074000930d07e2124c23b849725ee22a415885ad057a031427380a51bad4c66229801d0d3a1a5498a8ee109ce4c5e180926ca62b4b74178807703e602ec39488090ed21c9c40387a307820074986800107e211dc15985ad0452139c73d530d800216b4972c4d909ce3b9a1f8c3f109dd4b7600e92e525b94c06000846f07b206b4372924109a2130c7488e89230246546e281e1060238e420b81d11cfa102c50a52e58002466296ec01d0002101c97292dd05f207cc00e8077000202ec39587f70f1e4c3494c8e8726024c3e9879313800216b2987d29909b23a248db85f51d1d4c3696e82f903e6007498381b1261a00740f98077261d4c46000913b1ce14c3e17c80bb000245ec9874e5b81021cac3fb87610e4e201c3b7871105f2000474c9311057a0ae40158223045a099c72d836d06de23cc704817302d14c4617c831d0816390a987c08100020adc15d82bd044608b489d8727100e1dbc3ac82f91d32396c01c823f079a0c72986c2f903e6370603b80bb000237048bd92a381021c9c4038711057608b49518e509b83020400085ff0b5a035c15d81b584461fca0d8c08100ee02ec00e800105f60b3416782b705760af411181b122763b3c39488090dee1c9c403871b00ee396c6e78039036906c603b80bb0e52202437b8727100e1c6c6e0803921de39cc6e184210361370639488090dee1c9c403871b00ee39746e08421006a06c60d8808ea60f0be403b81f301761cac3fb878f00023a1c73392fb260344ec74252fb800217fc8db92091d114b7600e840700024b74972d13b10f14b76748808106060f6423681f300ee02ec39388070e22482e040800100d600d401c85ad1bae399406b920aa5231cac3fb87610e4e201c3888e9101020c0c73d83d908da000437f82fb044a23cc15d826702e60084015836d06de05a470a528fa4f23b3c74284c11c0e3b4293cc4530992130c7438e071db147f617582f51cd135d637183070cc22b5c34146439ce23a1404083071ae9101e000826b89ce16b204cc36f0415007600e809904d6137476984070c86228c75f91ff09033bb424082f309a201dc8a6c22921df17fc3f948a38c8601dc0f983c11145190e06e80e90c85228e77682f309ba3b4c268808301761c9c403871b11463a849098ec71dc6460426a8a551ba93b1e37184eb0cda19fc61e86471869228e26e8eed1da6134417980bb0e4e201c388872b0fee1e3c3b088a30e5220243b487a300020bf48cd8ee31d8e116c2fa8eea9d8f0bcc041841b001e123c1598493261218ec27848a39dda0bcc76984d100021a7434a8e770c2608a42ff826f1146116c1b6836f000e3844034817302dd101e00e80991dda09ac26e8ed309a2020c03b8e8d060639dc17b85ff21de101c75f81f31d8d43be04c8e8d04d6039c97d82fb1d413b1e26e92131da509ae04c826b01ca392a737c5f5185d31d673b8eed0d3a1a5476988af8c2611d62ff8c2e859f0bec167426b81323b7413584751d7d120673b8c7504e111d600e8099012e119600082ff25220ffa203c0770002020418183051cee0aec20182f704460db413387650f861cbc8ff80ba84d7007404c8eed099a01dc0f982f901761ca440487450ed209ac94c8e8d0c3e0f048a682b3001606ea135c01d01323bb4266807703e60be405d872910121da473b826b1d1a187c1e08229056509ae04c8e77003a3bb4266807703e60be405d872d0fca1e141358ea107de199c3368ee3080e030c06b850909260ef497284cd01761ca440487970c761904240800f0fe5101e040800105762b5c11184d70fe617fc76943ef85f202ec39388070ede)))) (q (q (ReplayFast.packedGroup 6 0xbd499dc0bb0e4e201c388806b000a1fca19ec081056e0cf406c4d398166007403b84bf1a723afc75b81f509ba139475c846d1bce02ec39488090e8a1e5c99a800d03820f2c0de5335a55a11fc7408497059e372a69cc4bf0166007403b81f31a7211b405d93351d894ce63758edc9d9b3b74746847f059e125c6ea4c838e5220243b4874503e601dc8a4929119063b3291bc6eb246d4cd626e872910121e5c00e93331d9a4cd499bc6eb19814cd60f984bf01ae032c00e807726693b3639488090f2e1d140f984bf018a032c00e807722924a4423f83c10926125424b81bf1d9a375c0e6805301454cd60dc8edd255a3a32999c727100e1c4498a4ec581ae032c00e869d0d2a3b4c76b86130dd630746ae8d59078218e474287371abd34e60f984bf01ae032c03b84e109ca3b3c73882f501761c9c394880710121c6c3a287690f2e115423f800719063a1416782b71b9e0af4049445585ea031406580770926125424b8ec51b9e0b3c0298e851a720292059c01d00ee1a7434a8453098602cc975846d0c26115475f8e6d1bce07d42ff80bb1ab23554393872b0c76201c3fb87a30f1e13d42ca8d8c88ab114c05992eb08da130c03b81f308aa02ea998d2ad092e48e673382cf1b8546e61e08be29d631bac6ac44558986114c975872b0fee1e3c6c6872910121e5c3a28727100e1e8c38881f30d2a1a74309801d117a1154041848d0922124c20d84f12472116a22ac4eb0dca16fc2618453003a01dc22a845b063217fc2428e771c6e18e438b48bd89d61b942df801d1dda393c94885b31179115600e8077000e0034210845500d206f472282111a953636229845908be106c21091af06323b82059c4c308a6007403b869d0d2a02cc75f8e6d03ea36346f3846d0c2617fc05d8d591aaa1c9c395863b100e1fdc3d1878f09ea165422f4d8d8986007403b84e11d7210846c691b71b7317e47604d8d8f1a1e3c40487f70f2e1cac23f80bb092e0bbc0d8cdcb059e3a02059c4c308a613ac188807703e602cc23684e901761c9c394880710121c443a28eb11b1a034400e81ad00021b943508695036205c40b5838902e6063c03481df007236e26c6c07703e602ec39687e50f821ca4404874501ae032c00e81ad1b1a1d1c0dc82bb0a86088c8778dfc9d631cac3fb878f0e5220243a28727100e1e8c38881f30196130c00e807708b2117c20d8007001a123c03481c1037a124c1e084ef252208442ff8e3699eb1ca439588090fee1d143c780b108b102ce27081f3098613ac00e80770dca1b8c2df8eb101760bc417a80b31cee399c71b82cf0b6612e46e1849719e93ac627080d10986007400086a10d2a1ca439588090fee1d143c780b108b2116c70981b102e205ac1c4839d17c633041ef8c449c27384c2fc8e770a8637f2709ceeb0a86384a0cbc0d10d421a540d8817102d6065c1c441b183e6035c0658077005603f408282bb038206f41e091b8816307cc00e8077001a10840e083c101650076000801d016206c406d80e501ce03740748e3f1c7636fc17f83ff00fa391c20784d91d614cbe6f391a5861a00048d2530d8176475c0ae52fb8dc6444618691108363007400081b10b5949b634e869505ca49b297cc41b084246bc76c521d835a07a49268e3f242b0e1420151a185fe46828d7c08309213ac656480d894bb199c61c864117fd06c6058801d09c6139c0d88eb7012e000406b80b1003a138c97c81b18162007427384d903623aec04b800101ae02c400e84d903623aec1ff840f1d5906c6058801d09ce379c26f84d90dc606c452e867f1d6209c475c8e950c3e19b41df8c349d63007427384d90dc6297433f80b11bce06c417984df09c612fc03b81ad0d3a1a543098eb10c3e370405d81b71d8f2ffc61c864118693ac60008e9b06323ac26e0c72b0fee1e3c39388070f4646dc2ff8e690b4619b49864a5d8162007426f8a5d1b823ae48d38eaa9b833704058801d09ce379c0d8861f17d537061df81b094bb02c400e81b109be035c0008dc114ba3ae41ff840f1d55297600e84e70d2a138c34e86130162379c06b80010c3e30bc2ff8a5c9b8302c400e84e71bce06c417984df097e035c03b8001036e02ec39587f70f1e1d8490e82290bfe46dc13791af1d7106c600e84e7016206c46e0929904e23a026e0c01d09ce136437181b10cfe02c46f384e3097e06b434e86950c260ac456f81b717fe17fc7638e6897ff48a46184adf85da37023d2c66d22b10bb617682f71cd10ac60318e7d1cce17fc90a41b1816206c494c8adf1d0106c6058801d09ce379c26f84e309b212fc06b80cb00ee000434e86950c260ac43d2871d03620b3c73382f725f6490c38241b1836207a46df471d8dca1b8c042849709721c723d2ce8706323ae415b922907fe0cec618471d97f22ffc3238bf6856302c400e84bf01ae01dc00081b703661c7415881b1059e3a041ff840f1cfd06c6058801d09ce379c26f84bf1b8a06c46e1471d816200742738de709be12fc7438e7303630bdc0d842b1806a125c048871d10121e941f840b1803a000415880e501624cb689d8e42a657187c5b2532789b2138c76840b18562039406e80e91b7e01f40738e3b264a0f0406d800101624ca499391811c8d4ca602f82fd01b102c600e84df01614c9e229869d0d2a4bac3098e451c9e) (q (ReplayFast.packedGroup 6 0x4b361418ea688bf34b422f86471a614ac627584530b1e13a400e91b909d64c2c059467781664a6400e807709ce13948c186771d6e3a148ffc3c105e202ec39488090e8a1da48f5c1bf0382002c979518383e607d475f467780ee460c05d867723d60bc475351eb81664a6433b8e7e88cb13ac37285b30b7e11928c1c67709c2139c05982fd25321c9c05888070be61e8c32e866709ea3abc2708e7f1d4e1d6600e8cf50782165460e4677850602ca232cc111aa6353415483eb1d0102c639587f70f1e1ca44048745236e116c0588eb8816700040598465097e1d648c192eb227619da8c1c2ff069a4b4426884cd0786466c43c8d4fa2763b723acc4bf098616b499c446581660bfc00083ff081e2b2400e875908ca353c73a80fb23362b8406c8e73069a0204486861f1ccd353e059801d0eb211948c1834d05fe00041ff840f1592353c7548ead09ba03ec75580d90102243430f8e7ea3070bfc00083ff081e398e5708eac9a9f11943ac80b305fe00041ff840f1592007434e869508a64bac1a686130bfe3ab448480fb01b111963ac80b305fe00041ff801d0dca13ac2d685bf08ca38dc73b85b31aa635344818c090cc2353c31d834c88cb2b4417f800107fe0f642328de71b930d0433047598eb237240f48ad109b2391a6e4c75901660bfc00083ff081e372475484d71d591d660008e630eb207a49968ad08eb3398c0598759069a0bfc00083ff081e39ac17f800107fe103c232913b1d5111968f484eb00020bfc201836d0dca16fc8c18464a3d3000417f83ff081e38f28c1c07705ee00742d98d531a9a191c6324e638166000417f83ff081e37240f48e3c9b931d64059834d05fe00041ff840f1cd6000405982ff08060db403b82f70bfe31923acc00101660bfc1ff840f09b61d647564c65a30602ea3acc0b309ce2b4427282ff00020ffc20787591d512b460fa91fe8eb302cc17f800107fe103c73584e701660bfc00083ff081e3abc05984e101960bfc00083ff081e01dc3ac82ef18ca3aac2108ad1236d31962f985f90cba0cec15b8e8e95a30bfc00083ff081e007403b878d10121e5c23f84971cfe0b3c6e4475980020bfc201836d01761c9c39588070fee1e8c3c787610eb2116c007826e8eb30bfc2f985f90cba393433387168167007400080b30eb23aec07d8ad1097e2b84946890723d52b4605987591d76000456892091d7d2b4605987591d7603ec00e800103ea2b445708de7120e3adc03084dd1d722b3c06c82fb0e323a02567c08123d22432483cde71cda1a7434a84530bfe184c48389091aaa30546ac80d90c760bec6ab8e8106560a945674ae186022b6a568c0b30eb23aec736807709aa135c26d8eb91d6e11b46f384210bfe48423acc0b3003a00043ac84bf0b5a2b42493c4bf003a06b437288791da246040f0892714552b4625f867725a23bb426884cd15a24d0233bc4bf25d60c0433084dd0cee3b8c2658ed88eb31d640599313003a1a7434a80cb01ae136427184e709be4b949938e751db2184c2ff8d55182a356430f83df0c764c1c6328d5712270cec15b475983e602cc00e807700021d645708e631cee39d473d86eb01f63074489891501b20f049584e6383e601dc059875915c211b405d8e6300c201dc0f98ae11dcb1a7434a92cc9d8b07445244e6388da0074000869d0d2a184c9a08e630bfe241c6aa8c151ab20f04375863b1d1a4cfc6ab4e638e5220243b4874503e6007403b933095c3000497583010cc2018433b833d1cea3a2417a82291cc51d660f980b3003a01dc06580d71dca11b405d8727100e1c6c388875915c23b1426b8ee31dce1bac60e83c11d124c8c16682bb056e00d472f80190056088c15e88f3047e023c0b9835b023607340a28df095c3007434e869508a6184c5708e77266e39ea570c1f300ee02ec39587f70ec2035c065801d266617fc60a8d5907820fa43758e8d15c209ba999c1f300ee02ec39488090ed21d1400e9331a5220f0498ac22925e606fa772c1f3016601dc27084db09ca3b6473a8ed108420bd405d872b0fee1e3c22d83f18bf23b92059c0b307e212fc98943f187e239b405980010b5a007403b84e309ce137c75b8de71d7217fc21091b7266a4a7e3c68d3990121e5a1f8c0b300020fc425f84c3098e130476d914887e302cc00083f10b591156041848c87e307cc059801d00ee138c27384df08da02ec3938729100e20243d1879708aa39c47398e7b08424cc41f8445580ee07cc05d872910121e5c3b48727100e1c4434a84e70d3a138c30984df01a2007469c8ecf08aa3b3698a847e9a7301dc0f980bb0e5220243a28727100e1c4400e80011a720f040e08c1501fa000c08185ff00d2373470a4d3980ee07cc05d929f252102ce00e8077016634e499c8ecd1d7e39b475b81f500c2137475c933d08da379c05d872910121e5c9999334a67b000418086610cca0cf42f98e8105de4cea99cc4c509822302766cd3901660074000933d08da4d0403b81f31d9a02ea999c41b001e394c2334ecd89ba1ca44048797003a01dc9998ecd0782307445e92ad26713b3626e872910121e5c00e807725224cdc76653418d3a1a547698ed70c261bac6ac8c1d1aba244c31c83c11abe3a1499fc2fb06794cf600e800125d60c04330866500c217cc19e933d2372399a99ec1f300ee) (ReplayFast.packedGroup 6 0x47cc73441979cfa399c17480bb26764a4c393406589ce035c065801d00ee019475f81b91179019627080d7019602bc03b8599032e0aec1168e2d1cda3a5472c82e900c938b6057801d00ee47f467ac0bb0e4e02c467a88070be61e8c32e866709ea24562ca8cc08b33138406280d7019602bc03b92ef01761c9c05888070be61e8c32e866709ea13c43ac84931d723a5424b849522b2372c2cc8eb4832f1384057801d00ee000473e8e8105d602ec3948cf51012150c29d87451bfe02ce0cb8e8a815f007400083110166017c94c82fd015e12fc22f8e2d12b24b448998de7099a19dc07d80d9122a19344865133a5a20074000888d21e344ec4934e2d88be12fc17e84530992133c33b919b15c221e233bcee31db243c42d4445f897e130c26384c1267245242d492c521e23b3a057c0b305fa000433b845f01660bf494c805f0622007403b81ad00021b9405791b907fe100c202836d070a47ac4ac834d22660bcc05d872b0fee1ce471680fb2336036403e890d03c2187c41a8e4503a23742899c0011d1238e46ff80fb02f6040c06c913300fa07446e251eb80ee193c64182f301761cac3fb87391c5a135c9874e2d9c8e38b470651b9815e117c05982fd2532017c188801d0002469c4ac91ff259a47ac8dc51ff9d76379c07d919b263603628dcce911d023a2437580fb122a03628d3d3270902193c6418e631cae2232731cebb09ae3ada72bc3c10dd63072641c4811dce135c76b464f9d12135c742448189b6139476840af88be02cc17e9299003a00040578403234e0db46418e63069a46e432785ad0901320e05780b300020bf4201838506da117c94c801d00ee320c1a691b90c9e120426c84df1d123b641798e56a37302bc059800105fa100c1c2845f2532007403b8e0d1bfe466c1798e0b1caf02ec8ec8d390e51193e03b81030a8634b4698864f0415320e03b86e509ce136c75485bf1d12383495881030a8634b4154820a815f117c05982fd2532007403b8001190602bc6ef80bb0e5220243cb91b9260a01dc059929905fa117c64180af1bbe02ec02f801d0002395c8f5c3c1183a227437580d901f63b9a057c3110cc2199457080af0be63aec97c82f12421320e22f80b3253201dc6418ea91bbe02ec8f58ebb09b23afa8f5c72910121e5c22f8ea901664a6400e807725e6228c26c84df25ca476476c4ea989ce136c7714c8388be02cc17e9299003a01dc0008c831bbe02ec39488090f2e3aa48dcce811d76379c8cd91d91d713aa603b80bb0e5220243b48745003a395c1e091ea9caf007491b9290990701dc26d8ebb23fe3a2222fc0b305fa000422f867783e64872232c5ad2305117e23280b308be19dc8d393131d5d19de2328c830166000417e8403070a0db41ff91a707b2117c2759299003a1b942c78ea90b7e379c958866118120cec48682a5109d119622f80b305fa01dc00084651cae02ec39388070ede1e8c33b91b9259a3afc89d8eb6a6372b3c75c52cda532007400091bd8b5a22367698e8d1dda13741e0888d1db946e696291bd1da519de03b845f01660bf42328e5701761c9c40387a3253200748dc8677259946e622f80b3258a4c6c2d98e4288cb117c23291b8a60b1ca4404879701664a64000921f8b5a228e00e80771dda3a3445191d91db946e6059929926263afc00e88bda3723a32232c45f01664a6400e807708ca377c05d872910121e5c33b8e811bce476475c8083260919de39687e50f82163c0599299003a22f43758c1d0b3e0f042d98e3888cb117c05982fd2532007403b86610cce19dc2328e3e91c7125c47144658b1e1194876467781660bf422f86650be6198433392990b1e13ac00e80770dca16fc33b91b91c7119de2d987171206487a22fc0b305fa4a64000867707b2100c8d3921d06da0e1422f8d291d520d32987ce091c5a390a754c0771cfe0bcc05d872b0fee1ce4701928902f638f2694c4e51d51117e33b80b300020bf4201838507fe10141ec921d234e4a6400e80771a520d3422f848109be320c17980bb0e4e1ca440388090e9a1e5c2d185af23b23914705817b043d476621092aca30f1164006842102c2382a641c0b3234e461a240c4811d19117e00e80770b1e320c17980bb0e561fdc3c791d908bd34a633b80b3234e139c75786770166000417e8403070a139c27586e50b7e0f6490e9299003a01dc6418d2901764ac41548d5d1a9a165469652b1983a30442ca8c069a53138433b80b300020bf4201838507b2487439587f70e7234a47228e0b02f6040c2a1815c9a531cac3fb878f0e5220243cb8727100e1c4433b80b300020bf4201838507fe0314065801d00ee10848db845908fe17cc2a18493092e197497b8dbb06760292641c4eb0dca16fc71c8dff0b66150c6944677a56219dc0f9918309c63ada33bd2b101664a6433b801d19064b367408eb71bce137438cc7191d71320e05992990cee377c03b80bb256213ac00e86e3190648dc96683c1182e307431d867b18314b3674684e31d094ac605992b103e64b32958c0b3253219dc6ef801d00ee02ec958872910121e5c9878ebf1bce137c75c842126694c3e05992990cee377c03b80bb0e5220243a28727100e1c44958801d25e60f04985c1c1000601aa979d2991d1a137c39587f70f1e4a64948930f1d0d4ac633b80b32562))) (q (ReplayFast.packedGroup 6 0x1ca440487970e4e201c388801d0dd6167c32b84ed1d99190e0578081060639a417c81f3003a01dc06b84e305763a8411186eb0fe613d66ae86391abd02c603284eb015e0004058830d080613d43ac83791a5113d605784f525f60004186840306da01dc27384e51ce23b4c17481f5246a02ec6bf8e8489eb3a6427292fa8163019427580af003a01dc05884f525321d641ee84e709ca460c75b8e8501760f0439488090e8a1da40e0800b21a513d627580650162000427a846500ca13ac05884f5015e007403b80010c863adc73684dd1aea0ba475c8e81017608a43948e531012199432d87450f2e0324061866722b20af416182bf1b96396402880a50142124c0e68483054a06fa321c4eb015e1b8c3418642917b00046ba464380ee13ac03280b105d602ec39488090e8a1c9c4038711117a019427580b109ea198418381b889eb007403b80cb01ae139c27291831ce23adc17a80bb0e4e1cac40387f70ede1d8427a85f30cba199c8ac8325057a16c415b836d22c23a1227ace7115aa190a058c0af00ee00043718e951d3207cc2728d75258a39f473491fd0452394c341865a80cb13ac057801d0d3a1a543718453016219fc03282710136184c3ca83271cd217fc036d15f1aa90196032800108ca02c403692991bbe007405784eb0dc619fc379806500ee02ec3938729100e20243d1879709ea379c740866d23b2243c2788deb1d7113d6058806d2532377c03b80bb0e5220243a28727100e1e8c388801d015e13ac371867f0de6019400084f5117b0f0439f44f59d2219b46af84f50dd616bc2d48e8c80db13ac05786e3016219fc0328453003a01dc34e869508da184c03680bb03e6379c3ca8e9480db114c34a869d0c2611b427586e30cfe0004393872b100e1fdc388878f0ec236342d6878b0f2a1d1c02e806c8f2b19b4193406d800239ec3a3806b00da00140b9826706da05ba3c5c4530d2a1a743098e951cd23a9475087738dd617fc6ac40b180ca13ac05786e3222202bc27580650eb2000423280b08eb31b8c76440b180ca02bc03b800101624bbc05d87270e521cac40388090fee1c443a2878f0ec21cfc1e08e6d26764584035806d0be60db400381730cca1164067815702de38120cbc077015e4bbc05d872910121d1439388070e220a7400e80012542226c0e080fd0006040c0348dcd1c0102c60578197016247f41748e6c8163065c0328077017606e4880830712d602c20dcc07701761cac3fb87610e5220243a28727100e1dbc388801d1cce3a0499d806b0be6000c002865b0382099c33383db0649065e0578e951cfa440418384071c5a3a82032c4eb015e007437180652532065c138867f0de606e40f991831bce3a0426f866d077f3ae430f8d5a8373007405780652532065c1388ddf00ee02ec39387290e56201c40487f70e221d143c781b9077e1cfe00e807726151bce9508ea5182e30742ccc63b183106e627586e30cfe3a0473e8e910cda357c6ad86eb0c8e3a348db84df1d0d065e03280d70002139c0cb9183242a471a0cbc4e109ce019494c80d7015e0074000819707fe100c202836d06f20e140dc859905ce129c69682a9180d1666057807701761cac3fb878f0e72461c2538eaf0de64ba2253cea10a8638020dcc4531d1a3a1c6ff8421236a150c39f879508b1065e27084e7018a035c06580af003a01dc0cb92ef01761c9c39480b1100e20242f987110f461d1432e92f70cce13d4278849303723b7475f8497078237540df81cd014506e639587f70f1e00743ac8eb90842245422c419789c2139c032929901ae02bc00e80771d023a3473e82eb19e9019622984eb015e007434e86950dc6019433f86130562065c0f98de7064e19b40dc8e94864f357c6ad86471aad06e673481b90bfe1c0a0cbc0af00ca025c05780650562065c14e80770176114c34a869d0c2613ac371867f094e0c9c73b8e6d1cf6137c1e08dc106322ffa253c29d015e0ac400e83271cda395c73d432780ee02ec39488090e8a1c9c4038711003a06b499d806b0bfe000c6f392b503810bb674a8e571d490ac623682ed0135065e37180af01ae032c0d684eb00ca0ac415b82bb045a0b8c017845300ee02ec39388070e221e8c0cb832709d22b7c9054327891e124c25384f10cda4992158c4530d2a1a7430986e30cfe0ac474841979cd24af4752822521dd019606b80af0002139c03280b703ea460c73b8ea107fe100c202836d032e4a9c746419781ae032c15d82b704460af48d4406589ce035c057807700020194201836d032e39dc75082e9017635fc2cc4197815e065c14e83270e2b49ac1778e68864f065c00080d700ca100c1b683ff080a1384057807701761cac3fb878f0ec20c9c37991611ce51bce03b80bb0e561fdc3c7872910121e5c39388070f46007421091b7090a17cc32e925b0cce0a9427a85af25610c9e06b8e9b08421164749854324ba38020cbc0d7000201941ff840509c2032c0578077032e0aec15b802b044608b415e85990de60ba47398e51007201ac3888715100e1fdc3c58773236e0c9c2f9929a8de7035c06880af00ee000474d92bd084200e40358711100e1e2c37984590022150c29d81011c023a7c6f2819102d5166606b80cb00020ffc2028197056e0af405d872b0fee1d848ad81b98002035c201836d0196) (q (ReplayFast.packedGroup 6 0x131c03b83c1182e070400582ad0586128c00180a9924639ea001c4c700ee00741e081c1000603f444d8c1d0002458456a806706da02a40b981690171033e0368007098e01dc0dc846d016202bc00e8001019e3aec75b8e631cda3a0403084dd15ae3ae4061846b010202ec39488090f2e17cc3f98223001e0ae423f82bd092645643338508819f01b400384c700ee06e423680bb0e5e1f0c3f3872d0fca1f04057801d0002033c73d8e711cce4c4473a806109ae39dc56b86eb077e167a067c06d098e01dc0dc846d01761c9c403876f016202bc00e86430102086c27a80cf01ae17cc39f8e5b0152357431c9159057a119c01782b88153191c32080a9182d1cfe2358ed68c8701b40dc80b1015e0074748924108de4c1c44686eb082e4b2c71c44f5810202ec39388070ede31943f9836d044616c415c82ed857a0c7210dc081043602c2036c007098e01dc0dc846d01761cac3fb87610e5220243b487450e4e201c38880b1015e007422982ed00da13d41e08e6d2492379a27ac6950d3a184c00e8077182e307444e81c1037e30540058101039a191c1568df524ca0af416180571bae119607a80a080db1a540dc869d08a6184c23684c70162007403b806d1cda3a046f380810bfe35543f98d59044618ec192c2b9057a4562036c01d0372131c03b846d017601b473d8e67064a4c4c99b8e76864b035c951406d803a02bc00381b905da1a5434e84530c26131c03b846d01761cac3fb87610e4e201c3b780b1000213d4321808115ae030c036866722b20c9415e85b105720db4111826680db1a5434e84530c260074036801d015e001c176807701761ca440487970e4e201c388926509123b8421084648c87114c74891410bfe30541f48d5889eb0074057800703720bb434a869d08a6184c263807708da02ec39488090f2e02c406580d709b2135427a821b8576086c15b44f59d22228c2ff91f885db1a5434e84530c261b8c73a867f1dce01b62ff806d1aad06e626380af00ee06e417692ef01761c9c403871109ea190c75b8e6d0452394c2d392811d69190e03b80bb0e5220243b48745000e1204058801d0782307444e81c1037e002c0e682ad057a0b0c15f864301761cac3fb87610e4e201c3b791611ca60f8c94e44f5800e131c03b80af05da4bbc05d872b0fee1d8439388070ede06e424080b1003a39d475d822922c2394c1b6865b0b623902176c007098e06e424080af00020bb46ba8e8085db0bb400384c70372120405880af00ee0bac05d8727100e1dbc45e92411cce13d43338d7d1c7113d603b80bb0e5220243cb800709020074330865b0186394c284800f12b5131e0f981e91c7d06e60dc84c7015e4bbc058801d00ee02ec39488090e8a1da427a8e6d078222740e081bf0016073415682bd05860afc321cdc32432394227ac72b0fee1d8439388070ede136c8b08ad506da17cc2fc865b0cce0c942d88ec0898f02bc977800700ee39d475d822903e60fc43f941b988a602c417684db1c0e49b474081f30371119623f84930a110bb605880071cea3a2475d82f501020c1c15d82b703e6086e11182bd043502c605780b1012e02c40cbc3d9015e18dc99740b1800e02bc74e80771d2a07cc0588ea505f202ec396872f0fca1f0c3e087e7032e3a6426b80611d2a3a9417c81f3003a00049898ea105da1bac73e859f15ae0efe2d780c321ca199c32b85f308d5065e0578e9503e602c4003801d032e3a743c584d9262502c60578e9503e602c40cbd299032e39f2058c007015e3a7426d8e9503e6007403b800123fa39a405d872910121d143b48d751cfa4a8498a4007800e130c26384c12672101c8a4406587820dbc5ae4007815e02c404b84eb015e1b8c058867f00ca007400084f50c86001c94c83bf08ca1bcc8de44658162001c94c8ddf00ee007403284eb015e1b8c33f84f5077e07cc05d872910121d1439388070e2206b439f40078c86000423280b108da13d427580af0dc619fc032801d00ee001c6f38e6d077e19b43ca80810be645643f982bd2505001e058846d00ee02ec39388070ede13d427580af0dc619fc00e80070cda357c60c80a987be0c92003c915010202c4236807701761c9c403871100ca13d48a48e7b00d601dc05d872910121e5c3a2801d0066001c0018005006a11fc0de821b1bae124c0e682bd01512456058846d09ea190c00085ad1229190e27a84eb015e1b8c058867f00ca007432192991bbe0efc0f9896a877f379c75b8e810cda13741df496b80ee02ec39488090e8a1c9c4038711253213ac05786e3016219fc032801d035a25ac271888d246e1cfa4b5ced71d0a19b41e08c188c8713d427580af0dc602c433f8065003a190c2719183003a019405884eb015e1b8c33f84f50c86137423680d7019601dc4b58de71d7219b46ad91590c3e0af456fc2b71d0125ae00e8065016213ac05786e30cfe190c27180d70196245415d82b704460af410d8e7b0de639da10dc07701761cac3fb8761003a456c10d8266922b01dc05d872910121d1439388070e2213ac05786e3016219fc032801d035a2234379873fa56a1cfa379c66d0dd6357a321c69d0d2a3b5c309879489eb13ac05786e3016219fc032801d1d2a3a6475286f309ba3a6c32193131d421bac27a81f300ee0be405d872f0f861f9c39687e50f82) (ReplayFast.packedGroup 6 0xc00080db1c523b748b281cb1c1603f4083854325fe37ba240d1650396382c07e845f86de26f21f8c41f0602000c00086e509020fc494c8e891c3a117c03f914f0396041c263932909eb03cc0f244c7800638748b28dff00fe00040e581071bc605dc01b81c709c2139c27283e11d1a11cc251c47d00d3150c03484590907465c388441f89b62b820cbc0030002388c740807f032d0fc62408301000600041f892eb0cca198403084530be60cf49208e891cce01ec26082f5227602bc99d43f189020c0400180cb09c2139c272841f08e60f8405782f507e1120606e80e926450fc603d84bf0602000c05d872b0fee1e3c06d8e2b1d520fc48b291f51c1911ce00180011c4e065c742441f8006000470d81971ccd0f8600180011c523a1c0cbd1f70395036e00181c708ee0072057c1f703f638448b28e2e803b01ec00380bb0be61c9c32e88070cce498a003c07b0e0a46da001c00301ca039c71d8007000603948f440078006039c0728e3b032e000400e800301ce03740748007015e1a7434a841f00be0bf48cd80db1bce47fc75c84d71cc6187c76086090bea355206dc001003a000c07380dd01d2001c057841f05fa466c0cb80db0782305c44e932909b211cc72b83e088e7000400e800301ce03740748007015e036c20f889d2652135c347869d0d2a1b8c13e82830bd63bbc30486db1826305430b8c1a883f065c000801d0006039c06e80e9000e02bc20f8dcb1bce460438c44659cda379c34e86950c263adc2ff8d54883f000400180db003a065c1e0889d113603a400380e701ba02bc14e841f01b20ca41968a89079e2f3a20fcc1d182e1a7434a84d7234e184c60a8647080f309473d41978006039c0728e3b000603740729324815f1a7434a8e9d1d763b9c99183c11cae305c60e8ee30c3e191c76c8c1509ba137c33b8612814f468c3c64007800e136c5708003001f039c8fd4007800603a406e80e701b600740008e9d1d76374c9918301078201f444d80d9000e0a0c756400789ca120434e86951cea0fc43078c14800702bc0018097032e000e00180af003a003c053806d000e0f0460b8c1d0c9a105c727821b88162f3a003c003014e001c9468de709ba134449340a7801e000c25f80010436029c02f92c5061646542038eb709923ae2203c4bf0cc200048ca801d078231a460b889d08e603642808bf2814f000c25f8001014e4b4c1dfc5ad1d7d029e1df80a7001e02bc00e80010782101c20b8bcf08164cb2203c407003a003c1e0889b014e02bc0008e77083e2d7405a836f082638441d9816e883f0f0400e86a10d2a0e241cd8bcf0816392a203c00f0782007460e80030b36301a1dfc21b014e003c001801d035a1b9426483bf1d7238fc8c081e11b96074451543bf8006133c2648007015e00741e083bf1d4626e21dfc29d0dc63b748c082df1baa0b0c544421b801e000c00380011d76086c76884dd1db2132c1e1421b815e000c25f8759000e13242678ed91d463b8a053c003097e001c05780011d3a029c1858959232a132474d40a7815e3a5400780030002029c74c91ef099644ec75040b58b6202d2053c003000e02bc26484cf1d363a8c750400f800612fc00380af003a000400792d100da029c05c84d1099a43c446041b9881602d205cc0010d421a546f38e911dda020418185a90b72105c7278ee90816061c05a898101630e841c440a78006001c77384d1099a249c26e8ed880db47c4752400f800602bc000800d1d02003c92084cb080e3a32007d30124f1003625f8d74800702bc0018097015e4694001c0b1000e02bc00e80770002131c001929907ba02ec39488090e8a1da43cb806d0172086c0dc8ebb1bce3adc26e8eb9159e187c9568483001a003c24981bd055e073415e82c31b9603d405341b9a34e0f7426380770782305c44e81c1037e06e40058101039a0ab415e82c3057e128c1df8e570c3e4c84446421b817201b400384c700ee02c4057800325320f7405d872910121e5c39388070e36007410d8ebb1bce476475c80832302135452a8dca843702e40368007098e01dc05880af00064a641ee80bb0e5220243cb87690e8a007400083c1113a07040df800d001604040e682ad057a0b0c15f81b904360efc72b921e877f37d46eb8e6500aa119210dc01d0782227460e8077018a136426a88a325661bac0508df500aa39920dccc1d182e1b8c33f85991dcd02e60368007016202bc0019299003a00043718e911d0239fc05c91a70b5a2234375867d1d1e033e3358d5e817302e400192991d0201b4057801d0002033c2d884170169033e94c837d0b5a191205cc0032532001c7448e8100da3a442638077016202bc1ee80bb0e5220243cb801d09b248dc451406d800e131c03b80b1015e000c94c83dd01761ca440487690e8a0c2c03680b91d76136c33292c50be6484c75b40b98616017c00380af003a01dc00083c1113a07040df800b0202073415682bd05860afc05c84db232a199406c8c690be603d496287671b9d02e66f88dd31cbe1d6402a80c5014101b618592991d12136c33292c50be6484c7424003800e131c058801d00ee06e423680bb0e4e1ca4395880710121fdc388876f0e8a1da43cb876100da033c0018ebb1d6e39b46f384dd1d722b5495685f3083e169c75a4003803a001c14e91a708da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24561f0867709ae3b3a45ece2b09ae389a32bc0d70196000c0e3800109b24b9426f8e2b1db2072c30f802b05763a2204cc695003a1a7422986130072035c00180010132466c7738e2b1cea3b8c2ff91650dd63834240c5431a85026600180af003a11b406b80cb038e00043508695013245940e58391005603f408382bb07c203942398e4f0c3e3912239c6950d3a114c3098e8d0e0a120204cc4bf01ae032c00181c71c66386c714927300f60b3c15d8dbd04460374877403981ae0344065801d0006000434e8695013211cc05788bd2532499c01c9165039600ac08384c70cae137430446578be64a649338003015e03a425f81c7122a01e405d87270e5e201c3e187110fce249c30f88c11dbe1bac3348656924f03a470a89238b3237d248ac6e309d619ec7488e8d1d1e1bac3348ce8917b000c04c8473015e007423688bc88e7035c0658003038e000498c913b09be11cc30f8ece917b03a425f80d70196000401c9165039600ac07e810705760f8423784dd248239c47048ded00f20dbc0bb91d287c312fc00181c707c201e405d872b0fee1ce4451861f1ce6382c3228dee914738546fa86451cf50f8625f80d70196018c1f08e671bfe01ec1b780bb23ae35da01cc0e9097e035c0658003038e389c71984dd24e638a416682cf056e01ec70c8dbd057a02ec01c84972462024a44dc0e9097e035c065800707c222367058def0f2f01e406dc03702ee462a04cc695003a036c8b2806901a2032c00081cb00561a7422980d70c12131a034c0d7019600040e5802b0576041c07e91650006071c3508695072201a426f80990f1707dc70a8e0b0153187c6ff4099a4ce03a425f8003038e0264382807901761cac3fb8739015217fc70a8df50c8b0dbc6a0409988a61a5434e861301d212fc06b80cb000e3b8473983e11c1637bc1148079013101a68b286a10d2a0e44229869d0c26035c0658001039600ac15d9267020e03f401680e909d612fc00181c7015e13a4247849307e601a4322807901761c9c40387a309e213bc2d9878b0c72393a3c5cd590b2a34aa1f9c003015e114c34a869d0c26499c7768e8d1cee38446f980790bfe08a404cc36f02ee47445de4069a4ce03a400181c700d21c1403c80bb0e4e1cac40387f70f461e3c27783f30b22385404c8e7a8e0b3a442ff8e6680d3114c34a869d0c26499c074848100f201a2240ce911cce37fc1f8c6eb06de2ef206dc4eb0006071c71980db2532387493984df1c5e1bac1dd930881b7000c71982f908a603a425f81c70d3a1a543098e1b0bfe0fc493984df1c5e036c75843f180060b3c9108dbc81b7000c7198e1b0bfe114c34a869d0c260be407484eb097e02bc2748e2f0dd624bc034c0bb0e4e1cac40387f70f461e3c576401d800600043728301083e19dc00e8e2300fe453c0e5801f020e0fc400183151c4601fc00081cb020e37a40bb927d097e138427384e51d723afc75b842100d1007620f830100060004372801d0e0a007406d841f000600042cd878b09024bac3cb913b2671120618084810cc11e5e180801d0cc219942f980db083e19dc00180010d421a54975806122760cf419880af016a0e448b28e1b0f2b0bd4978478b86021984229848125d5166e37286e300fe01f40418dbd0972238c714448180020d0c994401d81b6107c33b80030002032c25f84e109ce02bc2cd801d1c563aa476c9165039601ec70680fd0a8634c460383eb0901166e00184e7015e139425f80cb083e19dc180847300f20bc405d8727100e1c442cd401d8006139c05784e1097e032c06d841f0cee0c04000801d07c238a476e807905e245940e58e0b01fa150c6988c0709030fa4105401d89024a6400184e7015e12fc06880cb083e19dc1808001003a45940e5802b01fa041c26385f3236e001c3c882f10fca3a346ff8de30e761c662a192fe898f1a8434a827b05060e2a00ec4812532000c27380af097e0314065841f0cee0c0470e82f1003a001c2498495092e17cc7128dbd0cba014c19b80a48903000c27380af09c212fc065841f0cee0c0400084c71ce60f847148edd05ea01e424044c78006139c05784bf01960c0400084c722ca072c01582bb0e320bc439fc2f51ccd1c66210807b083e19dc00380bb0e561fdc3c78e1308b1131e00184e7015e12fc20f86771c360bd400384a38bf238c206dc41f0cee0c0400180010dca036c711807f229e072c00f810707e2000c18a8e2300fe00040e581071bd205dc93e81c7097e138427384e51d723afc2518eb681b7107c33b83010006000437284c701b61c1671584f580fe453c0e5801f020e0fc627a80d881b7107c33b84c70006000437280db07e24b14713807f229e072c994810709e90fc620f8677098e4bac26e80db0602198433285f307e20bc403c800300023b6c057933901761c9c40387a30e0a4cec73947058cce107c33b8003038e11dc27840db8602107c33b84c70cc2199c33285f307e20bc403c800309864c4c05780bb01b61c9c39588070fee1e8c3c791e709e238bc76e849300fe123233bc0e501d2391a263c00309ce02bc27284e1097e032c1f882f100f2107c180800101761c9c39588070fee1c4439c859b098e38ac75491650396383407e81070c87150c97f8df08b37000c0008e2722ca072c70481071bda166601b9302898f) (q (ReplayFast.packedGroup 6 0x26470f8e291c4e386c03d84cd006644ec057403381ce020400181c701761c9c39588070fee1c443b080331bee0dbc63282670c72088c192403381ce000c01981051bb648ec0c08e16806701840408003065623cc0338e19006600ec116803108463892195c00100c2373201cc007003a000c0e38039253202648b2800f01b61e2c04c807f0002072c083916524ce114c43c834506562234743432b800216b4933807b01761c9c403874d0e22000c0e39165015201fc00081cb020e453c0e684d90656187c93a8e4f081608621a2c09900fe00040e5810701fa459422988790006071c1a2807b01761cac3fb873901520f8430f874725fe37d21f0cde30e323a32054c0a91c290d167438e0b1bde3b7403c81770a864c3206dce9b1cfa187c7524039800e0074001846d01b600e405784bd00d2195a01cc01d000e11b406d807f0002072c08380fd0056459400782410b5a001c236801d01b601fc8b2800f0002072c01580fd020e0904229887907e602ec39587f70e721bf4003801d08da036c8b283f300fe00040e580fd0d421a541c8800f08a621e401c8345250a0af41f043f38d2a114c34e861300f63b847058edd0632150c47c43e188a61a5434e8613125a456c8ac85ff24520f6c63243459d364b0c70084a700f6082a01cc0db00fe45940078001039600ac07e81070482114c43c803908e6120403c92d88483035c15d83e081b7114c43c80031c6638a470d848d0bfe01ec0018ec31c3d001e00e80030002001c06d824100be1d6418592c51c4e01fc8a781cb01b2041c45e4241800e12f400380010b5a0074003834500fe4594000914f001e072c00f8107125e0c1c8fe83f31cce46b46fe8de11cee01e40bb824123150fce00e800701b60d1403f91650002453c00781cb003e041c4978307005a47f41f9871708ce1d9c11480790be6394c56a84cb0eca38446f987c306de05dc8f1492f80021b8c33080d9117a1a0a38bce090e2e37b245ec6e511790fce6f187171bfd0d168fe8003000238a470d85ad000600046ba8e1d045201ec70f80e7015e38bc8f2834481b7001c00e80010dca0fcc03f914f0396007c08380db0eb20c2c06c88bd81ea079206dc00707e6459425e801d001e01fc00081cb020e47f406d83070072226e73987679c1637bc38bc36f02ee4b6a25ec003000216b405740398842132403d91fd00fe00040e5810701fa459405d87270e521cac40388090fee1c4437b87390ec200e425e86fd9bfa378437e92fe897b01fc00081cb020e03f48b28229002200dc6ec836f22c100e603f80010396041c8b2803887e7001c00e80031c3e38a4175807b07e60c2c33285f30ece12360f68e1687e700740018e1f000216b40018e1b00f60bac0578e2f15ce38c206dc45324dd001e00e80030002032c06b84bf09b6139c2728677015e001c8b281cb0056041c15d83dd07e63b3c7048ded00f6036a1f9c01d01ae032c0008007039600ac15d83dd020e459400184e7015e136c1f985f309190f7697783dd1cf9123644d8e891db23a7403c876687e71b8c19ac6830cb90cae33b80399bc616646ff40078006139c05784db0cee139425f80d71c3e38a47158e2f1c4e0bac03d8007017617cc393865d100e199c3d187171c2d007600181c70002007401c8e23062a379c03f81cb24fa00b40838de902ee0cac03c82f30c3e3ae424884bf09aa137c33b8ebf03f2462a195c039032e0bec7404039803a000437286e300720cac94c82fd09ea22f404c84eb0106123424884bd26510cae01c800300020fcc195808309ba1244713802d03950cae1f9801d08da00e400086a10d2a0cd48b284f5072216b419549279c2a3a4473d81f706de45e445147638ec64582195c2fb00fe00040e5810701fa459400181c7015e12043279241118239cc7058def04521bac1b7817716d6056c152873b14fa1f941958763178618e4137464f80fe00040e5810701fa459400181c700f6133430f8e671bc637fc0bb836f02b61cec3f2872d0176039471c4481800602bc03f80010396041c07e91651d223bb4451807925a21cec3f2872d124e02ea19ac0030002389c04c806101020bec15b833501b10fce01c80010b5a1a5400e869d08a6184c23680390006000405783f308de020c248802d083644f47198e2f063e1344375845b125e1e3c3fb872b0176037433b91811b790fce34a801d0d3a114c309846d0072000c0e380010d4221e41f9864f22ca13d41c882fb08e601e4496861f06323b7470586eb090124b603f8001039603f48b28003015e38543a38e7b06de082c493c0e51c9d193e34a869d08a6184c00180011c5638cc70d8e2f013203ec37585ff01020bec49680d887e700742298879000602bc2368039038e0004350869501d2193c03f9165039613d41c880fd020e0bec23983f300f202ec39587f70f1e1ce46c688a30a864702327c0e908a621e40018e331c3638a42ff800689eb1b9427a409980064b5a01cc003038e000406b803901324a644ac8c830c9e187c4938ecf09ae3b624acc0d701a2007494c88bd22ca032c00081cb0056131c34e869508a6182248acdff22fa38e245ec003038e00047158e33233649ca04cc0030072195c05780d7019600740e3800108da026464188bd22ca072c01580fd020e0aec327861f122a249e26e919b1da1) (ReplayFast.packedGroup 6 0x1c04c80968007003c00181c72486187c9284099800e000418683ff080610141b6826b007701fc00081cb01fa453c0e69165001e00ec8be81f91c9500ee6fc81ef1c2100e6004800f015a02dc00380030002386c70f803901022b2c18282bb057a0ffc201822322fd00e60018e29001e02b405b80070002026470e830d07fe100c202836d2206458c33387650cc219743e184db09ca17cc3c98e2b236e389a00ec4e725d5003e0038001003a003c01c803b00d301a4138403b800e0074007803900020c24201838506da0ffc2029299010600ec8a781cb04da13d40e680fd09c22454179834c8077000400e8007001e039c01c400f800e000407280e92342003a01cc01d01060004004803b039600b424880d7097e1384158803880770074019c009000e000c70d8e1f05d200cc04b401d800e000c0e38001003a4a6418483ff080610141b68385048219dc97e803b00fe453c0e5800f039a03f420f89150c3e0d32120c007003a00041848403070a0de41ff929904821064139807f0002072c07e914f039a001c92c840306da0ffc2028003038e018c37284f5220a46cc48a81e505e60aa4151834d12da253420f84e7013e0cec2df896912ea48044b74273800e00041ff8003038e026470e82e705520a8c70f841f04e61984604833b108909ce7158e171bee1b9427384e51c5e16fc8e28e268483001c00e80010612100c1bc83ff04821064136c07f0002072c07e914f039a001c92c830908060e141b683ff080a4a6402f84f5220a245406284bf00f2462405d8ddd006e09ca120c007003a065e00080e78612100c1bc80031c41007600386a10d2a007401d9165001e02e693492c1081e0e3201dc0e50006385a00ec00700021a8434a801d05ca0ffc201840506da00ec03f9165229e072c1c681cd005603f420782bb0e2a245201dc00700020b941ff80031c360ba44d88e1e803b00240038097007612fc00e807f0002072c00f914f000e4964004830d01b222f497d403b800e007493d803980fe00040e580fd0056453c0e69165000e0ffc20182bb080a0db4882891500f202ec393872b100e1fdc3a687390432056c6fc401d8012001c1ec80031c3e38a470d801d099a4cba00ec0031c5201ec0038001017648d439580991c3a1fdc18687610bf90026003800300021a8434a82ff07fe100c20783130719001e0018001003a001c7118e95062a01fc8b281cb001e00ac01680fd020e002475c84dd0922123c75b80d7097e138426a84df0926065c15d8ddf1bce3afc03c81f905a202ea004c003000e0c54711807f0002072c0838de902ee0074007927d038e01ec0048e6d25323a041ee861f1bce00ec01c918a807712fc26492c51d6d00260018007062a002401cc1eb1c7d002600e80071d2a000c18a8e2300fe00040e581071bd205dc007923b0e22201c39382e900f602ec25f84cb077d001e00e80030002001c004805f25320f74034803909ba020c237800300021b8c01d914923de389c92080e7039601e40168491091e12fc26a84df092602ec768867f11821c9c33686f30dd6201c6a387a30b2213ca01dc083000200ec05c914f0396003c01680fd020e124424784bf09aa137c249824104da0b4405d80791bfe117474642d18e4e1cac40387f70f461ce41688e0d0c863b8a168c66d09e109b67488e150f2e37d2120c1cd0006071c7508e01094e379473e8ea50dd631fc01b817700f20a949458acd013e371a05cc0030002387c6fb91bf1c66039c26880bb0e4e1cac39788070fee1f0c3d1878f0fce02e48d7841b08b2150c2d68e2e8077000c00091651c3e46fc71980e709a202ec393872b0e5e201c3fb87c30e221e8c3c787e7017246bc01684251c4a00ec8c840b9800638cc2688e1f01ce1b8c26a84df1c5619fc71786550de501a602f84e1061645d43ac4009800e000c0008009007346640574009803a47f400384dd010611bc0018001001247bc7138e7101ce45940e581070e2d002600e800723fa00cc04180010d421a54004916503960e44016849100d2135426f8e0d1cea3b9c771836f0dd6150c5d74009a3fa00cc23780031c66387c70d831f09a2039c99d8703001209a2019c4dd000600042709101235e00b4212913d1c4a387c7138e1b1c3a00ec073806b0e22201c3ae84a315a9001e00181c7000e00cc94c809922ca1e2c00380332532026403f80010396041c00e800f22ca499c01c8e0b1bde3a1c01b817700f209cc05d84bf25a216b476e4039800e00cc94c809900fe00040e58107003a003c8b2926700f600e405d84bf099613348ae40398006071c94c80a90e4e201c38880390c3e16646f140398e4e201c3888922806700e4003801d00060004236803322ca02e40fb80af2276382205cc01d000e00e4236803300fe00040e58107001e459444d800708da007401c803300fe45940078001039600ac07e810704821a8434a83910006071c192829d04da01b426584cd08f6130405c8ee684db4a1403d807f0002072c08380fd001e459405d87270e56201c3fb87110e72228c195826d235a37f49818de084db01ec05d872b0fee1d8439388070ede1c6c15e8003038e0c848ad86390b621fcc1368477000a08941b780931bf60b446dd432b9c0237943228e68864b01fc00081cb020e03f48b2864f124d00ce00180011c66))) (q (ReplayFast.packedGroup 6 0x1a540dbc28f071205c2059c0011b3e36bc6ce8d9305ea00fc24b80e3015f4aac04940038d3a1a54001800f25ae07cc8c18eb91cda3a046f3913b0c3e184c75b84650bfe06dc617400f8166388c00780ae8167460c007d13b0039000e8df80010006003c96b80b304da039c350869507220f041388e731c163b841b78b6b0dd6353a138c3c108a61a8434a8391054609c41898c170152187c1b78e7a8627114c15185ad05a10c161478e0284e3138c13842d18af225e41b78e7685470f045ae8b650af2187c98e8eec84db000413680e781ce369a136c695001e1a7430980b325ae1a840018391078209b47398e0b1dc20c641b78b6284db02cc00792d70d421a540018391000e46fc13685ad09b20a8a158c36f1c123854054847485470f0443c82a305a239ec73a82b11c6d0b46114836f1c1237e47068e15015217fc07683ec85471a5434e861316ca2d8c30f8e7b184a3b5a059c00f25ae1a8434a800307223a047338dff1d220dbc034845322763a340d786eb176901a634e86951d0a184c3828065877a2d8a007c6a10d2a000c1c880010dca1b8c180841f001e071c7118e291b32386c70e8df71c56016c07b836f00ca139406c807d00d2166a032ce1b1bee0dbc00e8e271c5e150c1dd8b5a801f000c00780b300c2114c272913b083e0c04350869507221b94371806501ee036403e84b905463ae42508ebb11c6372a151c3c110ee2274454889912f211dc1b78e7281671a8434a8391000e46fc00e80650166039e1478ea681670074975841f078212fc37285bf01ce25e405981031ce63b3c76e819708bd039e5ae92b11cee0dbc70840b3897e15e44bc8e771c963aa4081836f01da2d7c05d87290e5620243fb87450e7206ec108815a80cb1a8434a83910002367c6cb8da724e20192007c41f06021a8434a839100021b943718da11d023a1c7338dff00b603dc1b7800f09ca036403e8889110601a625c847710fd003e6ff801d1d0a3a342a18579174d000e034800325ae02cc151913b08a6039c07b805d000e0b4475c8e3f0942379c567861f01b2489c0078a4703a2372a168d13b08a64b5c8df83c105a20c1472288c125a21bac72b92df22e2495405d800f01be3742182c3c1227603dc02e84cd0c3e305c4548579190a036472588090e5202ec06f800f1ba90b461e0913b08a603dc02e8e4f0ee2227406c9227001e282c0e88dd684e73bb4372827285471a5434e861301ce03dc1688eb91cda3adc6f389070bfe187c15142d18d2a1a7430980f700ba0f041688e731d9e3b842ff8bff114a0bce19780d885a316b4136c3c104da187c61c86eb18e909b634a869d0c263b5c776857904d909ce2df82731dcd02ce0348003097e001c8df8271227613640598e731d9e065c8a68ee081671a54001869d237e01a407382712276184c26c858f018a001c0598e6d1d6e379c2ff861f08ca0a8e61781b3244e294a059c3c1016622bc1e140b387821a5434e8613097e02cc30f8c85185e202439480bb01da38dc2ff8e42816712fc062805d0d421a5473d8e4f045203b405d872910121d143b482ad057a451c0dd80fd020237d40c680b302d109c6138845309ae0a8c75c92e31db90a8e37285bf097e001c1518ebf1dda392c77182b181da463c64242a38af2469c1398e3f1bce16cc30f8d4c84e70f0472b8c110b66393a138c4e909d609c475c8edd1dc20f043758eca84e309c475f8eed0782187c63a42718d2a1a743098579234e09b4232861f1bcd09b61e08e57080e3052073c0010d3a1a546cf8da71b5a36dc1e0861f182e49c489d861308ea36aa059c28f0711000e20f830100ba001c00086e50dc602cc0e38e291b3238ac70b80f701da000c97580d9227601f42cd85bf1c5e12e423b85b311c902ce20f830100d2001c8df80b325d6199489d85f301ce39dc76e8e4b1dc608a4260824181da1fca073c41f0dca44ec2df84530602017400080e724e212842bc80f707823b64722916901b1039e20f86e5227616fc180805d00024ac41e08da71d7638fc07b85b312060362059c41f00d2001c27380030166065c0738e4b01da3aa20cbced901da3912073c3c10dca16fc2bc92b081673aec0768e3e815b00046cd80ed1b5d01a60008da1051e39fa007c0f7244e0ca49164007800e0bc41778e6c800f1cfc740400389ca139c25f841f237e000405d8003001e001c03480999b320a3c7104069897e139405d872b0fee1d84273803b1cda3adc6dc8ad480770db400080b524e20a3c75580398af23aba003c4bf01761cac3fb876101960c0400388531c35001e25f80bb0e561fdc3b084e70d421a54003838922c239b47398e770af202d2019c0330559001e25f80bb0e561fdc3b0872910121d142738001000e0f04019828f04ce367a019c00b0452070473985791ced003e1808341001330dc32e400780020a3c6d340038e5a1f943e0872910121d1425f8e811d0e38747428e891d1a38e42bc85b30b3a14ec05940018002001c007800906120ffc201840506da0e140018033249a00ec26f84f48067000c0048007000201a2001c009000e000c0009150800700cc003800900020c24201838506da0ffc202929909ea000c01d84e7069900ce00381970013001c0008009010600cc0e5802d0922035c26f83ff080610141b6803a806700cc004c0390012) (q (ReplayFast.packedGroup 6 0xadc2668e191b7a0af401f8273015e037c70b42738926125c71583370a11019670d82f51c5201ec0f380d501a6031c20f86651c5617cc2608065059e0aec6de822304e50196714841f1c56130406980d50cca17cc70d81e70f2a03b470b403b80760192139c0e30fe509c6371867b1dce375c777849719fd09b630f92be80d307444f6403b80d200ec00180d5019a3b92105c0010dca36dc9388db31b36395c6d082cf03c206c67628d92835f15e472b827280d300ec03b800303ce035406980c7083e199433085f30cce01a473982f5035e382c081836f03620f04114826f0eca1d843e187f71c8a1cf43a5878302b606ec10783e683631cdc74341af9db2114c0f382051c8a065c76e933921d901a600180d501a6198406387370d421a5403483910006034c06a86650be6198420f803b00ee079c00381b104160f040d78dfd1cea38dc08184c101da02ec39488090e8a06ec0e6833725cd06be00081af06de0c146cb42418b86168a0d7c0d5083e033437286e3035d082e03b81e71d1238e47338dff098203b41b78c6483631b9437184b903c2082c1e080b304820dbc73a8e370362370a120cdf91c1a06c46dd420b9d1238e47338dc51bfe125c0e8836f13e506be0599247096501a600180d501a6198406387370006081420f803b08a601dc0038069035e0f040c682411cee08a410542418af202d414784148417081406980d50cca17cc20f81e725ea392c1208ee2835f1b942df8e891c7206bc74685b31762354c1f48c10836f37547258ee30363074424b8a04831b1b942df800124e236cc6d78d9b0b663042059cb6516ba11dc5ab40698006081420f86e50b7e1a8434a8389051e00049388db31b420f04958403b8076019600080e680771a5400180d525d61a7430980d3018e1a8401d8e731dc20c6403480d525d63b8418c86950d3a184c37282051dba1bac7658d59078206cc7438a57059e078201dc00301aa4bac23686950d3a184c43c807703ce034c06386e50d4202cc1c8818d00760a7416682cf056e0aec0f082bd044601940d88e711bfa38dc91c8e510842040c0e8803f01be0044189808e83630dbc7048df91b7617fc06f87f280cb01943e7918500cb2d8c5d981b313f900ee34a869d0c2600ec0328e711cce39e41e0861f1cdd063634a869d0c261b9473d8e151dae0dbc77785f916c62ecc95a81b3059e07844fe40b38d2a000c06a92eb0d420814105828f0712105404cc039016901a61c88e0b06de2d8c5dc8bbd07820f7c31d8e8716f6244c5dd406586de0ac41e08dfe807701a4007c3c12655000e00180010131000e007800301020bec15d802100021b8c01d8da71bce03dc06c806508a644ec0c683fd0942398c33d8ec10cd20c9a032c003053a00ec0d882cd1cb200fc007928d1d7201dc236808105f60aec1118eb708420194702810303e2004437b88090e5202ec06f8e3e80cb00046d3800301020bec13682ba807701dc007800301020bec15d8021056e0af416782cd053a1a8434a86e303e60194229913b031a02cc01d839107fa19ec0db8edf1ce63b8476c88c10cd217dc3758d86836f1b8c33d86e509720a8c0db827105a20dbc1938e750cd239e2138c32b177e191c31c8bc2836f39ec1b78ee7262e1dc424b8b9a816700040598dac831b03ec26b80d88077000c04082fb05760084032913b00560b3c37286a10d2a0a3c1c48169031a078c20a925700760cf2059c0011b6e1334059406583e601dc007800301020bec15d80210d421a7434a8613036e0e44192832f04e239cc7058ee106320dbc03242718dc61b9416784b901020b3417d82b7057a0aec010807703e609c434a869d0c26088c14e831f068a0de41478e6a86f31b8c37284b906de38346dd8e09092e1c742ff83e91a110d16167829d06560de491c83451ce90cae1958bb286f317fc7688dcf068b125c5cf864717410cae5dc847717390c7e03b8e151dce4c5c37f8ed702060c7a192c6a10d2a01dc0f981b70722003c34e8613064a39cc7058ee106320fc476e43258006020417d82b7001e01dc0f98695036e1a841c8832505a20caa192c6950d3a184c1928e7b1ce239dc73c85790bea2eca192c32517662e9c8c287471dad0c962bc8eed230a0192138c879000236b4059832f041506de34a800f10f2000c04082fb057600ac01082b7057a0b3c16686a1064a0cbc0db8270867b27fc4f683df13dd0cbe07d84d901b10c96007800301020bec15d826d04171a5434e86130002367c6db8dab24e21dcc6d9400f8006020417d82bb059e000437286a10d2a1b8c20f84b90416139c272800f1c5e389c7118e291b32386c7158dbd04da125c1c88df706de150c5cc400f8006082c27284e70dc61b94167841f0972020417d82bb053a00040078da71d723aec0d88ebf1d6e09b424b85791c0a150c679420b81020bec15d8021067a1982007c077001e107c001808105f60adc15e82bb059e0b3414e801d251e09c413683251ce6382c7678ed91ba23b7417a836f0206150c071820a864b007434a86a1072201dc167841f01020bec15d8223056e0af416682a302060c942bc832b866602d2192cee31da639846ea831f884200fc24b80e301260044189d1570e3d0a8e37186e5097225e47068dbb092e2fcc67c83e9173509c600080b31b5909b601580210d42) (ReplayFast.packedGroup 6 0x19342d78d00832700046d6805b1c8a3b840f980770dca4b4437580bb18d62f6c39381b3100e28943a6922503c208640788198819f3a6c722840b000236b402d8ee1082e1b8c1878e87064a0f0403e80f117aa2f6c05580d90c76136433f8bd68067000c00691fd03e601dc019821500ca064c0678e4f0b5a2df404080d709b20adc72382bd01de1e92156c36f04370ef45a940cfa3fa03ac20581f300ee033c26680bb0e4e201c3a6821b04d606c42d4426b8102035c15b82bd22b5086e0f98077081616b4040800101ae136415b82bd2399033e20581f300ee033c2d641b18b5e03c4023805b043e06660b98070819f020406b92e5056e0af48a940658006105c00681990362033c0328e7b0dea00ec73b40cf8dc6393c72585790dd619f40678e4c80cb03c4023841700ca07cc03b80eb23fa133405d8727100e1dbc3a684170076102c02d821b04d601c40b9821f1afa16bc33390e484d713340f980771dc619b41f7421b8d3a1a543098ed30bfe0ef45e9406581d647f40f980771dda4b442bc80bb00ca06e4395836d0fee1d841468267044a39920d8c0011b6e366c9388db308161bac6354199882e1b940f081b104361b940f081b1082e1a8434a8e4f1c9615e45248065016a495c1c88049033204141ca81448437102c10d84cd007637540e883bd1401086e7768dd70af2074450d41b1800236dc6cd81b11b65085620b91fd03e601dc0008da31cd238ec0368ea500763a842d68e3b0102035c26c84e305763a7474c822301da43ba0c9d17b00d30204371919f056d00ee8fe81f300ee1a8434a85790dd6019405a8c6b0722064c4d58217042a167c05d8c790f8100ce0018417001a47f40f980770d3a1a54371830f007600cc034805b043601f407880d909b2138c33f861304d60f0415683050e5220243b482b10452321473d42b18566187c727840b247e2f5a135ce911c723a24205866d18f5086e001800d082e00ec37286e305be078410d83c300664824001800d082e00ec37281e1043600cc2d68229078247f40f9807709c609ac404872905460ab64578ed084d70f0403b8769190a0ab41618dd684371b8c16f8e391b8a102c0e889c5011b0f245004069800236dc6d08d9b0c3e0f0496e40338006003420b826b00660c4c10d91fd05a206bc73b403ba3fa036c7348e7d25423a9461c8bd50dd60f8c6428ea110121d7c89d91451d31003601d830701020aec11182b7057a000c8fe81f300ee01a47398e9b1c8a102c075915b226e0032034c0030076020418382bb00d203543328661005e008434e86950dc61a0c86f860e80d31b8c0408307056e0aec11682e30446008415e91fd03e601dc000800d00d2139c06c80f1068a368a034c41723fa07cc03b86e500d20d1407880d909b616fc1588e751c6e023473b42b180ee07cc8fe82b10e561fdc3b086e304d217cc19a43458002366c682840b22b501a600086e51b4638ec75080f10af2036426d85bf1d3a16cc6318c1107be354a01dc003007601a47398e8704523a6c722840b01d644da034c03b01aa034c33086670cca17cc06080cd000647f40f980770d421a5420b8345040a0e4405a806906f20f041df804700e205cc1f083ed1c6e17ec2058d7d17aa1ddc23d916e87db0f040f9807704522b543b287610f861fdc397876b05660ab423d82bd017648b407581cd23b637e21f0d1fd03e639a470092c315aa255c94443bf8002367c6d18d9b1b2e102c1b78b5286f308141bc40698006105c35086950076035406986650cc20d141028391016a17cc8fe81f300ee1b9437182df03c20de41e08069077e0f0e71b92031b850efe56a82290eca1d843e187f70e5e1dac15982ad08f60b0c89c80ba80d31a8434a83911cd238ec96180691b8d0de68fe8e7d1cce38e46ff840b01d60dbc5ba434580061b8c019868284d7000c20b8033036d00ee001803b04d50cae02d807084d73a1c1e08e9b082e3914205826b01572f3c5ed80ab1db90c967438e9b0dc648ca01dc03b09b616b4019431f857a2b8a0e9c72d017500ce001841723fa07cc03b821b0626074c1e08325063e15e4725840b01d62f5423d80bb0e5220243a2876900660afc730828d1d5d0c7e02384170d421a5418f4325808e1a8434a8ea10af20c7e03280b50722064c87041d3808e021407c805b082e13ac35086951cfa38e40e981b900ca0e4418cc19300e10c4e37286e305be078418983c106320c7c2bc8e4b2406375218fcbcf1512102c1618dbe863338ec6e38ea103a215e450543139cfa371471c8e8d03a2102c2bc8a1a843700046d08da31b3649c41e0821a807700ec73383c1000639a420b8e3708162f3c2bc826b1ced0c1626086f880cb1a8434a8389082602d201dc003007647f420b806504d60b4607881f300ee06dc1e0822905621ca440487450ed20ab415e922d04e607340df81bb020625e2158c2a31d3a391c77180eb258d0a8e26080bb01de470a139c0f115c506de37285bf1cfa38e47468e89011b102c2bc85b318c5019600184170dca1b8c25c81e104d61b8c16f86e50b7e01941e081b70af2282c5f98c11179e2a2404682131b7d019637285bf1cfa371471c8e8d1d12125c20585b318a900ee0008da1078209ac0c640038006031c06980c101aa079c01d8e231c52386c03d82f500ca4b5c71982cd059e)))) (q (q (ReplayFast.packedGroup 6 0xe0008003001a36641438e20801b003400180011b4e0a1c753400d801a105c001929900021b8c0198dad1d363914743832508160f045ed8bd501560194770863b0cfa2f5a032c04725321b8c18584e70eb21984105828105b900ce006841700064a6435086950dc6064c04c80db01f205640c684d7050e0a0433e82dd0a12057c9169227071601940198e4f036239920afd2990dca1b8c0af84bb006609dc2d3418d8006003494c83dd082e064c04c80db02b221e40cb80f90dc60a0416e922d050e063426c869d0d2a18243509227071616b40328033259e393c0d8c2bf0c7d06be0b18114832f0f040f99299237e1a7434a82810c12065c0afc6e305be3a947278ad30c7d05660f9929907ba46fc73e8e911c72133407582811d1e19ac0ac40db8132000c0068417032607cc94c83dd00be1a3c34e86e301b6057c1e081b5050e0a0416e85eb036208240d780f1036d082626084cd1dcd06de37286e300fa029491684b303be108c0388135089d06be0019299001a105c0c982810d1e0a1c34a86db0132057c1e081f307ba46fc0d7820904ee0194019923f1d5906c634786e305ba1a5436d81b5237e1a7443c8609035e03c491686e503be01c40cd8240835f1a7434786e30bd61b9425c8271032f082430f8a5c82bf1b8c33f8e7d1d2238e4744840b0cda0ef45eb40db836e06bc1e08ea11c96102c0d840998006003420b819303e64a641ee91bf0dc60c2c06d809909b61984332866702be065c1e081b504ee0a0405a82dd0436082c104c20904d638ec0708dbe84d703ac06f8dc68437132423d931e841703e403e80a509fa168a104c0bb0e4e201c38d82091c7639546e381d1007e0b1c047420995a645620dac6e50dc601240239225009a495c25d8a0b141e11dc50241979cfa38e494780eb25a9057e18584db0cc2199c33280f903e6105c94c83dd237e017c189808500fa03641048277016a15e40af8e4b25da102c075831f23950266001830b001a105c0c986e30eb2139c19a8277050e02620c9d299000236846d18d9b0782102c5e3400d800600040da80030002064c0cb800d00064a648df828503e64a646ef82fd00be0004347869d0dc636dc6d084cd0c3e0f044548c8510121ca43c687e1017602b419782051b2e082c6d5821b0cce194c6da85f3098e169c1158da90bd236742ed8c268437000494c8da10782187c61a8a5d050609dc20a80328417133400084210416199c32985f51b69082e61c8001186a1904230853f21d616e46d84197800600040da800305fa003427386610cce036c20f9299237e07cc1058e871db2065c76782f1098602ec8ee8726841707cc00182fd001a139c33285f301b6107c94c91bf050a082a10ac2151c8e038c6df421581da037c6e9420b800236840568daf1b560bc42608421242100360018001001a06d61428da6801b000c000800d03270a146d6400d80060034142820a831b3abc2bc8e7f1cae3aca006c0032532107c142800c81b71394962400d800236841e0818c8007003470d8e2900f6000c71191fd1c3e071c20b8e1703da102c075819301b64b5c7198081099a02ec39388070ede456c6be82bd0c7206d415c40db81d6388c2058e1b038e036c264847b1c4e06e41b68b752275036e03d80db01d607b496a41938006003471184171c3647f470f8e1701d638a403d81ed1c5e479405d8727100e1e8c3b7840b032635f433382151c6619ac718421589b6198432d83070be64bc20c9ce2f1c2e03ac71481c70dca38ac2df85b318c611dc87a866f1c6102ce11280ef09820ba418287f30e4e17cc403865b0cca1dbc333830706460c82036c04d21c1003600680031d72105c71f806d1bce3a5434e86950dc619f43058ec10cd6103463d406d9d4e3a5471f80eb1cda0ba40008da700da139c1468e59044a02cc33385ad018e034c33285f304d21d74403876f06420af415f8ade8167139c05940db89ce199c059c66101a616b2036ce3f03d200046d3805b00ee3afc265806d09b603e40598081060e0aec56b801906320822059c0011b4e136c74a80eb05d202ec39587f70ec23a04059828d02b102ce17486670cb617cc56a406d9c7e3a5475f8579082e1b9475d85bf0b661034631403b81660f7c5d04033878209b2007c6391ab10036006800323fa07cc03b86a10d2a105c01980c701a6003c7398e9b1dc2391420580eb03263b7410283911c1626ec1b78b5317020f04326863b1d0e494c8e5400f8066034c0638003082e003435086950dc600ec1028391016a003c15b806901b638dc7278df906de086c453847700da2dac33e863b16cd036e15e86a10d2a0e4405a91fd03e601dc06d840b01d626ec23d915a81b71a8434a83911cd24b0c204821a80db02d40d983df067a027c5d0400f8d421a541c8841723fa01940368e371c72393c6fc836f001d01b605a81f300ee102c07589bb08f602a405d872d0fca1e14036861f055a399a036c1f31cf63a441b783e680cb036c95092be8077000c20b800d000201946d18e3b00da3a9401d8ea083632f3c5ea8579019f187c77640338006105c00691fd03e601dc00080331b5a3a6c7708e45081603ac06781931dba085413585a903621d4c3f2872d0eea02ec31e8d7c84d712fc13542159d36391407580770dca37440f0806903a2035c5128a210b52) (q (ReplayFast.packedGroup 6 0x1c1c6820315920bfc372869d0dc60784006913b003a184c1a692d70c3e399c71c8dc51d0a07442ff8839148a0cbc23b84b914790036372800305fe1a543508007071a080c1ff86e3001a385c7178e1d25ae36f420f84b91c5616fc2d9849717ea0a941998ac2801b000c17f86950d42001c1c6820307fe00ec065800d1c72187c6e4809a801b1b940f0800d0af220d444e81d11b8a0a94199884e801b032c74680a9001a375201dc00315a200cc07b86950d42001c1c6820315920bfc03d80d9097e00ec71b8e4b1c7236fc17785790c3e026c20f84e5042a391c72180bb092e1084398847f00871e1c3cf403b80060bfc34a86a1000e0e3410183ff06da1a7401d83410012003e305834d064e18ec007403b85fe2b441ff85791cee02a46ea841f01be3b52019c0070065003633081d1067620ec4144007851e0db4003800305fe103c1ff8207000249c463383c5182d001e003800305fe103c1ff82072576493403d800d059a0b3c56582bd051e00046cc8d9b24e236746c98103007e074406f808f037a1c6c4038742801b000c17f840f07fe031c95d924d051e00046cf8da105de187c0068db6800f000c95d8001051e365a001c0431d56010c7538003000e010c019807b035a1a8434a91650716071c20980b508f600ec94c828107ba01941ee8e931c7a07dc075840b2376456a032c07b01cd00ee00181ad0d421a548b280430716071c0038413016a11ec019807b00fe01948fe803b013201c406980d503ce02b474980691c7a4674075840b22b602ec5a9872b054a1fdc6f18739015501a602d86a10d2a000c8b280430716001c37286e303b601a425c84bb01b649bc21190de815b45946fc8e0101d6383a038d165035a071c01d91fd00ca02d423d815900b601fc372868f0d421a74371914f039600ac07e810703ca0d94078809f04be17a4256807102e6380c0fb815b23ae02b2057c07501c20b2c01f808e8087000c0038043000236b41438e73051a39741128eb923fa4594705836f04ce1d74403876f0d421a541c88e9b035a071c20b8e4501d6102c5a9831d054a0af49428e868087033c143828d019e01ec0d68099062a39b471f8e951d8239640f582e901d60894021913d01a603541008ebf25a61fcc2f985f70cca379a021c22505d201ec0d681c7005a03f40838de9008602bc3f9826908f2065a057c07b0be617dc2fc8de71d6e139487180b31d75026620b91650d421a541c880cf00f606b40e391fd016a11ec23e847701ce07dc0c980d3018202bc71d8e371c6a0dbc74b92e10eca1f0c39787010176038444880ff013102be0fb91fd22ca02bc0ed815f01d6102c05d915b0e4e0af44039285245a1d340e6818c815f09ac03480af08162b4c8ad40af9b8e395473e82c7007e02ba0c9d1fd01ce01fc0e580fd020e064c71b8e351bba0dbc112804304ce065e0088e490ec9064e03f81cb020e453c0e681f723fa45940af80eb081602ec8ad8727057a201c942874d031b08640ba925f057e378a0afce691bca39549618225139a02aa073d1651bf238046fd81ed01d6102c8ad82bd057e4a146ff40cf80f606b40e3916500fe000435086951b4e368c6cb82eb03ee105c6828d9b019e102c9428303057a0e448ad847b0371033e03d91650002368c6828d971b3607dc20580cf1b2a03fc0ba80e7040236cc26580bb0e4e1cac40387f70e9a1ce410f815b02ba0db42c880b481cf000403d914f039a08643a987e50e5a02ec25f84cb0b5a36ca067c0011b42368c37181db1b260b7c16183bb14fd02b603d82a301763a740758e46815703fc0ba815a800f00040038283050a3692054c0cf1d190266021801080cb0194701403380023692003c00101ce000c0d691650d421a541c881c700fe1b9401980f702b20a3c20a8007250a0b3c17d82bb066e00ac89e81c901aa08040f280990656066c2de850a81331b9437184b9015500ee04c80b4800f1a3c00191650d421a541c88033051e1b6c34e80ad0c16105423680f7000e057c06d818d02e606947559165035a071c372868f0d3e02a401d80651cd613f40c981e5095a14dc2b640db8d2a1a74305805b035a071c8b28107227a0354100846b01b64784759415f8d3a1a54019860b05160a3c07b916502be06340b981a51d5603dc0af9165035a071c03f86e5015200ec0fb80651cd6064c0f2809f068e034c06b81cb0a1600b407e85b921c6056c8bc80da832707dc8b2807f229e07249258201005a1cec87187e50ec6036a0c6c1590655057e37181db020e0b8489e80d3068d0566024807f0dca360a06dc4731d0900ee05a80a908ee00ec1b78e670c3e39ea056c00322ca1a8434a8391006603dc180841f051e002419b9285000f105400191650d421a541c880071d5602d402d9165035a071c37286e300f611ec23b8e7f1c0607dc032803b0972076c0238e6b22c21d943e181990e5e1cf405d815b01fe37740768df0815702d4755809988ee380c01d806586de39aa01dc03b16dd00ce0d681c722ca01fc0008d9f1b5a366c6cb82f500f607b41b7800d1b6e133430f8da1250a0b3416782fb05760af46ce8d930056037c01f80af227a11dc1008bb50dd636ca006c07b00020c0420f8daf015a130405d872b0fee1d84006826f044608a415d8da0801b0c0400085f30cca13946da85f91b55) (ReplayFast.packedGroup 6 0x40a2386c3730e1a201238fc28b08311c7628584b88e370f1c42e471980fa01fc2c381e08e2f0f1445f4715878e21d2389c025018e05c218ec31d10251c461ea885e8e0b3fa40eb8fb28e07073c0e88fa4867307547e142398d0a1a242a34237846e08e4354407980f20b9c19c431f89921084230929f063d132e03d84cb06051c061d4813703311aee35d86ee894b161425286e88dff186c66d46fd98e60f3c56c46fb8c32185c66946f9901a1fe237bc5c921ad1bd662883cf157d1bce1e78ab68dd7186c2f186e5a1aa1b4236fc5c90bc11b7607582948db7123431246ab8ce61a3e38488008d1b01540a546078c0e082a33fc2730e2519e611382c7240919de36586a88cdf031406186608cdb07f4085817087331b241cc8192859f0b3c40a87bd057218ec31186850dd90b5e16b866b81e6029232bc3e92251166e2c6859a865f105419784188cab4b040ef43b1876206c2328cb1507a62a5a197c32f0b85193e50383d11795171e2e385de8c9b14442a885248c8b14442a885950f8e1492321c5510b2a4a54168c5b705a2205231fc5870b7918f619984188c2704cc0d845fd849a065a2fdc133075a06c22f8c13b075206c22f7c5830dd117b62c181b6829f041c0b74149829e005c0a445eb8c761bba2f4c6a3039116ee1ec841486270c4c3ee44518c521a0a224c449003611422d8c0f5014916a6212844a8b4f1a940e1459f847a1f442ee86890a45167612c821a8b37027c0f245998752066229dc3410cf914e61a084108a6f094c0cc44278d46099c0e48059084e112a29ac351048114ce35886e88a63154c89644f58ba600c2279c8030da513c61a0841889d31fec36944cd8ba6174401844c78aba149408b81e4897b13f42df44bb8282086a253c1350395128e129819689430ecc20c4491867619fa241c07b00f2120a247c3a70331123632887dc89171944369448589b2140c06c44838b92189a240c5130b0111fe03e81e088fb014c05141f383e607c423e41f383e640140fc903a83e707dc0f981fb201111f60fa81f3203d11ee210845b090601aa23cc543064643f40b044758b0e0792239c047014511b631984ba822304440b7446b840605aa234c5bb0dd1119e2c586e888cb10bc21686a888bf0d440cb445d884609aa22cc6790dd1107e31586e8865f0bfc103832e880f081c203441b81ee0caa084c147029e04240cb440d820a05c2204c16b005a43fa203c30d21f10ff6271815a87e7108c27190fe87e3113c31790f687df0f4c04743ed8bce1ba21f3c42308950f8612f83dd805e11321e1c6ab0dd10efe096824300610eee2c486e8871f26dc035438780960caa1bcc02b021a06c412f406981ea12b4052400585860b9c03c833d000a01a21b5c429084e1aa216cc05105b212c4052436985a216d21b3c14b06cb162c0f0436381c200fc165833c869b0e1c34d838e868b481c22d406985ce01a219ec07523bd0cd602b90f2864f0124195432580f249fa191c4cb23e900060009270837b0004874409380ea024a03bc0770379070603b81c0811f01d404741bf80ee06fa190c07b08fd024603a8090812b01d404a431f80f6121218ec7ff0fe90c663ff87b4862b1ffc3bf43138ffe1f4a187c80b0f4100463fb8010860b1fdc39a4303900e452a17dc7890ef50b463e687ca859f1f343df42cd8f9a1eda15dc7cd0f5d0ae63f787de856f1fbc3ec42b58fde1f5213dc80f04f50ace3c387e885631e1c3d442af8fca1f02156c7e50ea509ce4048272854720243ad427b8fe21a32008c6fb002109ce37b801080cb0394032403b83d200ea138c081221d09b635586de84d7018486f40a580fa0292133c6ad0bd50906358836684371ac41b442198106122a10ac083091d082e02f827a8413020415d41db81020ad20e6c0810571072e357853282d301740b4417180ba05c2051c07d0145028603e80a082d701740b541c98d5a17a20e3c6ad0be1071635685ec83871ab42f741bb8d5e14e20dcc6af0a6906de3578530836b1abc29b41b18d620d920ccc6b106d5065e358836283271aac36e418d80fe07120b7c07f038505b603f81c882bf0184234415b80c211aa003c46f000d05660c792ae81d7017c86340e7800236ca06dc0011b61033e0008dae817700046d640b9800236aa059c0011b5102b60008da0815700046cd40a98002365a04dc0011b2502660008da680e300046da406994f60aba033c18f007101965748066807701dc08081cf037500e6082803380ba05b200ec05d02dd003e31982dc801b00340e881cf1f5100367e081d51ff50026023805b1559001e00186a10d2a001c8b280b8800f000c17f8007080603541fd869d0d2a00340048d5d068219846ad860b00d20d32004c00d038e000c17f80070011003600180070ffa3884001800705fe100c06a83fb0d3a1a5400683410cc2003a006c00305fe002620182070ffa00e2003c00305fe1a8434a8007071a080c1ff800906662b2a004c03300060bfc34a86a1000e0e3410183ff0dca1a7401d81e1001a071c004913b003a184c1a6834100e23b1c0d98a5b1d062962004c1c705fe080c1ff82ff0d3a1a541a0828b0012182c1a680650af201c66ae832700d319046aa40659cee3a346ea8e611dd60bbc16385f7242d00ee34a86a1071a09cc00182032355003600186950d42))) (q (ReplayFast.packedGroup 6 0x27c2ae84c70da9255e2ae8cc2925f06b40f0492d866e0b8a377c6bf07c61bba263c58d0ff608f4263492785761f5a3c2c433084a0722246c6b5091a1e12491c9e507a22c7248ac55d198d240e3458524915f240c45749138ff61b5244fc5cf120d2246448889e92171f6c3f58670920f1b1c304490387aa0f3451149018c76191c66d48fd8c76191c6b548f98c76191c69048f58c76191c5a748f38aae3252478c3d513dd23be2cb908e8243144409048e5a25614a2206c40d0351238e37c86d284e318ec30d827090770ccc171453190763382090c1210a61230631d87c48a631adc29848bd8b921cca457c9e907a22c8212dc44504b6070a453c6410d750c4e18985de91331fec36748079132201a451c3d113c5227e4f383d1163d226e2ae8551196122661e683d5078e2802448c3cd07aa2882446c3d51061201e403888387a20f144ee487f8aba2cda403c9df07962c123d3cb17078a2c1a3b0c0e90f4d195e35f86568ebb08140b843bf84a20efa1bcc10506f10cf6070833c88f31d843ae41f983f211e2002c0e100090fc607c832683ab04040ea42cf8c760b3a0fac58507e107060fa81c08dff185c37f473f8a221cfa192c2f1064905be100816e8f5300f4403460784061ea229bc6150b8d039e1858606819b0e9c29b40b982da00b48a780d5235e07fc0014001819a016c03080b901a200042d680e682270804089478782661e1a0c6c201031921e603d88fd218a242a435c86b0e1634d2438c6e70b7d21be199841690d7047c3a146758cea0c4420c48658d8e44c2246c48d0da5103600e840d035509be114826e8c9f193c1e283cb142d21761e283cb1431214e52183cb181d1b7e84c90a10c3e41ea19cc4390dbd073e0e78339205921362c181ca8d831b0435b86bd1b11210641d8cdf0c72339241dc6410c76336241ac99b0c322652419cd230872341a3f7c6150c36337237dccd50df6333a089c113227911ce07884728e1f175c01842718d661c3c3764233846609c232ec5870fdd196e32d80d70cb920b602980a0905315542ac855b1a31208e026832a85ef17fc17b481d8af23c92407c5890369148e2898522901b448c3764079a40a1db403c41cf83ae073c7db480ba13e425c30f907889e7151c16684f290134a943a8480783ae037c04841d5807a0754091441f8b0a107a402c1c900471a8c0da40018b1e0344066805d00b6008c00f80a9235e44f42a1800111dd053600f8013029a159c0a247ff8c52173c0e447fd8c820f8c35d47f78d6e1b4a3fac68f0f711fce1778ad48fe31be43dc47ef8c5a1ba23f4c3f91f0d1f9e1d98144800f001c05d47e58e161b3a3f0c5cf04cd184635890d88c1b184434b860c8fbf1f7c81581d51f7d1f7e0eb81cf1f691f7635986ec8fb30e8c3df47d58c5207220aac3c71129054e0aa815323251f4e08f85288f9f0f641c847cd8cc218423e5cf7f02fa3c723e3c1751e391f0e3e1817b03023f723e1cff502ee402a3e0c6f106d30da440a47bf8d9244723dec013004218bc319825e8f6f233c40f821711650eee31583ba8f6b173c30747af823e19323d5ca410aae292a17bc2f704d11e9e277838f0f4d1ea618492148433109410c41c18af207020b0c1f102060582137c2ef04dd1e960878170831f063c0b547a3873610523d0c05d23d91e7e35a86ce8f2f146c22647958b9217723c7c5870b7d1e1e1cb9120859f164c16786890d0e188c8b986ec859f164c16787868f171acc367404f8dce07840ef804f014916a613381c900b216a23c4c3550262086a3c3c5930af91e1631c85cb0c451e0e03e80810c620964170477f80fa0204199877b849a0b6a3bbc24d033106e621b81b88eeb0d0417d841887e3020c03e8029002a0fc425a477385963f223b8c1170a491dbe47888f50b2624023b2c2fb0192031c20184148eb71b1c88e472f8b0a1cba39cc2bb0a451cd631486e88e3718dc377471582ae213217dc3b50e2a1d9417d871b074e0f1c420472f8c561d6a38dc3330e351c16397870507821cd238dc73900fa020416f82db0c621c6c1d38729878e21c238dc23b074e1c6c3b787fb0fa20f1c437872910d51c6e35c871a8edf1b443b4c61b11a11c4612782da85f71d9442283b50e2a21dc17d871110591ce603e808106761cc2388c3a70e210bee38c8739113e08ec3b4811706c2217c1a5835d05f6201486d83b310391da603e807f03b91d9e37382de8ecb0f241d383d310bd1d8e1f490d08e6b01f403f87350e091d8616382bf1f991d767e282c320a91d6e041807d09fa12e23acc5c90bbd1cbe040872f0eb207440ea8ff28eb31cbc03e80811f46073c7dd47538d4a086a3a5c4770af91d1e289852482371d1c08d881b0242208a08dc11d023621923a3c8171056047c41947458d8a445a3a1c5110aaa149238ac71511591cfe36281570aaa04742a487ab0a491cee15284770e7641f239ec3c910b11cee80a836f20bd0d9e03e8025002a01fc1b381dc8e2b0e9c38a473980fa020403f82e10e6f1b9c0f047358e6a0dbc7ec900303ae3eb239ac07d00fe40947f281d71f5d1cc631682de8e5f01f4040807f1f62409c0eb8fe68e5b1cac44783df10f51cae1ed83e9118511ee264847a8e53172430d85de8e4f0934170470580fa01fc381c7050e063fdc0ea8fbc8e0f1c1c40947058e0a) (q (ReplayFast.packedGroup 6 0x446c3fc90cb14c20f7c1e3912514d6164c5344a61879a298268acd150ba2099a3b9d06f0ee64142682c0831a09348669090711f9e0b1c82b4d219a420afc1658fca9a433f1c16190529a330f8c1ef8a729a2b099c0e386a5163a112a688d1cf03c12c8e0608b229a0f31d4062867c99e70f6486841fd83fa05aa116c22d0399041e00081e103ca01fc679810724b2015c0018d05884a00c210ac2150ba210940e14a8b87a60f1c5454a7187920f1c5384cff99f23ff4788817b1fbd33e667c8f290302403a67cc17502ee3d1a67ac3e917bd33ce017802b227a45ac06a91af0005337e1c6846b07112ee60608bb899bb13f42d84c83861a1992577cc8315dd30fe61f83db1789102e82590a90816421a63ac68318ea19f2386c6b30e1a446a66dd0dd18e6336a5bfc6cb186e1aa25b4cb6916fd336e09681b0999f0f7c5aa4bc187b60a945e0475d8eba0682566cacf159932661c68c8b821e1aa2642c0c301820ffa641cd8f054a30fa63fc2670d4a065a63dc2670d4a17442e9821b18f304b40184c7386a60d540184bd9887e2f6261bc35718e501a6029806889a740d461b907709a64232062c0c3018a199263ac4db0a0d31ce1ac803098d725fc33e913500052c963598b24901b1acc4064bd98282319a2d9d09b0b6641225bfcbd907d22dfa634c5951a5d319e3c4821b06a600c261ccceb1872328a632c1330331318e2cb8be098b30f7c1f18b5a96b315745ac4c5598a231042ae8c46987315746664c37a11a4214205904496d30f8c1ef8b688787161c1e14bad8d662eb2617c58b03c9309e2c6846c984b0ffc1a64c1d8d6a350a376c6ed1915306e12782e092ff161c374497d92fa154c4be856112fd25f662c855b12f91556650899b0aaa32c260ac3d3166926964d28561132d255660a85530ac2255260acac50ab6254a4d2cd110ab62692609cc9d0aa632b23ddc66d034515f6362851508ee165c5e187bb0af930466218b6d02ae25ea607c29d08de189a604c5c90c45301e14c83870525152635e85489787165c5e14bff874e13c25f9c15720351c6e35988110e352f6e5d88196979f18ec355878a9787145488a4bbf887232423e7c1170f9d1dc611e8770975b1af435f8bac97770eac20a4bb9818a16b227fc43919150b0630a8639058113de27f84f701b12ed62c581ca92af255c2ab8d0c8f9f02140f2433186621062387c5d50e1d15263d890cb0a2a165c2a486f102a21f3a5d9c43b03691fae31d87ea91c71acc47140ef85d603bc8ad4539873614e24b7d29512de204a5d8c24304a200c24f2c3b309e10ce621c89e506712bf61e68afc8c9b045c3264ba78e4a13ba3f5c61b05830b043f587d10fb61d641628b9c80f30b9c03c44e98d7213a25d0c6cf21aa1d62164c7d1047a1d641648524962b18d437448fd91fa2c546b842d185a21bc2529c57b0eb119ce2c68a528b6f0e9488e455f828206c2189c2170abe16da164c1170476086a160c5c90ce60b0416483131739178621b85e0973f0f345a64b9d8b921892493c527124e1e525cdcb2f079a3122502ca0513d22c5a502c3cd14092e6608b852897030dac2264b7d8b2216da5bac4390a46249c2f14b25a19e1b4a591c0d50a0d2c8626f8454963f094c0e2468f8d1e1e2a26ac4d508a92c7609e825d04352c6634d911c862f0c5c3394b158c7235b2582c5cf03892bb631487e095d318a40e34ae7876606aa571d10b0da52b86276863b0ce12b7e00c802f089519de35685cf0ced290e12a81c6947b10f40e149a98aba15844c846db8db61b42479ca43147921fe596887f164d1c7603e8083017a032c38e489b95be226c4798ca090532b7c44d8acf135220a468a4adf9932332c2a98ca695b3155c5944ad78b9618e43124ad5879e297a569c4150512105a4b0c5630aae2582568c5930c8e11dc85c4acf8ac6155c4c74acd9322156c6534acb80fe01f40f14ac98d721adc5b949fd8b1627f40db47358d5a1cd2561c63b0fb90b3e23b82ce956f09fc88e46ed89da32f21b4c3690dd92ab62768ce0955304d40f24a7b8d9609dc2e7860a94df165c3ee4a638d561ee252ec27914b7183c305858189ca43fa0d6c1ad0b0129662a387bb86321eea52bcce10c36334252ac6b30d722f02529c62b0785292e1e68c7294930f8c94a4a3d947a2c8a2ebc6cb0bae1aa2523c5970b2634da4fec1b5026a15d24f4c3d31531277e86a86ce848b174c12282668f0b18a43c246bb8c8e27f48b986ba892318b424846e58dca1e5239cc7390fad26fe4df83cd07aa277a4dfc9e9137d285e26a8a1694870f3452144e986961ccc2744a458872167a521c3d3155128f61e78a6e94472c641e78a68943f287c1e683d31555287e53883cf1649285e27e8454937b285c4de49e593ca1f5a50dc3410d0128662ca86ec8d870d2c361827a89eb071c133844509e9285e954868294174ae434149e78b9e1b2c4f34a05879e2992500c4fd0cf50bce1a182f293bf0f4c4e249bf937e0f3c4ef49ff8aa6272a4fec5cb0c8e188a38dc71b0cf527a61e883d714c5279e13b860e93cb0aec29449e1879a287a4e6c3370d0526f627086649377093c16e49b9879627824d8c6b70d722eba4d5c61b1669260630d8a3492f3186c671497592d61e9a4b7c6b3091525b61cd834c92d70f344b4c3c7178d256e0ff83fe92b3) (ReplayFast.packedGroup 6 0x130c01d8f25092e2e9c3d4403b894a0862008c0650246037c0eb81d9010a11d429085af080a03fc0c680750b061abc2df845d00223cac0548f2303de133c10e874f0e9a468c181803b1e2a024478f82f905d63cb451284db14c102460ff914e80773cac0808489103900462c185bf08ba14ac03280df03ae076401e85af080a06343d280750d5e122400881e9043a1d3c3a691a3248a040401d8091011e05b418181191efa15e47c0416d88e23e642678f9282330af40de82e5054204647b685791ed504660ed802b046e0dfc019401181be075c3d2810b00ca048c0c6803d010a11d40ec8075080a16bc7a08f391e6a3cec0f78421043a1d443a7874d248a132c04782e5057a04640088223053e076c7984119821603f408c8033249e0e4c79b89dd07d627aa091c0df03ae0764042847500ca00f429085af080a03fc0c687a50b0608843a8874f060a491409181d5012203f4249816f0b7e05b40b58033040614e406a416d82da3c520b7d2b702de3c520c6c5af080a037c032803d03b20604404822080cb075c3d281d90b0601942e185650b7e170c2a7858f010a11d420285af128a28a451b818d1e1e0ac478187c702ae0e6c4f842b187e63c2c26180df02163c140f4821d0eae0ac42778493092e3c3410cc4df0431063606f85af006a06340f688e3147101960eb87a5010a11d40ec8a2b006a01941c781e903de31c40858fee871f037c0eb81d9010a11d43d28a2b006a10142d7818d843a0e3c3a84065880a34c42dc8c87031a3f7c7ec818703d20192698c1eb02f60192515ca2b0b72321c7888f0302fa2512515cf1308ba28a478585431e06042c7828489145615e47864c878b0616e410281cb0a3a05aa638c1ef03d63f820c6c583031929365268f3f02f6401a0c6c5bd031a072a3f3c44d005a1f9a530c6e908b312ac22c80fb0a11116e21084c908b529360c3817d1e29035606080d50a111e962c18567035616f40d181cb073a08143d2401d840a0072512cc8714c23c1a411cfd902f63c120ebc823144a0e6c07b80c10186100c20b40ff81fe075a512c8230a7b03dc20c41d783d605d40eb803d0a7a087a002c61f0009208e2c188230ace170c1d985bd082a081c9044989931217e482c85db2145262682785db20c907f651c8a2d0b2628aa085c10b03f9252600e80330182005c1954211929231c44c48211144925264a48a4d041e26b24a4c21704262522697c6290a7534b600482909a5726d468f85671ad134a609d81989a2b016412f4d07875e094c682cb19032d10a61d6842892df155c4b74cf398e600c409481b0885318a4129824521ce099c120842900ae04a40184cdd8282448218ec31d0de1131613b840283f742bc0db40ef898a07ec0774b9d87ee1042453c253057115ee1a08aed0d0619f40e384db0cca03141858293052a0ecc4114537914e15ec29b4a63873a10422efc39322410ae61c9845e856b172415a82b9173a177a485c63b19e6105c1888a628367242c311409580b2341203dc421099201ec0f89167231a010c8ea9245064248140d98094820304040f48076990f06040bd8fda98d3017402d8c68990705ec8094c758d9a15d2635c17703024042383c6bd0e0e4a52132c2650c05129e2c584a682ab05544304c69826a068262ac3b3035130fe1a4827a8cff19fc0354b9d973a08ec14e82dc984f18b419d867c804718c401181c297b308dc1044aa9813e309a521c6291485096e319825a896f0f3444142498c6209221d2c6c9074a2aa225ac4b70dce12d217bc5ff068a0bda025c04b045d2c065b283c716012aa62b58192943f015c2254a0b86aa06c24bfc62904cd25a62b3884c925b282c33d4915922a327237cc6f90f1519162c9911881a7034c06a866080d31ab4314806904a631fc13383a7075a1a74352897f163a086c08b81411a2a163423f864518f5041e127892c80d301a4083897491e7058c1c6447f80fe11fa1f3c629088a290a083c58d0c521ab41a091130dd21a0c0e484ad020d01a631486ad00d2093c19b87e107ce099a3f1c5cf0f0b1b2c13b8a5a81e303c405245e58ba210fc0e445a9838e099c2e8844a80d318a435680690b52162c47987850ffe1f8c3418cdd0bc91f8e03486290b52162c4b447858b5218a450f80690b161f8c3c24a61830205d478d47858c521a0c27d86ad18d61e148d74a1f8c5216a468348f38c52111c52147e38a7625a434184fb1906105a2f2c10712fd16a61a0897487171a9434b838a8297162c55440698c5201a43ff814b0d5a07241f3c69d12fe341a0a5c62900d20d040e4869d0d5a25fc5ec88f2824f031c2d540698fc618a41f3868300d2342c093814b08e9049e3f1862907ce1a0c03485870d5a049a1f3c7e30c521ab41f385e5051609f42d4800712fd0f9e3f186290d5a099c34e897e84ab18a43f085cf04ee307412a83e692d331d434180c101ea3442479ca1f11e625a41e78a60983b1b2c30747e38c5225d41a08c750186030420c87e3082d2f6643f83cd18a91ede2238bd88c8b237c46487b7119e191446542498ba60924133414b80ae052a523ca4718d2354222acc3f190d049e4bf847503c23444093916b01aa1154001496992d22c5a360c6c11839336e12e8cda9a4731042a98c428f8f1f0c7a187c71e1114f629e812294d310fc28d81b494c3))))) (q (q (q (ReplayFast.packedGroup 6 0x447449a4087818e00940b886cb06f64474488404382ea1084264800b0be6010c21084c90be6031c012807f02e20d141b6838504de3cbc2bc8f5e807f17cc0ba808300fe3c547958f250af2133c210803f00870c849648798807f020c792807d1de200a400a8042801705d4041807d00e600a400a808100fe00fc1138713024e0bac0f980891e2a3bc478c8f2b1e4a15e4267842100160c84021c49309321134790400b85e215e41e0879d0f36010c3b6874922ce07040df808700160c92053c0e324210226113875b0e26049c0fb85f3010601f4039808101123e647808f6d09920bc4053920f2436037c7a440a78106116c7cc408983ee1b1c2f9808300520054040807f099e150c0448f3b1ed60f0417880a708c210747c8844f01521dba053c08301023dac03e8eff099e01cc3c6920f23aa486c33c80e11ea60a247ba40898be601f403f83230f1a468c05380891de60f0408181c0814f0c8c3c882af21f6150c26781f7010201fc79881030af2058405383e90b4102262f98323241e133c0fb80cb019201cc03f82f10112486c07080e31e663cf41418adb0c19049e2f9808300fa01cc040807f1df63e2479b8f67024e3c7c0448f8a824f020c7c4807d1df61b1c0148015024e02a436c844f0b723e1425a8499118d049e0658126811307c408184210992150c2bc81f906460c7c3c68791234634e487d81c100ee0c840ae82a905560224045815285972f0442d42a381023d9211fc2e1068d089e36383a305ed00fe06580c9018e02f4181803f0d9609dc1d08c1d0d4a1e841c8403f860624f42f9817511160b2c45f83e3007e0f3443a403f81063e2421084c901023d9c03e8efb11160d6c1d68713104e3c7c0ab84610f1a1e4c15191770fe63d6413f82831e9e11e401f8227047d0c0e49e83030d960bda181c88b05f61d9445f42fb87c63de217bc2770c1e1a941c442cb87360bea053c08100fe3cc478c8f6d0646029c0e0417d9dee3d2c1658f6282eb05d40be88dc85d7032c06385ac84530f047c3417d8d8e44740408f6900fa21941db83af074608a4141827f02fa3dcc16d8f51057e2062114c5f300fe3ce40408f690192031c00a80271eb608a43f9875f23aa0bdc7a8825f057a0baa17bc0811ed208a403f8f3900fa3bf406480c7058e0bae19287e882fb031c01283a3076e05a479180811ed201f4141827f1ee60b6c7a882bf0e2a210a0bac0c7004a0bac46e82f706060edc1d783a302d23c8c4108f45004a00540ba817d1e161fb47ca430380fa3bf40418f93002a02040138f8f0932231c46885db1ea20ebc144825f0ece11b217bd11d0196032401386c90cca082c176cf970bee3d6a175c92b018e00943ec88871ef60edc41281691e46055c47d42e981023da40418f931f2e187c49a889f12490b9e31784f485cb143c34485e102dd0b4e31781c88563093463242ad93be1e52150c24d05b90a7e21c8794844712b423e422198a20f345a1421d8d960e4210cca530bd508162e586390c321b6a100c6af08cd07ee19f841883df0e241c68203193205aa0f6c59f1131006600c83dc83cf093c318826683b3162422081b683af00d48aa41d58b261f72078c58b03f5011e02380f0837b01442d8418f8a2a1d2a0c6c63b0c49061e27380fe830718bc0e3416f8b1606d20b6c39508bd056684485f920c5049663e8bd307d22dea091c2a517ba11dc5f14119860e082207ec4d702b502de2c481ba815f1a2c2a540a98aca1b62047c07520d642cc2ff90ba80eb01d483485f520d901d62fc85f7216900ee01d8fa6807b3eac7f681d11ff900ee7fc81d11fd5007626882f680230fa43814005880a160c2d786af03ae0764008852d0b7a007401e8ae5020201d40a086e900760014054808f081e02bc07e408f83ae0044296801d007a160c57286af0b7a170c26c8a61082d001656981010b8616f426c805701be10142d7840f04fe03f408c82bd0c5a0b4c047821d016e07ac07f8005006a0cf2002cf191e4a001479640ff861a1982047c2d3057a03f406f874f248a03fc04782e705d200d47ab41198bce12ac1f040ff8eaa472407e80df05d901d60eb80110a5a007401e810115ca160c0ec84050b5e1abc07f82bd0dd218cc08c80750151046606f803f011e1c84156821d03ce07a40a78a4c82031f2c0c3817b203503fe07f803d003a160c008852d0b7a170c0eb86af020103fe01e801d002214b40ec81d7080a16bc07e80ff0832075c008852d003a00f4572817300ae160c3578361028a00ac1f68d1481fb03f40c3817b202d03f607e8f1a82032b9426c8a6081ff02bc054c0a9030e320a057c0df015e0d8c39080b7055a087207ec17d1eed02a67aa817d1e2d024635785ee80eb015c1b085e70fcd019601a8808807b076400e801103ae02142c1852d0b7a00f44a281e10402344201ec52d18a900762c180110a5a16f40eb801d040a04140c7401d8b0614b42e1801d0b0614b42e185bd09b21abc37484590831007624480030c0e056400384188023075c2c187a500ca048c0c180110b8616f46438cfe8023019406f81d703b200f429085af080a03fc0c687a500ea1abc00885b907e60244085801d256e03f405481e9043a1d443a78305248a0fbc09240a99e723cd479e84c306f60df479b8f2f03da0bd4680409181be16bc79380a91e46) (q (ReplayFast.packedGroup 6 0x2043984035a08605ec80c400d801a1f6401a83b706ce031c0128169002a01fc0a2882100c600ec0bb8181200500ee4118fe2806b1f64006803b0192031c03f8401006a224c461887b07d240ca01ac75b0076032406387d90802003403180cb0102009c03f820b0532021c01a83370cca00440398075059622c203ac3df07c621da039d0390bf240ba01ac7d90076018c064802704160a5c04380c7080200340658663006a1ca445540358c2a00d44588921049e0f2442d4035810601f4039808100fe1904818903d207e3ee482082f107ca132406e81d6801b00ec00683b7006a1f6446188930192031c1ff80cb10f60fa42d688b711de22e201ac0c9018e003401d83b707fe032c01a83cd10be0f7c2d6886711de21a201ac00d076e00ec06480c707fe1f64458808300fa01cc0408713111e0f6c8459089203241cc7e884c9084207c408180dd006a19fc1539154801b0d9c006403b873e1d92006c0cb0192031c05e800d02361e8401d80751042020c0bb818118d640342bc88cc8077018c410818519f1003600a8025028a020c03e807f00f600ec006807707aa206a03bc077116a032403e8027041e3e847fa80dd006a0e8c23d85f30bf2082c7f8407b802a00940a28817105601dc1e6882e80ef031c012839f076a05a43e140758196031c2b285a4807f18bc38e400b807e1f640054043913a0a944864011815217dc2fa905c8017002c0448011008600fc04089351256216403b88ad054a01d406f86290d0601ec1d0828d00da071a03bc00b0112004442c8935115a0a94053807704fe0a8a053c07d01020a1c05340df808624ac49a80cb0192020432f89390c7202a605490808113010c01f80cb01920204044839f06820ccc49a892b115a197c49c8859054a18e47b79081050a02a62fc90608113010c01f800b01021f6449a892b01120cdc42c88ad054a02a4142828f00f502a606580c901023da42fa86651edd022606480bd00fa0204044834680f7416c2fc9074808700fc4f3800a807f002c06580c9008600fc03d828b050a2bb4054407b8eca01ea054c6610c1901ee2e780c9018e0fe40f380c9017a0d1c57682890152222c45f82fb127901d67b485f91ead00fe06f800b008601ec06580c90cca01d401f82e8811718c403e8081183501ee03e808100f602263188c1a80f70a2c14780c9017a1d941a3862904ce1a5c88e80c9018e0fe4013820b111622fc456892b07b60562021c0df008500ee3ef803a80ef01f4040817d00ee3bd415f8ef880ef0b0c1638f4c8087002c041807d00e6020403f87650112010c4458935117e1c4c456812707b63cdc7b38efb1f123dc478f82a9054a0aac07084c9084207c4081807b03a6464c23b8749011601da021c00b01121d94064802702a602a410588bb1126049c2fc80431eb1054e005808901960324054866500ea054c314867c80eb03240658665004e082c03a82ec82a703240658665125224c444389250c760f8c7c640a98196032444f80a90c52198201fc03f00ea2492093c08100fe3da41148f3880eb17e403a40a98b9e1b1c3078ab70fc1022604480a9078a02a443b80c9004e049c88e88b10d8e0f8c10581591149049e05e8015024d02a63b288930eca00441e4884681131d94054401180fa0204388400b8016022400840df8192031c06f40118022237206fc76507f102a605488be8023037c06580c9018e01f40148015004e01fc0a983b7223a1b84363856b032a066c2b481dd0806082c332844f0eea05740b0828b02ea067c41c8931114a0044443419f931221f4395889682eb01f403f81dd110a20dc38288a082c3032c05e8015004e0a4c340867d04be18cc283415d876e1b840cd911d0d360ec20a9c0bd002a0caa06fc2eb02a602f400a80df024e1b8206fc0c9004e1b1c105869b017a005436b876501be15ac19540df819202f400a802701be057431983470526097c0d8819b0655057603e8025002a0204013871d0b1216340ae828b05be097c0d8819b028d057606480bd00fa020411f829281bf196c06f4153a23a054c05e8015033e0caa0a9c0bd002a064c093c3b70655037e06f812711ce185447541278106049c49d891b12662b4448741278c2a248448b891f059e241206fc929123224944988909059e23a2054c3c51159029e14087728017002c044c7d911b9010e040807f1eae0f04797400b8016010c0ba40758192009c10580cb018e020403f8f571e5e01d433184031eb21dd41e0889310ee0f8c45840758192009c10580831eba020403a8f610bea2492043c3cd10d9010e06480270416031c201803f1112249449b88a90bf20fa47ac403f8e260324013820b01960204332803f008601d42fc888712620fa445240759eae187c7b040439ece187c7c6403f8192009c10580831f123c947ae807506de221a005c0c9018e002c01f86cb080500fe01f8043019603243e6403f85d600fc00583d902ea0324063808708061f642f9808300fa01cc040807f127a244449a88ff0a7e15142a18f991e023d047b684c90842187c23b81f11f3a23b4302872f1ebe247417780a70f81021e30780438016032406384c4807f0bac0058083010201fc01f8f311ed63c647b68579010d00fe01f800b018e0094021817101060dec7be40438016021c0638025008611dc0b886cb06f6) (ReplayFast.packedGroup 6 0x8d64d58b3684432d1c4f18213163505661ef88e282a7054c0ac41db97a20f44506418f8d361a4c35086a717b105a64c08a4e82bf186c5f383cb145d0436086816882331a9434d86a10d4e08dc94c81190c15018635280610d36057c11a8a5a81db1ae43598bae80c3076c03090ff019604ac27180d70b0209ac26e85690ace153c1a4817308a608840c780ed04e21adc28a8239199a0a0c2cb910d0a8e330c45e87b284e3153c0768ca70b0209ac26e854f04e2164c65942719966286c65782cf04e232248868ca883d31abc1dd40ed995a43fc0af85f3097e114c66385150d6e16442a387b3059a0c643d68803102a1f2493b88790d9e2df42da81e901da339489283dd05f219a432982b322cd063e67184dd04d6153c1a484531962145418e823f04fe1af40c7854719fa1ecc88688bd1acd0c7687f84e31962035c2c0854f04721af467542398692114c10483ea8443137487f84e301ae032c2c0826b06921a9c290845300c20f8c88681f1186e31cc104823907da08842a7851507de0fac611823f04fe31bc6b383df0b920c721f7cbad0d8a2f121f6cb11190108e62a7823914aa1b4c3fc90cb0f620fb428a85470b22165c6b743ed9a663514630859318b21bc211cc23918860f3459442398a9e1adc28a83eb0fee1fec3fc87330f62172411c85971a550fae28a85910a8e1ecc3d68733218a1874310908287c7153c22983e307d60fb42a78cb30b26310c47183df17c10fb635b85150b2213ca1f5ccb119c6164467585150d7a063c2a38c57059a205437883df17f90f8e229854f0505063e28a818e8507332c6538ccd198e323435985150b2e063e52c818e83b70f8c87f84dd09c6035c0af858104d615a42b3854f198232d465f83eb19761a04352869b0c160cdc14181db10150fae65e8cbb0c7609c485e8cb7221a1bb21f2ca471ac10f8e2b3822e825704ac09c803087c30ecc89343dd8d7a28621e0c6290af50c9e0cd8326876f16245d942b1875a0ac21d8c39d17390e5e366839684471a5434e865b0c1e139426e80ff000503d607a82228097016c02543a38d7a2f0a1bcc01706f10e5e35986c086470c8c2aa435786ae175a117cca51982165465a414580aa08ba078c05500620514346825f087e03c20f6c4390aba07b21c9c511098d0e46316820086df0f6c1b7438f87be190a0c4c15703110e0e0ab902086d3055c1b4437f8a1a1fda1b4c3e9069e1c1a0fccc2703f218dc275836886df0d3c3a2432f8b0e0cba1b6c567094d0dae35586d086cf161c2e14365886e2e621b1c27712d90d862ad8bf284ab09543ff43478b0a12f21a2c58509fa170a19ec631066626ea19dc33b1b0a191c6c5433b8c7619046c043259b12364431c8d8e806b00d47bc43238646156c2b08c94864726342a9898e864316240db431f87420e540a44307878e2992182c30904150c0e1e589c685f70eac178c1970d36064a177c5650dc10bb602381a085d30ba455742eb869e1cca174c551156105ee0bd860a85bf155c3fb42cb87be4a52163cceb199a155c65942c38c3633aa046c08d138a0f144e1408d879e023215fc3d707962a52157c46521fd0aae1d4819685530f6c1f48c52854f10e4493403b875a160c09d81cb0d4e146c28e803a854b133412c81be854709646334289963206c213fcd730ad226b2137ca3907962fc20e7c2590dce073c2d3821a84230844822423f948e35ca027c62d009d08a61d68c64844f13b4338420f8a361e120fcc62d06761a0a0fbcc73043507ce3a981c483e3110c407413786a20e5c09b824083131b540c487411005077608b859c83af09340b641d38c660b8a08dc35105720e4c3c084128203040408d41cf887e111c2978c66838349ec1ff41bf8c62070a029c44d00a607920cfc3e9069e055c2ad870c832b0f64592418587922c2a0bfc2070b5505f612b8143043505ee3528697071105de318824f0fc105d637d86ff0fde339a0b8c5090b0a142a0b4c20302e1043e02f83830d520dac08790af0a3d03a60868c8a80d703a4035404f8c56013a0a3c197224201540a341618c5a0cdc150415d98b60f7c6004125824a30cc1ed8bbc82b32edc63b83db1859054e0a98b7907d22f420a9c3e307be2d82093c12507c60f7c5b1411d823a29d453f83e91555047668c8a7d07b62a5a08dd0451e8605fc805410396d21152070c3c51509037e1e689e881bb348426940c7906635e2054c3e3199d029e1e883c51405023e36485b681170f345984089879e0f444e3407798960f145f4403b97620902005c03b10960f4c03b800b116a2ffc431407f86820a6a03bc03b078a0f3c4224075828201d201dc03b001701dc005407d84ee0a6203bc08b10960f2444b40758b162b2a005c00b0ed22362039c5110aa61492031c513023a1492021c395224100f603e80810e4d00a60e7803c802301f403f8364801b25541e7897c8017002c065802921fd002e00587d900ed002e044800d0192031c013820b0eca0fe400588ad112622941d788b100ea0562005c00d0eca02240058063078a22fc45d80c9018e0fe4013820b0196020c040807f075e0a5c396824d00e616b4332808f0022419c2bc8043109d02260068077010f0ebc3ad407b8d361a943044077801a22b403b877f0e2d01de39e88ac801b002c0068875078e22b201dc33700fa))) (q (ReplayFast.packedGroup 6 0x5665cb8b9516da2d545c48b870b2e0562054c26b07b602a45cb4237846e07322d8c4c117dd169e1e98ab88b4b0f2c4f84307860e12ca2d0c3c9157d0e46141839109a100ee2b3803a8b032e542ad8b868933129424c4467894a280a025c13b0095095e21b86ea848f06d4233851d0a36095c123803089a3029c2688bc680a7162c0e581bb0a36014a2bfc2cf17cd15ee59b895f0ab62ca22bcc58b028211e41df884d00b21e5a259c4b31501133e2678bee88372b64596404d852e0a4c026841a892f125c5f745698282010a107c6a3041d12be0f18bee81ab07fc06a878f095e1cda2acc58b06da04d42b385bd0226077a2aacb2f07aa28ba2a8c7af05bf1c2c16f43eb946e154c514400180020faa0a2c00102890ace00082b282570004095432f80020cba078c00101e10bce00082f28077000401d42a380020a8a0e7c001039d07de00081f6854b0004152454780021c3a2a2c0012361025600080948a7f00045bf44cd80021332214c001085114e60008cf28a5f000463d452b8002336a292c00118e5148600087b689ef000427b451f800230da198c00106610b9e00082e6890b000424244078002101a286c00121b9036600080d8806300040184507800242ba27ac3d1145913ce5328121156113be1e88a2689bf0f4451944d7811228541eb8a9889a731441e88a3689a30f141e58a1481ab03543c744cf878a31421d9c61b0765132e099859a83db10e40f686850d0e1ce42ee44c9948a226224cc4991405131e4f28828898b27944b344c1879628da0f1c3c7166d06b604f8aa903c611bc0d644bf879a2cba25cc3cb14690c1e1e4830689670f4c58344a5878e26e224cc3d5160d125e5f3861b17d9125611d822888e318cc04f82e088b30f1422c445b9726186c5ca4459989e186c6284455957e107619983a708310ece522891285b3154c5f042cf878e2cba14ccbed07922af2141c28307920f1454c428395020f3c5e3415582aa2f7a12fc10117cd06265ef83c9155d05561e28c4082030f1462440e9878e2caa05fcca1177e3352030c00117b5017e167828280bb2f842a98bde80b7000409e8c78802703a40b54001883a00040aa83ab08b6016a000c4b3000202fc00986af0b161ba402e81550282113416c819880bb129420e405b90920f2444a40138026207c46d84990026017402d8573020100862ad81888027018414c841d0666215c1d9805f00b60a5c009825307a621ca009c0610532107419988570766017c02d82970026008412f84550971018620e806108b20ea4238445988b20a6420e805f00b6004c01083330766097c14b445982aa107402f805b075211620a6c2590c6231fa030c41d00c20ea422a84b281a30ea420a40618a9e107406884bf00c2125c0a6878f082a163c1ec849480c312fc030856c81a30a6420e800101a202fc02f805b0026008425f84c106820ccc14b850904be1ef435684688983107414c80d106820ba225fc3b308390a6614c8154897b16142994299883a017c02d83a7053112e61eb883e896720c41e58894894b0e9c0aa4499883a23241d983a7103e218443588ca892f017402d81a0892b238c46f44938b1e18fa244c5630b76238a23ec51105d5119e233821a88f7050425d86a702dd11e60a084bb0d4e072a236c46d0435115602e805b08a9116e20e805f00b60ccc22d447180ba016c0d4446d8d4e213218bc639062d0dae30c836a88cf1a9c0da42018c620802230c24d09750dfe10b837e88bb05041df436b8d6a18e41b541d3813e074a22dc24d05211166129829688ab04cc0d0444d828205bc210c6a70361107645983c511290fe6316853285f318e433842ed813e16342c7892f0afd0186634888d10c1012e1d986af0be216641fc841d084244843bb86a70d421a6c35283550476153c2b3856905da2ec4025806118d2233c17c805f089a115422d83410531115623086cf00be115422c885508b9118635b86b9110111763fd88010fa21c242f18227086e203c462445b879620f222cc45508b21e7c36786b711ed11663fd87d10b8e234a22ac3c910a1113614c860f068205d2221c6b70d7229e41eb89f685db0ecc3bb85f10d4e0edc176830307f1108609d83a922421d9220ec13b0752104c2cc430387920c0a209c419051606aa17cc3cb05f10fe609d83a90eee17c435383f902de104650183d71501103e5ee84ed17d90fe61d4813b0eee0fe2200ca8d07ae28321fcc13b0b3201641d491210eca17c41aa83f9080222540184401827617c435383b715020bb41eb8a0285db04ec1d491210b16077c0f2866d05d90ffe1d4877687f30d4c2f843f38c5e11042c48804877f162c0dd43258c720c94338401f805a007c02183bf02d908ce171823287df295c6bd89791b150fb631787e083a3411c7e981d1206d03b635b80ec8127130424b84ef0e4a024a1f5d0af03690f8e1d48410840b1ad410243bb879a2cd219dc56306fd0b6616c81e4822307fc0884325892a188a18ed0c9219a1bba166c2cd0aba2ad218cc3cb07ae2a1215fc2bf14260be61e489d685d303ec28542cf959a332c2ac899a859b0ba4563427186760c92079c58509fa1a0c25c80f304e10ace353851b0a3a2ec425d4283959a32c213fc69b0d4a182a138c4b9105a12ca135c0a917e108e6127833701eb2ba422880f505c5) (q (ReplayFast.packedGroup 6 0x153c16390c301d22b3c09a84a700a61a7c0f440e997ca091c02580f08133026488d87f92196044c0de83e9045e095c32280e907d2446c3fc90cb0c8a0d3c3be86b306e2098459287fb0c6e1f443598cbb0b92191c17581f91971095e1a7911b0ff21df435983e906e2098459286370ff61f4466385c90c8e0bac66281f9048f0f1c59641f982820b9411d827f097506f604c8be503f2012c0de896683f31acc2598be30b2607e20decbe30b260e9c244411396aa2e2c88d87f921961acc5c4859303aa0f245718637022629da04ccbf119ae2e5c67286b90b921b4c3fd87d105d6091c0a0826b05c9013e00c805d00c6131c02e8063003206f412f8099009d08be1f4911b0ff2432c6618645196d026604c8656822713ac24840f19322067c653404f80ba018c00c825f0e460f6412b401980c601743ba858704de15640de825f045e0aa42a7863f0b8613f4281857900a604bc1f88341082e081c20384850a76309c184804f052a044c0788019036d0aa688d87f90efa1ae42ac88e30b1e0d1c16c834f06e60aa45ff8315132e263c4af85c90a8213a218ac19f078e2ca216cc96717d62f745f0857d17c509be031805d037a097c13789e50646195c2c785730c7d09be5f3822f17be09bc2b084c484df161c88d88e30ff6163c187823d0f1e0d1c2758bdd0872127c3e7852884bf2fc45ff8247878e2ce20dec06300ba06f45aa422f87b21c8a0dec3c717fe2bd20aac58708ea197420f81bd008e1d742df4099845e164c2cb8ca680c70174031828312ea0e44350846080c702a4123809900c60f14623896f1885018e04c805d07f602a4031824704be161c35c8155078a0a0c4ba862d07f2000c6268c45142e172428982eb0e35026602e83fb0152091c04c825797ca25bc5f0409992ea161c1418beb0c5a14cc34a869d0006026423784dd0d762fa4307929905020a1416e424797e20f1462941598c561842031cb6d078a2d5202ec06317de130402e806317de0f141e483c718a22afc0ac8b36835b0acc0e5415982820cba031c24704de06b403183cb146a28bc4c081590ec5018e123826f092e13440318bec848f06b402e8247060e095c1e38b39165e2cd41f4823505b2153c24983a3165a04d44b042d987d20b6212bc247060e25d40d68bed17e2125c18a82568747014c04f8c2e862b0f6443742578f721fe486586b90b69091e02e858b035a1ae40a08247062a095c1e283c90746153c23c83bf00a630bc11d8437013e1bac55e43a382820e8c627832f15790e8e1f481410c361be446083a3188a0cbc55943a38b2e32b2197c3a70eed095e02e81ad048e0c5435c8bed092e095c2a7832f17c5095e0a0858b08f20efc11d8256865f1e2c3fc87b1065e02a4025896707462f82197cc630df10c565f3825f00960aa64c9819f1951091e02e80750282162c0d686b917e2335c67483c50792314c5608247086e09ac37541ad80ba2d540d683c507920f1c5b68a7715ea012c4b2858110fa162c0a08247086e2e5c5c6845b0f161fec3e885e304d708ec247405d80ba12bc02e826b094a0f1c59c8b2f166a2bd411a83e905520b664608b328553153c249887e84d701741838be717be2fb45aa8b0717e2125c35f83d50f72280c3fd82d90fb613242cf8bdd086e2aa42378beb0c76302205fcbef078a0f2422a8c5080c7242c5f5405d817e16c405f805d092e057c25c405d817e018c02e83cb04d5018e05f826f035a018c1f483cb0f8a28d40acc63b1465018e05f81ad0d721b3c3fd823d02b22f7c5018be307ae018c3a38a8112ce045c1ff41ad8b4a2d5205fc159017e05d424b82c307d60e9c1f482a9062a32846738cbf0a260f2455f81ad0eee1dc4408431587d20d3c1e486bf074e1b4c59287f90c6e432c3be845906e2186c1308abd04fe17f2176cb850ac22592154c54f02f220a4099841318c905e638c832f0c7d02fe0ac82a919d6328466a8ce7172a2fbc65f86bf07d20f241a78513157e06b440888130fa208f43d680bf062a0dcc2db82ed177e178c293823b022e05e42cc899a835b1afc2f58ce2817f32842898cd5047a1eb42cf8747086e02fc08b81ac855305641d987fb0ff2432c22c84ff07b20aa41de83db0ac233d465143db87b20f6c1f480d112cd0ef65c2856101a22592154c7ad055216e41f483c9077a328c6608ac10902167c522846f086e2aa464945b98f5a08f45ef8bed17e22f8c2cf8a450a261d1c21b8bdd022e06b454087eb17d513fe0ac84ff0b6e163c3f88ca30ac20f6a2dbc54f0c7e226a1edc54f133a30e41d4813307b5124e24987f089ff05641d987f9219611643fd82a90d7213fc2db41ad8b1a06b227fc3c90b72325c559859f066609340e984fe8b730e9c2dc863d155d16e61d3823d0a261d1c17581170b921ddc55d45b797da2fc42dac5eb17d50aa63d6823d170a2d545c482a90b3e0f2428987470b1a10dc53b81170359116666b8cd317ce2e3435983e90bd633421f5c45b17190b0e66b82c319d10f6e2c381df22ca06921d9c6d10f7226c2154cb8517260ecc5c1415982b21342135c3eb144d056613583ad01520fec0ac85fb06aa08a409983ad0b0e077c8b2913d0342034c140827f02ea4242135c0a907f60c8c2b990ab092e116412f40a9815209ac5b64159913615b41fd8159211a09ae05482a9178d) (ReplayFast.packedGroup 6 0x2b340608105009a094c0878101070e0a2c28080c50d01013600f8629048a0f9c0188105021603cc0e3804d01f20e1408792990202002414282db01b9030600f86290d9a01a404680b901e6059406d82530292043c3e383870502030c0608c24821f25144af898f02422632018c00b0061036e00f862918fe007c31482670716071c046804d04ea1a9435180db0d9a01a405c80f302ca05244ad811482033dfc7ff8181208903e606d81050a6903ce22085e903b100c601884cd087a1f5206dc00b038e10f417340b998ea023600f80db049e1b34314808d0ada02e4222843d001601a428f8429137e18a41a08d2f0d0603e40b540db803e02e4222843d001618a4122803102c60e8428f84290d9a02342b682670d2e07a40d482850d9a18a4046806908a21b3444d856d095a08cc16d8d21138e13cc55740b98d9a007c314808d0ada002c0c181c90d2e290c1d084cd03d2058c14081a8811b002c2f2844107e607242e9812a80871b3400f80690c52002c36587ff15da173c02c8043011a15d456680b90bca296c13c828101b6051205cc01f00860952046c0590b9e1b2c005808d0bca296c28f8279028a00c4283812b017206ba046c0590b9e1b2c356800b15be112c213856d1136108c3da828101b619dc19a810f06ee069a021c01f0ffe173c21e8784803f007c0bd822f0ad215fa00fc169003e312402181d70de5010e0b48b9a803f04040468169003e1b3430b8c4b193632ac2a980f3079a2cc41ca83510f0e010c0cb8573022e08ec66c83450672323a0f1c3cd189503ce1e88a30816302c431584fd137a03ca0aecaa307922f4a046c16902f60574636808d045e15a40f1415d811a05ec0b4815d18ee0f445288569173d0576046817b02ba084c1178569079a2d044b18595042e0cea117c21302f60f3445181d704230f441e789ce832b0f2c50e415d842605ec0ae821302f606540dec3d10f55065610982110d6a05ec654859517ce28bc1ef8194811b05ec661817b02d202340de89b518ee347c1e68d3f1a6a2d343fd8043047a19320dec08d02f6255c1178235134206f4686423582f608444ab808d045e1ad411a859509161f244098313059625c211ac3c5181508be0b4898318b6317c2a88b1b03ae08ba110c3c917a105763c384be811b05ec4ab8213011a0f14616408d82d205ec1088213079a1ad4046815d167a34343c38595032a28fa046c17b011a1e1c597408d82f605a411081d7011908865868b4104420e3a10ec78709ad084e0bd8169189108460bd801f02d2292c5a481d70df907061e283cf151d065610982d082f7007c30b816900ed03e61fa83b1073a002c26d80d907c203e4917416b8682298a0b4c1650201057e1818be70c2e28c41e58be8827304e41c6415187a228220a2c6af0a0e14fa09cc35106f605ac08281b0826f050c0af408d87a20232058c62b140101b6340806d052901be0a281b4803f0404366816502d201bc0588b170af604040b2816900de02c459487f70ff22ce400f82770d9604dc13f81510a9213ec33d862d144504de31b8b2507be2c1a058c2770d9602c2037c1690202059400f8137165201bc2a7855302722c9a037c10102ca007c03782770c1a054427d84e310e219ea037c10102d2059409b8b39032a01ba0b4c10102ca007c1e68c4302d2156c2a78d23027225ea0b4c10102ca0f346218c5304ee1b2c88d87f902d218dc13f8549188905a688d87f92196310c5378c4482730e8413b86cb03d2002c09c415184ee1b2c8a1827f0c16183434882ae803f09dc36586cd12d605ec2ba8acd003e0544058c351072a02c20a8cacd16520544596401f9672007c0b4417b92d609dc1d0813716722ca40bd8b2c832b18dc0ca4169872a08420a8d11b0ff21ec486586b312de0f742ca83d90c6e09fc3068453043a05442a64165873613c20a3c38d06f2051a058c389071a32141019261180d01be1d082770d96002c05882f7069a09fc27281650cb20364179806f00f904de1d082770d9607a4005813682031b340ba81010d9a0f2c24b41378d620d4409b80b1071a151c0b281c08273083c4b485ed0272151c3c2842318390406080861b0d9a095c0b4801f0469095e36683c7092d07e61e68c4e837b16541bf415f826200c2080c15f185204040de415f8202057a0f4c35911e50406366817502021b340f4839b082a05e41ec854f058632a465b859711c507a600f8b9a820304040fc8d650c32358c00f8b47078e307a0f1c3cd168d040608081e303f2010c0a08d1d022e1e1c4d982571a79007e365878706a2002c00f839504ee337a0f1c10103c62d2a080c1f903d21e1c30c800b0086007c08b81410202346c69d8619135e095e16f874282030e541a886cb04ee0e241c68101048f0fdc0b541e98d9a0b3c24b417b8d9625bc0f4863707b205ea117c22f17a104063668100845f0f2455041f983f228ba080c101092d07e60af83cb185107060e08c1d08ca1e1209bc251026d07a62ca85571019078e1e38c28837b0f2c527415596da044e1e68af4813302645b640f1982a2af2074ca3107aa2cc204cc3d113e10176027805d17de018c5ff81e280c7013c267405386aa0552027c063009e0f2c02940638032013c50183c9138e1074252405387aa2c1c1eb841d1501013e268801980c6017400c804f0132)))) (q (q (ReplayFast.packedGroup 6 0xf3c1e28195150e07ce2888c3f059107c60f88aa507922f520f8c3cf078a2a420f4c6b70d722b241e28b5a83c7137c5ea83cb1441076e366801883b30b8c0ec82e083a711c40e981d9865208220c7c5fd049a0a44004832b0ef6030c0c741c983ae05dc05840f9849a03e43bd41c18d6205f45c0411985360464239877a835f0c8c0d6c573213906a615983b700b501460288a9a834f00c40d38cb30aa6328a0d3c90b182505ae28c816a829b01d40a6419d86a604dc0f88524832b2a745428ac506de254a057c157015e1d12015c3ad0a4a00aa0c4c3a70d4e147428d8060830710041e4912e82df05bc0ed417b82f628441e489d482f70f2c1eb8a9282cb18cc0b2416f878a06520b5c77d02ae1d141ba822505ea09a43af82730b9a145c13d41698c760c72015c539005601820a4c14108f605bc12e8148814b0e9c0bc401b8b0e0e9c20c841500b60ccc19f802d003602948b581e0802f005c0b3c2d50cd505961d386b1049a0ccc2fe811905b9058e1d680d1081a080c62a416184a21c020afc4730db9057619984a0824f248c1ea89e0824b049c092414f83820572036c6b500d9044608881ff029e06c20a6c141035905165388650818303041e483c714bd016e06e82510486016a075c3cf059903760cb8199027a149202dc05b0a4a06c205cc0b9079e0f1453940b996a60f2453a4055953a0f245e5405187922f22018c6cd001600c402880b902ea051435c80eb0c6209240a681e721ce0eb435285d1086e01542ce8117026e03742b088e481d700c405c80eb0c320a62075cab90792058a05cc0b900a2057c01880eb04a625fc352913f09ad057e028803102be03ae00080e98c5a0584126833701d60b8c14a8293075a0022036c6b70d722eaa028c0010d9a014402e830703ce1a74100803101d205941ea806c80a300c400086cd060e03a402e806d049e0f540b280510666059c30c81f882cf00c40f140518c620142074c0b901d103d6034804e81731b3403480b881d30c1c316803101d2185c19b80f50aa901460e9805105c503d612780f482cb28c430c8a3482c72fb430c8be8828b00045c786191725037664d8619193d00c60188177017100c606e80010d9a0174018830704a60512018c03109ad05261258506828b002c2908b048063037400086cd00ba00c4183412b8b1605045348479039614742864121977216fa08fc253045100c60058031019a44fc08ac43f06a604da087cb03078e2d9a085c2531a51041e1fc81612202000a07fc3b901f3002414d40dd817205dc0c48283060e02e412980f3060e02e43668b05086e037400083a718ca06644d481170a520aec40180f90792432453b40f997ca2d5486d896681e70c0c20840df81be0f141e78a9281bf2a9c1e48bd681bb0e9c632857302f1036e0698402818b094c1f640c195e20f4c5394053875a1ac42fd813304521a8402940b9800202c6366804e8143447c1e7822080fb2bf45bc4077833a105202ac8351331014604e85a8805310f4169401f82ee2812009c27700262c1200bc05100aa0792009c5cf0f6a108c52d40018052004c00b801f0d9a010c03686cb04ee29ec10787e30f6a10fc231800100ee03fc069840906c61e9a036cb350c322cc2018c253006100a6058806c80031ab400586cb0b9e09dc53d820f0f0a00a488481c90f6a088c33780d306ae00b400d84630dce03640008301252e0c9c03e406d8142005c0368ce1195e33a4323855b101a02362cb8cbc80db01b400b83c7186101de1b689fc80db004c00b801f00161b2c2e7827714f605dc10787b50cde034c3c284e501b2179421f83010dce06d4884832700fa0e6c06f4013803e010c046801300ee01b400f408d803e005c0468013802602c61e3861906b6007c5f4806d82ee0c1a009c017003e028400980b10ac20f4c1e3806d186102c600b80130142349c69288f91a26156c59283d90f4631741ef8c04802702840b98017003e1ab436585cf04ee29ec0bb87b50446034c272801301fe0d8c06f40a187a60f3400b8999157a313c1d0863c80ef186400f8b31114e01da046c043166901b635a86d30ff608f408f87d300da10dc11d81c70c622a4a037ca6d07922c3a036c6d30ff608f43bc890306b900c600581c503e617442e981368053173c365800b04ce2c143718447087e29740a24017803e18a401889cd003e01b431480290b06005c01886cd00d213f428180a3020d013609b82a2806301b400f80290c52013433d80310b06139c2df40318c5224b431485e50fc5005e00b844700de00c2026c01f0c5200a4366806909fa0132037c5e50d5a002c0e486a30d3a1a5c037406d8d9a007c03486290472007c31480290d9a01a403680b1009b01340b289be80db1b2c3ff85cf04ee095421e8a5a8087094c0b64029803e18a40148043009b0914005839506a2094c87382670482174409b8a1e80871b3400f80690052201c314800b07360d0469786831646136c19840318016071c1338447099900a602186cd003e01a4314808d01722b34079824507ce0594018804d072a0c7c087806d19fe042c0b3837b06fa030414a824f0d06140427c80a10b5600a450a81fd081503061a18337014200a4233406d8c520a341958287051e071c062806c809b010c00f8629048a0f9c01886cd00d2023405c80f302ca) (q (ReplayFast.packedGroup 6 0x4be007855b188503fe007856301d213d40078563188d03be40380e98d9a003c2a780e904020c8a074c00f016a1b341e6857a816b1b3435c8031016201a436886b90ff2432c62780a90bd6314a057c13f025e1332033c5cb05d5015e05a81f880a302bc4788af2807318ec5e788c1158603bc338403780a20f141e78a82803f18e4113401d812e000a007c01d001e2e4200ec00f003a31841e28c0c803b007400786cd0ae6007c4c283c512e5007e0188038801f003c05c80b10062015c096806d0d9e1fec3ed800f0c6203a45c78b9306d62b5c188829d0541003e0338031006e015c096800f079e2ae44a88ab1003e2af2007c0b10c62015c129800f0d72439c13384370d4a077447240f58f0618c413386a501e900de007806721921fec11e86cd00ae051c05880ff086e01a41e883cf220e272a007c0672192200438487fb0fb61f4400e86cd0ae600c402b812d02d6003c01c803682d7051c00e8054828f015c09680e8824f00c484e4057803a015a080c3d113e903b61e68ad480f308ec21b80ec80d70bf4105404d879e0f14543400f9a26343c2e58317040a0dac562829d0622093400782a119da18c419287951a1900de4d189a70b960c5c102836b12a60a74188824d001e0a844cf8631064a1e544d0402187a20f3c4e4401f82ae43243fc877d06de200c3a088010e120adc35c85cb003e013418b82050c720dac17c86030636098c03c9205041a1dac010818b136e00dc03540ff8c52439a033cb6d188625ec00e80310d9a15cc01cc1570072408c033894920023e6c0c0904c807300e44a4836081eb2c74297403986c200e408040b587a20f3c4e040af879a0f444ed404d8b96192422b8600803f172c3258264803b013400f806d00621b3c4008709056e1b3400e8b6d171e2e44058808b077202bc53b831700d22e4a057c6cd049e01a40b58b92803b013400e8a050162022e1298146803b013400f806d00621b3c3fc877d10020adc366808b189a312c6218c1112f6172c05a83b9162e0d2c36183750a2e098c07a862d066e01a40578c49003a0ad207ac0b1189e093c0b540b5849a051c058408b809a007c03680310d9e1b3405a80f510020adc03680310d9a02c412781470772022c0b583ba816b02c41278147162102be3d8877d02ae152c05785150169013626b801f0d9a013431683370162093c17180e901fd041e316824d066e0b8c2c1809107f6000c083923c809b1b3402683b90162007c0368891115e093c01886cf10020adc093816b8b96081431c836b053a180c18882db04c234b2026c0b1049e013207cc78901f206fc352817c809b1e0c31885e50492071c223804c82c31a9c0ce40538f0e014a0aec55d03d9052601482e6828f07f4095c0750291043603a812a8217162c23c40298ba200a2084c381021904163c181ce81f31e0c15240dd8a56037200fc02b003e02c2076c471181e2aa202bc6cd077200c40d6402b806200641d3801b009600ac365835104ee075c453816d22421e1c1c4823b022e05ac08c818307b213c43ac817b0fae0aec03988530d660862015c02b0032006c02586cd01da015c44d40ed8056006400d804b13ca0574066c1a702f500ae00d801900960e9c366802b0bf604cc11480570ada06ac0d2828b021a0f8a02bc133094203442c386548057006c00c81610eca00ac2ea804b0062015c221816b0d9e013c3fd8183047a2c7c1b280cc80af03e400c404b874e042c025401b80360d443658019074e011613b838d2242041412383888037006400d854f03920e9c0b280ed02f22b3200dc019074e006c01886cd0359006e02280190d9a050403a858b0312072c2ba814100ea0e9c0d4801a808b072400c83a7008a015c08486cb06a209dc0a3816c8213072400c804500ae013c0c14057874e173c1298b1f019a015c084404f8d9a1764027416b8632281c1e489c882cb00e4505803281db03b41eb83c9128227b41b08a0881db03b41e5894d150e0d8453940ed9382272c1b0893e808b00640768765008903b61d386cb06a209dc8908389071a04c412340458392046401880ed0d9e1fec3e880450476094c3ac8182808b00640c481c9074e1ac40cb81990d420d2434d86a506a604dc11b8045030610fc58f404581da072408c8019074e17cc01880451741046608c83d70792283a022c031008a0b1483d4045806203b436787fb0fb61fe408c82ad0b92120c022873302ca29cc1e589c082cb05941e5894d02d62a1a0b2c9c3139624fc0cf89d882332a441e589d281f30ccc1d385fd049a1ac40b2811881c30e9c3bb81430666063c94c80f880331b3409680e109ae047c3c3801882a321740a881e881c31b340bb81d700c5015602a83cf01c106561e883c5128104b601881c909ae07c409681950a9e0034100c01102820acc5da41ff92860f5c4a741f993de0f5c53a41f38b9207ca0f4c85d179904b6365835104ee0e548908389071a04b4235419589ae02e40f486cf0ff61fe411e877d03f202842e78253163e10dc0fe81ff032a0f245e59107179906560ca9107153d07fe1e783c5032a441c54341fd80ea14820fcc1e90d9e1fe43be87fb0172135c1568ba10b9210dc11d847b03f207f41e48bcb03e62f320fec195153e11f453f41f989ae07a41568437174208ec23d85c90d9e1fe43be87fb0172) (ReplayFast.packedGroup 6 0xe1c1958143033101f6296843b01fd01e605e80cb0a1501862c481890642072c21d813102c20182028c07910ca196c025839f00fa21040288a2907962f82028c3ab02ca40745dd805100e6427c0ad8543212901f66648ce913322e4c657836917d901e62b2800e80ef1a9421a406d826e06c2026c04d00da16c2022c3510d960112036c3ab073e0594036875b0cb6210480e90a107561d6c683841d00ee01e40ab8ca90c2a32aa03ccb8f0c2a2e3203bc99512a20b044c9406d873e33a44cc8a35172632bc64f808d0e7d015e4808ce8809b013402b85b080cb2bac1e48c3a80af0ea420c83a50ad60bc41458162809b16c41d486e1011e0ea43ad865b00ae196c02683a900da28d4032909f1452165451c40658c7248aa026c8650cb6013402bc8fd075205cc88e869b055606c40cd8191083241247c1901d13a203940f58fd500ca087a026c3a9009a015c036865b07520444039911d0d360aac20c82e913a2074442085b280e7035c906406d8752014402bc07705110146103817f01ae100a026c3a90c7a05ea010c3fd086900662988ce4801f0eac370400d801a003c5c8400d804201e40068019001e00c402b80e9009a03bc35b8088809b2b24026807316e5008603c81010031003600c8021001e0034083806c809b2dc42a98b72807714441534019803201e4007800d0132132c05c4019801e00645bc83c516c1006603c803b001e00340188019009a1adc0778ac8809b015c36886e50ff61f4402680a707a210e44f9401980f2003401880190b92125486b404d96de0a7c5b8403b80420034026800f028e00ec02b404d80620034007802100a2159c09a809d077e03b403e843715921b92010c0790122003c0068021017201340998098804301e4048800f001a00c405c81490042029c2ae80b48043008405acb7707a20ac44fc40a796e20f4415889f480431b543fc87fb014e008405a83d113f627dc35b81f2816b2de456481f316e5008604f895907261a1c0108ba8814f2dc45d28ba307a21adc01089f48123003c04c807902020242036c05701f2014200cc01900d90246048800f006202d40538056816b02d41e889f913e627ec0ae89f4816b2ddc5b78b7902ba2dc2053c14900f1024600780b9001a0ac403cc079001e044a03ccb6d001f003c0f8800f00f2078a044c55300e71f940394079801a0ac403c800f162101e60078c4c809b0964319821b009a1a9451e404d84b21e0c10d81f70d4a096a010c6d10ff61f6c3e885c90dca01e43ac400f801a02d40b4800f0a9e013405880890122047c01040918a9e0224158864f0aa60542044c13b088202da026c0b5001e029c00681690a9e0134085808880430f441e789ff00410136053800f016a03ac026800f0a9e05a4006810d02090136053800f0a9e05a435c80b500621b443fd800d009a04fc08580210fa20f44048410b8b0e04cc23a812b03bd0136075854f0d7200c436887fb027601340de85c9025e435a026c54f0d7200c402681550215029e00680b502d20ac405340f9827603e2048c553012228ea09fc031027611b409f815584761bda048c29f1481013635c80310da21fe48658154801f003c0b48031009a05ac26b86b9012101ce12c807282d700c40b786b90da21fe43fd864f03e60542026c169001a047c00680b502d2003c15886b900621b443fc87fb00aa02840f9804c81231b443fd823d04b2193c0a8807380e6441a007c169016a00340078147027602442c185670376110401886b9086e1b9401d8210812300c435c813b0b06159c0dd84370dca25a434f813f0b0606ec23685e7012104fe09d89690d4e1a7c34c85830ace06ec09f81c1042104fe2b385788257011c3dd400f801a02d40b4800f020a04ec07c86b900621b4440087090ff60c3c366812b0b1610dc220806903ca0f14042817d093a0f3c23b8a88801f003c0b4800d027604fc26b400f801a1ae40b48031001e0ac4050400f855a003c5d0416982da05a40b5800d0836060c59385531651060e083880682d302d40c180b502d605b40c08b3502d22ce20c1c16d11050606366806882fb2fd45fd8a83081e429a04ec135013905b61e680b482ab0554654416b83b612dc05a41559986292466b407380e610dc08b81bf0d4a1672082c13b09ae03e6082878304b203e42ce8a69088e149205ac0b509a105260068147827604fe1d68776825f04bc11d8349043504be2e487d10e661e5428781b8825b00a4286814880771c6401d409d8b0e079404e859b06da159c3cb83be820f1c642c3836d026a159c0f281df077e19b422384410346141c12480468203047c00640ff82c206c2007c23b086e11ea006c00d001e26940068101130a003c2a780ff07a2251a080c107001a137c0804107801a003c2b08c9d001e00342a7820116660f34080c00d189903fe1008b1081d304045b8400d81d2003404c40ef87a227da074c00f001a0bb4007854f001a08040aa400d81d203bc006800e81df03a426b80ff01de03a4007854f04020f3c1e6894a81ff03a4077894f001e153c1e9895d040207fa077c00f0a9e03bc10080e909ad03be007855b01d21b3455883d30af503a607f80ef01d2065207fc97b01df03bc007856101d213bc077897d001d03be07f80ef0d7200c409783c50da21fe4865812d020e2fb45f887fd17d1))) (q (ReplayFast.packedGroup 6 0x17544838050801f00140068271020600bc1fd8029214a17f40cb80c7039a0194007823b20fe14dc577402b805611240a08777162900a63538076804f15dc41490ac804b00542198025120e015c218802f000a0a0c2fe824d05621a84004c69b00120132012c42508662c7c0284015800a0fec02b802d007e000c00a858d08fe016c211844d02b2001400683fb0cb6021c014401580ae00b401f800507f6012402d802701020054012871301ce11fc373803d001a01740438935122223b442c88ad0e76222a024c02d00921394043815a8093015c0168423089a00141fd800d0053040c014403f810610ac02d402d800a0fec02b804900be000c0ac802d010e196a016c00507f6017c001805700921634308800d01a6040c01f84b100ae01242c6847f00b60784016913c807f015c01f861302661a9c3528acb086a016a01fc057089a15c401f405f8092015c02f80610ce61a5488e406180ae001402c8057000a0124041805b001a1094226810300be18ac1fd857710523af4308405f80ae020c02d802d09c21984069830b00be088c308405fa27a12a439b4049800a015c0248d070dc244742a7869b0bfa065c0d8823b022e050401b405d80b608c4064866480b3047c031405580561ba2024c05700aa001402b8575040220a40244055823e014201bc0a100aa07c419c803680930fec0244057808217f435281e7008217f434d911d00a100a62b6889b0b4600a48544051800a018a026c29b00d60a5a025c5a117dd00fe414908c8043261c1e28976802f005c2df8b210041005e07e803e80131ac400d800901ee030c00b404981524232022c3790065010600284d6807f135421a4029948e08fc1f285911a91006e1c3832b0092066200bcbd905b5003e56e83c91855001e26c8508800b00141d380070e3e0662002c3a7000e0014099813d03f60caa003c029073e00145ff800f0052001c00d83ab002e15bc20a841905fe447434a84030786081c06a401780ea01f42264007800a00a41d58007007e10642c38199002e11d201fc029073e001409e8029000e0eac20a841905fe161c01f8167250e078201fc3ab082a10640cb86a107860b5c9608736800f0014014801b0756003c2b78007089900a60078005074e00a42c38419082a006c2b9814119ba1952014c56d009615d2007c00f17fe001401480410b1a0e9c0bc8045087a00fc06e404180520014028825300520014028810d1a1601341918bff057200cc1d38179024e14140204051805605342244029808a010c022800508ba01341918bff074e05e40b2876501ba00b40148079024e01064cd8cb1172a01041c1404d82662b9a022c005014a001400d8bff074e017402280568083339c64884ed199500ae2c5858d0891006e099804c800b0e9c015804b000a07ec0444007a23a1b8434d852d03610016015808f0036160c00282b9032e06643b286a106a6050c299806d000e10ec08a807f0c69001e015801b000a065c35385ed0aca1a9415c81c500b900165ff802b000e01640288765012a023c02887650056006c00380590082160c0fd8061014618d4299809b000a02aa028c0070056006c2c185df026201442f3843f0a1a14cc005807080a300ac003808f0036016402083990b06012c022817500e214cc31a84ab0b8501062c1852d0bbe06c43b286a10a4a01f4299843f0c69001e015801b000e17b40208765031101062f686990a361a8c34f8583011a0d7c098814300961ac40f7811b04560fdc11885ad0b79001e015800700361594129805c800f00ac00d808f00a2001c12985650b0616bc025805f09ba12d431a8533045a01c405980cf013602b405d83ef0082038c091809280bf16bc02f809902ea196c00c90bf216e42c47eb8f9f0936130c020876080bf09f420c4007811e00ac00d85650a9e012c3588419082a0c4407d82ff07ee1514129827d0132001c0ba809d11b223744708bcf11ad01464e88418803700ac00d82b9032e06643b280510a5a045417d805c80a3006c0cb802b05721a94353805105f606dc37381c300b90146015804b00e615d200dcbff0056012c00d805f00a2094c02bc17500ad006e047802b0096006c02f826d057d0256125843f00d9023e015804b01c1017e015804b0aea0146028802a80af017c32d90c10033015c00c406d8a4a01b2046c421036901ce1d58d048077265c4c9898f131a00ec4c5402b97fe00aa026c3a9011a1052015c41d02320134366802b064615cc01883a7213900ae02683a9011e02540cb845f06a600ac03983e3060a0a4a039c3a9012a066422f853d033600c4366832d213a226c0688073080502561d4871e811f0ea4026808f032e117c1a9802b05360a5c196820a80f3141403c812c811f094c02683a90062093404780cd2139023e126824304a20134018807104760ea4366856d083203444e8808d1a0604a40478449012a12f42c284ab0b7e061c36f408f8752106419681fb0056023c058409d88d213dc31a408f87521b342b680d107b2153c01883f70cb6029c04e808e814f151436f409d83ea12d429c848701b1023e01880570f8a023a026c405009901ce03982070b8205c42de409986a21b2c1c483f706a21b2c09c4095812a1094125844e81230c3406d408f9946335c6498b75198102360d881090341015e42080568113) (q (ReplayFast.packedGroup 5 0xa7404286d10ff61f6c00e8009037e17140138205031a189c01284771ab1009e5998915078e13a46018513182d00260bb82bd006210dc3fd823d061e009c004401d80621ae436887fb02ee00045f683c7003a2cca013c205004a127424f847709da352a012c8d50ff2432c40087091a1233ec677855d0071007e24e84771971002648a801b001233c200dc667093e2ab4663401980320f1c1e98a8b0b4e2a4400f8a8280332ccc00c801b003e01ba001c023002e161c356800f0c62003410a86e90006024419980968047060400b40218b1606fc0578022803b2cfc5a28b13169e144c033401b94ce0f245844019830a29aa008cafb16062bdc57f8b3300222be200bc4d101e618c441d833d02ee0ccc0af4015866605dc31886ad0bde085432d801c801f0004183400b96ba2d5c007800b16c900462e5863908ee13b40d9400b88ee1232004c52319ed000600083af0f7e0022000c0bf000200140eb800c800300040218005001900060008011002d000600a80170002002c36681ae802b005400bc6cd00a100460058010802b001410e401199ba0102007cb5916bd002e1ca80b080130014005825300120ebc00780f50021003e0028009075e003a008c00d0de9003e00684d2801700241d780508013015c00486b1001e014c005841f0d2a1a8488e81b1028215cc1a2400b800a002402b8587001e0054129824d00a6011400c806305de447434d81b1022e02a434b869907f6004400b805b001600d401d40178892005a00cc01504a6009a00ac00500ae00242c3800f032e1a8434d8735223a018a007c00f000a0fec054865b0032424a008c01b07e20482007c00f0946009a007c005010e015c02c800900ae161c007847f00b5003e3528087000a003c2118b1f00c5003e03d80870cde0d54019801b000a003408183fb006a0082004c057000a002402d847f0dce003401e8011001e012a004c00500ae002400a806900c5005688e800f0d36157a007c6e1223a003c2b74009802a002402b802f005a00a4015800507f60094849402b800a015c004800d0206341c017802d005200aa016c24d03a500ae0a98125023a037c16081f0805300240628026801f1a6c30940098052003c02b800507f600fc001842d005e0a0c2fe824d05620022014c00f085e108c58f8027800a021c031402581be07c431c814e801f00141fd80250006015c0068015001e00a4015808b1a0e047c0818271004d00ae02b800507f60094001800f0d6200aa014c6b100f6128c2fe863500a9003e012801500ae001422680290bfa065c0d8823b04a6045c016800f006e064c34c8697086900de2a78036805b) (ReplayFast.packedGroup 4 0x38001076a18f400283068003000c006804f00020c1c00489748007000424c800d00020c1c001800a801b0004257400b80163124002857e8017000425f40038016093c001400b813e18c4124824f03b100261cd863c800f00044ba4003800225d400483330016153c004800d0d9a01a40038003006200440078acc80231b3468b8915121630e2003c367000e18fa007c39d026a052c02381aa801700241998003001e1b34006806900060004018800b07361b340348397082a0f640a286cf0df21f14400858f0e121e3c2758675003a3054911400b828a1a3c005400f8d96004a003c0fb000d0036004833301e5002e00c80f0801345b4001c017000200c4366800900060034034800f00162c040878af5078e2d5c5af8b6b0fea2b82005c0690029000e00480010062000c011800f021e05dc00883c700162d8a007c00900020302004c017000200c436686b90006003c318800d001201a436887fb061e05dc19e883b0eca0a740428021086e009400d8205003e2cec1e38bf680372ccc00d83c717f1009635c86d10ff2432c00e8025078e2d4447a8762804b30c460c8c21187a191c0ea401d96660f1c61a4009801a10140078631057a000c35c8001006205dc19e83c11076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44106 : (runProg 6 (evenMask 217) (s44106,get4 s44106 0) p44106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h36 h64 h80 h84 h93 h100 h107 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s44106 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R Z7168 u116 116),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z4966 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),(R Z5545 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2634,Z6192,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4334 u107 107),Z7672,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z999 84),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1894,(R Z5648 u117 117),Z1894,Z1894⟩,⟨(R (R Z2929 u116 116) u128 128),Z6460,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4620 u107 107) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5323 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2072,Z5740,Z2072,Z2072⟩,⟨Z3325,Z6728,Z3325,Z3325⟩⟩,⟨⟨Z557,(R Z4830 u109 109),Z557,Z557⟩,⟨Z1379,(R Z5442 u127 127),Z1379,Z1379⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5864 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3579,(R Z6845 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4004 u36 36) u100 100),Z7283,(R u65 Z26 65)⟩,⟨Z784,(R Z4987 u117 117),Z784,Z784⟩,⟨(R u1 Z1672 1),(R Z5569 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2738,(R Z6256 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z294,(R Z4400 u93 93),(R (R Z7768 u28 28) u116 116),Z294⟩,⟨Z1025,Z5241,Z1025,Z1025⟩,⟨Z1951,(R (R Z5670 u36 36) u100 100),Z1951,Z1951⟩,⟨(R u121 Z2960 121),Z6524,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z459,(R Z4692 u127 127),Z459,Z459⟩,⟨(R Z1205 u20 20),Z5349,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2136,Z5780,Z2136,Z2136⟩,⟨Z3376,Z6756,Z3376,Z3376⟩⟩,⟨⟨(R Z593 u80 80),Z4862,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u84 Z1428 84),(R Z5463 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2427,Z5984,Z2427,Z2427⟩,⟨Z3672,(R Z6886 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4192,Z7387,(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R Z5023 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1755,(R (R Z5588 u36 36) u100 100),Z1755,Z1755⟩,⟨Z2830,(R Z6320 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z320 71),(R Z4467 u127 127),(R Z7851 u116 116),(R u71 Z320 71)⟩,⟨(R u30 Z1078 30),(R (R (R Z5257 u36 36) u100 100) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z6596 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z485,(R Z4737 u93 93),Z485,Z485⟩,⟨(R u84 Z1226 84),(R Z5384 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2202,(R (R Z5807 u107 107) u117 117),Z2202,Z2202⟩,⟨Z3437,Z6776,Z3437,Z3437⟩⟩,⟨⟨Z625,Z4922,Z625,Z625⟩,⟨Z1461,(R (R Z5505 u117 117) u127 127),Z1461,Z1461⟩,⟨(R (R Z2505 u80 80) u128 128),Z6048,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3754,(R Z6940 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4266 u36 36) u100 100),Z7577,(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z5194 u93 93),Z917,Z917⟩,⟨(R Z1791 u3 3),(R (R Z5621 u107 107) u117 117),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6392,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4512 u36 36) u100 100) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),Z5304,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6672,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4790 u107 107),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1328,(R Z5425 u93 93),Z1328,Z1328⟩,⟨Z2258,(R (R Z5837 u109 109) u127 127),Z2258,Z2258⟩,⟨Z3501,Z6817,Z3501,Z3501⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4940 u36 36) u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1558,(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107),Z1558,Z1558⟩,⟨(R (R Z2585 u54 54) u58 58),Z6120,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3820,Z7050,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,Z7185,(R u1 Z13 1)⟩,⟨(R Z754 u80 80),(R (R Z4970 u93 93) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u30 Z1609 30),(R (R Z5552 u93 93) u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2660 u116 116),Z6208,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z262,(R Z4356 u117 117),(R Z7734 u28 28),Z262⟩,⟨(R u84 Z1007 84),(R (R Z5227 u93 93) u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1919 u109 109),(R (R (R Z5654 u36 36) u100 100) u107 107),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2945 57),Z6476,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4632 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5329 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u100 100),(R Z5746 u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3335,(R Z6738 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z569 u28 28),(R Z4837 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1389,(R (R (R Z5446 u36 36) u100 100) u109 109),Z1389,Z1389⟩,⟨(R u126 Z2391 126),(R Z5868 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3620,Z6850,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R Z7298 u80 80),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4993 u36 36) u100 100) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5574 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2809 126),Z6272,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z298,(R (R Z4408 u93 93) u117 117),Z7791,Z298⟩,⟨Z1038,Z5245,Z1038,Z1038⟩,⟨Z1960,(R (R (R Z5674 u36 36) u100 100) u107 107),Z1960,Z1960⟩,⟨(R u121 Z2964 121),(R Z6544 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z469,Z4700,Z469,Z469⟩,⟨(R u84 Z1209 84),(R (R (R Z5354 u36 36) u100 100) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5789 u107 107) u109 109),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3384,Z6760,Z3384,Z3384⟩⟩,⟨⟨(R Z597 u80 80),Z4866,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1432,(R Z5475 u107 107),Z1432,Z1432⟩,⟨(R (R Z2451 u109 109) u127 127),Z6000,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3696,Z6895,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4206 u36 36) u100 100),(R (R Z7452 u28 28) u80 80),(R u65 Z63 65)⟩,⟨Z897,(R (R Z5035 u109 109) u127 127),Z897,Z897⟩,⟨(R Z1759 u100 100),(R (R Z5592 u36 36) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2837,(R Z6336 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4474 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 Z1087 30),(R (R Z5277 u107 107) u109 109),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1990 7),(R (R Z5690 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z6612,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z489,(R Z4750 u127 127),Z489,Z489⟩,⟨Z1235,Z5403,Z1235,Z1235⟩,⟨Z2212,(R (R Z5816 u107 107) u127 127),Z2212,Z2212⟩,⟨Z3446,(R Z6790 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4927,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5510 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2512 57),(R Z6064 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,(R Z6972 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R Z4284 u109 109),Z7612,(R (R Z163 u3 3) u36 36)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z5200 u109 109),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5629 u109 109),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2884,Z6408,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z341 7),Z4536,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,(R (R (R Z5706 u36 36) u100 100) u127 127),Z2024,Z2024⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6700,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z540,(R Z4815 u93 93),Z540,Z540⟩,⟨(R Z1339 u94 94),(R Z5429 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2284,(R Z5842 u127 127),Z2284,Z2284⟩,⟨Z3519,Z6822,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),Z4949,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1566,(R (R (R Z5527 u36 36) u93 93) u100 100),Z1566,Z1566⟩,⟨(R Z2607 u116 116),Z6136,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3825,Z7059,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3882,(R Z7199 u80 80),(R (R u1 Z18 1) u3 3)⟩,⟨Z771,(R Z4976 u93 93),Z771,Z771⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5559 u93 93) u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2664 u116 116),Z6224,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z269,(R Z4371 u93 93),(R (R Z7739 u28 28) u116 116),Z269⟩,⟨(R u84 Z1017 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5661 u36 36) u100 100),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2951 121),Z6492,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4644 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R (R Z5336 u93 93) u117 117),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R (R Z5757 u107 107) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z6744,Z3351,Z3351⟩⟩,⟨⟨Z576,(R (R Z4842 u36 36) u100 100),Z576,Z576⟩,⟨Z1393,(R (R (R Z5450 u36 36) u100 100) u117 117),Z1393,Z1393⟩,⟨Z2402,(R Z5872 u127 127),Z2402,Z2402⟩,⟨Z3647,Z6857,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4074 u36 36) u100 100),Z7342,(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R (R Z4997 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5578 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),(R Z6288 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4420 u93 93) u127 127),(R Z7817 u116 116),(R u7 Z306 7)⟩,⟨Z1047,(R (R (R Z5249 u36 36) u100 100) u107 107),Z1047,Z1047⟩,⟨Z1969,(R (R (R Z5678 u36 36) u100 100) u107 107),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6564 u28 28) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z476,(R Z4708 u127 127),Z476,Z476⟩,⟨Z1217,(R (R Z5358 u36 36) u100 100),Z1217,Z1217⟩,⟨Z2183,(R (R (R Z5795 u107 107) u109 109) u127 127),Z2183,Z2183⟩,⟨Z3390,Z6767,Z3390,Z3390⟩⟩,⟨⟨Z606,(R Z4890 u117 117),Z606,Z606⟩,⟨Z1436,(R Z5481 u109 109),Z1436,Z1436⟩,⟨Z2461,Z6016,Z2461,Z2461⟩,⟨Z3716,Z6920,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4230,(R Z7502 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),(R Z5046 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1764 u100 100),(R (R Z5596 u36 36) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2842,Z6352,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4492 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R (R Z5288 u109 109) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R (R (R Z5694 u36 36) u100 100) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6636,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4772 u36 36) u100 100),Z493,Z493⟩,⟨(R u121 Z1265 121),(R Z5416 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,(R Z5821 u109 109),Z2243,Z2243⟩,⟨Z3471,Z6799,Z3471,Z3471⟩⟩,⟨⟨Z654,Z4932,Z654,Z654⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5515 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2541 121),Z6080,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,(R Z6992 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4304,Z7639,(R Z189 u100 100)⟩,⟨(R u84 Z945 84),(R Z5207 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1873,(R Z5637 u127 127),Z1873,Z1873⟩,⟨(R (R Z2899 u54 54) u64 64),Z6424,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4592 u107 107) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5313 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u36 36),(R Z5713 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6714,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4820 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1363 u28 28),Z5433,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2291 u107 107),(R Z5851 u127 127),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3546,Z6830,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4954 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),Z1578,Z1578⟩,⟨(R Z2612 u116 116),Z6152,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3833,(R Z7069 u80 80),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R Z7248 u28 28),(R u65 Z22 65)⟩,⟨Z779,(R Z4982 u107 107),Z779,Z779⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5563 u93 93) u109 109),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2671,Z6240,Z2671,Z2671⟩⟩,⟨⟨Z288,(R Z4380 u93 93),(R (R Z7757 u28 28) u116 116),Z288⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5235 u36 36) u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1931,(R (R Z5665 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z6508,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z443,Z4656,Z443,Z443⟩,⟨Z1198,(R Z5344 u109 109),Z1198,Z1198⟩,⟨(R u57 Z2099 57),Z5772,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3357,Z6752,Z3357,Z3357⟩⟩,⟨⟨Z586,(R (R Z4846 u36 36) u100 100),Z586,Z586⟩,⟨Z1424,(R Z5455 u107 107),Z1424,Z1424⟩,⟨Z2415,Z5968,Z2415,Z2415⟩,⟨Z3665,Z6871,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,Z7363,(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1729,Z1729⟩,⟨Z2826,(R Z6304 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z316 7),(R Z4440 u109 109),Z7841,(R u7 Z316 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5253 u36 36) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1974,(R (R (R Z5682 u36 36) u100 100) u109 109),Z1974,Z1974⟩,⟨(R u57 Z3022 57),Z6580,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z481,Z4724,Z481,Z481⟩,⟨Z1222,(R (R (R Z5362 u36 36) u100 100) u127 127),Z1222,Z1222⟩,⟨Z2188,(R (R Z5801 u107 107) u127 127),Z2188,Z2188⟩,⟨Z3425,Z6772,Z3425,Z3425⟩⟩,⟨⟨Z618,Z4895,Z618,Z618⟩,⟨Z1443,(R Z5499 u117 117),Z1443,Z1443⟩,⟨Z2485,Z6032,Z2485,Z2485⟩,⟨Z3735,Z6931,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4248,Z7532,(R u65 Z71 65)⟩,⟨Z908,(R Z5051 u117 117),Z908,Z908⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5608 u107 107),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2858,Z6368,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4504 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1121,Z5298,Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6656,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z509,(R Z4780 u117 117),Z509,Z509⟩,⟨(R u121 Z1277 121),(R Z5421 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,(R (R Z5831 u109 109) u127 127),Z2249,Z2249⟩,⟨Z3488,Z6809,Z3488,Z3488⟩⟩,⟨⟨(R u30 Z666 30),(R Z4936 u127 127),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1553,(R Z5519 u93 93),Z1553,Z1553⟩,⟨Z2560,Z6104,Z2560,Z2560⟩,⟨Z3789,Z7037,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,(R Z7649 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z5213 u107 107),Z958,Z958⟩,⟨Z1883,(R Z5643 u117 117),Z1883,Z1883⟩,⟨Z2920,(R Z6444 u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z367 71),(R Z4603 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R Z5319 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2059,(R (R Z5731 u109 109) u127 127),Z2059,Z2059⟩,⟨Z3320,Z6720,Z3320,Z3320⟩⟩,⟨⟨Z550,(R (R Z4825 u93 93) u127 127),Z550,Z550⟩,⟨Z1372,Z5437,Z1372,Z1372⟩,⟨Z2310,Z5855,Z2310,Z2310⟩,⟨Z3564,(R Z6839 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),Z4959,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1600 u93 93),(R (R Z5538 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2623,(R Z6176 u80 80),Z2623,Z2623⟩,⟨Z3858,(R Z7075 u80 80),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R Z7173 u80 80),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5547 u93 93) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2635,(R Z6196 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4340 u109 109),Z7686,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5224 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1895,(R (R Z5649 u117 117) u127 127),Z1895,Z1895⟩,⟨(R (R Z2930 u116 116) u128 128),Z6464,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4624 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5324,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2076,Z5741,Z2076,Z2076⟩,⟨Z3326,Z6731,Z3326,Z3326⟩⟩,⟨⟨Z559,Z4832,Z559,Z559⟩,⟨Z1381,(R (R Z5443 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u126 Z2386 126),(R (R Z5865 u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3609,(R Z6847 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4012,(R Z7288 u116 116),(R u65 Z27 65)⟩,⟨Z811,Z4988,Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z5570 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6260,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R Z4402 u93 93),Z7769,Z295⟩,⟨Z1027,Z5242,Z1027,Z1027⟩,⟨Z1954,(R (R (R Z5671 u36 36) u100 100) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R Z6528 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,(R Z4695 u117 117),Z462,Z462⟩,⟨Z1206,Z5350,Z1206,Z1206⟩,⟨(R (R Z2157 u46 46) u58 58),Z5781,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3378,Z6757,Z3378,Z3378⟩⟩,⟨⟨(R Z594 u80 80),Z4863,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u84 Z1429 84),(R Z5464 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z5988,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3689,Z6889,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4196,(R (R Z7444 u28 28) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),(R (R Z5028 u107 107) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1756,(R (R (R Z5589 u36 36) u100 100) u107 107),Z1756,Z1756⟩,⟨Z2831,(R Z6324 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z321 71),(R Z4468 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,Z5261,Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R (R Z5687 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6600,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z486,Z4738,Z486,Z486⟩,⟨(R u84 Z1227 84),(R Z5388 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,(R (R Z5810 u107 107) u127 127),Z2207,Z2207⟩,⟨Z3441,(R (R Z6783 u28 28) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z646 u93 93),(R Z4923 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1464,(R Z5507 u127 127),Z1464,Z1464⟩,⟨(R (R Z2506 u80 80) u128 128),Z6052,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3756,(R Z6942 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4268 u36 36) u100 100),(R Z7588 u28 28),Z141⟩,⟨Z932,Z5195,Z932,Z932⟩,⟨Z1803,(R Z5625 u109 109),Z1803,Z1803⟩,⟨(R Z2876 u127 127),(R Z6396 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4524 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u94 94),(R Z5306 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3197 126),Z6680,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z522,Z4793,Z522,Z522⟩,⟨(R Z1336 u94 94),(R Z5426 u93 93),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2261,Z5838,Z2261,Z2261⟩,⟨Z3503,Z6818,Z3503,Z3503⟩⟩,⟨⟨(R Z703 u94 94),Z4946,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1560,(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),Z1560,Z1560⟩,⟨(R (R Z2586 u54 54) u58 58),Z6124,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3821,(R Z7053 u80 80),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R (R Z7192 u28 28) u80 80),(R u1 Z15 1)⟩,⟨Z762,(R (R Z4971 u93 93) u109 109),Z762,Z762⟩,⟨Z1614,(R (R Z5553 u93 93) u107 107),Z1614,Z1614⟩,⟨(R Z2661 u116 116),Z6212,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z265,Z4364,(R Z7735 u28 28),Z265⟩,⟨(R u84 Z1008 84),(R Z5228 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1920 u117 117),(R (R (R Z5655 u36 36) u100 100) u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),Z6480,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4635 u109 109) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5333 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u100 100),Z5750,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3337,Z6741,Z3337,Z3337⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4838 u36 36) u100 100),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1390,(R (R Z5447 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u126 Z2393 126),(R Z5869 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3642,Z6853,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4060,(R Z7300 u80 80),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5575 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2812 126),Z6276,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4412 u93 93),(R Z7792 u116 116),(R u7 Z302 7)⟩,⟨Z1041,(R Z5246 u127 127),Z1041,Z1041⟩,⟨Z1962,(R (R (R Z5675 u36 36) u100 100) u107 107),Z1962,Z1962⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6548 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z470,Z4704,Z470,Z470⟩,⟨Z1212,(R (R (R Z5355 u36 36) u100 100) u109 109),Z1212,Z1212⟩,⟨Z2164,(R (R Z5791 u107 107) u109 109),Z2164,Z2164⟩,⟨Z3385,Z6761,Z3385,Z3385⟩⟩,⟨⟨(R Z598 u80 80),(R (R Z4882 u109 109) u127 127),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1433,(R Z5476 u107 107),Z1433,Z1433⟩,⟨(R (R Z2452 u107 107) u127 127),Z6004,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3707,Z6897,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4208 u36 36) u100 100),(R Z7483 u80 80),(R u65 Z64 65)⟩,⟨Z899,Z5036,Z899,Z899⟩,⟨(R Z1760 u100 100),(R (R Z5593 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2838,(R Z6340 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4478 u36 36) u100 100) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,(R Z5278 u107 107),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R (R Z5691 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z6620,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z490,Z4768,Z490,Z490⟩,⟨(R u57 Z1239 57),Z5405,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,(R Z5818 u109 109),Z2213,Z2213⟩,⟨Z3447,Z6794,Z3447,Z3447⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4928 u107 107),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5511 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2518 57),Z6068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3762,Z6978,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z4292,(R Z7621 u116 116),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R (R Z941 u3 3) u20 20),Z5201,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5631 u109 109) u127 127),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2885,(R Z6412 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z342 7),Z4544,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5310,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R (R (R Z5707 u36 36) u100 100) u127 127),Z2030,Z2030⟩,⟨Z3231,(R Z6704 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4817 u93 93) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1340 u94 94),(R (R Z5430 u93 93) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2287,Z5844,Z2287,Z2287⟩,⟨Z3521,Z6823,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R Z4951 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1568,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z1568,Z1568⟩,⟨(R Z2608 u116 116),Z6140,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3827,Z7061,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,Z7211,(R u65 Z19 65)⟩,⟨Z774,(R Z4977 u93 93),Z774,Z774⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5560 u93 93) u109 109),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2665,(R Z6228 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z270,(R Z4372 u93 93),(R Z7740 u28 28),Z270⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5232 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1924,(R (R (R Z5662 u36 36) u100 100) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z6496 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4646 u109 109) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1184,(R Z5337 u93 93),Z1184,Z1184⟩,⟨(R u57 Z2089 57),(R Z5758 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z6745,Z3352,Z3352⟩⟩,⟨⟨Z580,(R (R Z4843 u36 36) u100 100),Z580,Z580⟩,⟨Z1421,(R (R Z5451 u36 36) u100 100),Z1421,Z1421⟩,⟨Z2404,Z5956,Z2404,Z2404⟩,⟨Z3649,Z6863,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z4084,(R Z7353 u28 28),Z35⟩,⟨(R u65 Z849 65),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R (R Z5580 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2818 126),Z6292,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4422 u36 36) u100 100),(R Z7821 u116 116),(R u7 Z309 7)⟩,⟨Z1049,(R (R (R Z5250 u36 36) u100 100) u109 109),Z1049,Z1049⟩,⟨Z1971,(R (R (R (R Z5679 u36 36) u100 100) u107 107) u127 127),Z1971,Z1971⟩,⟨(R u57 Z3019 57),(R Z6568 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z478,(R Z4712 u117 117),Z478,Z478⟩,⟨(R u84 Z1219 84),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2185,(R (R Z5798 u107 107) u117 117),Z2185,Z2185⟩,⟨Z3413,Z6768,Z3413,Z3413⟩⟩,⟨⟨Z609,Z4891,Z609,Z609⟩,⟨(R u84 Z1437 84),(R Z5483 u109 109),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2463,Z6020,Z2463,Z2463⟩,⟨Z3718,Z6923,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,Z7508,(R u65 Z68 65)⟩,⟨(R u84 Z905 84),(R Z5047 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,(R (R (R Z5597 u36 36) u100 100) u127 127),Z1765,Z1765⟩,⟨Z2848,Z6356,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4494 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1109,(R Z5290 u109 109),Z1109,Z1109⟩,⟨(R u7 Z1997 7),(R (R Z5695 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6644,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z496,Z4774,Z496,Z496⟩,⟨(R u121 Z1270 121),(R Z5418 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,(R (R Z5822 u109 109) u127 127),Z2245,Z2245⟩,⟨Z3472,Z6800,Z3472,Z3472⟩⟩,⟨⟨(R u30 Z655 30),(R Z4933 u117 117),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5516 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2542 121),Z6084,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,(R Z6998 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z194,Z4306,(R Z7643 u28 28),Z194⟩,⟨(R u84 Z947 84),(R Z5208 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1874,Z5638,Z1874,Z1874⟩,⟨(R (R Z2900 u54 54) u64 64),Z6428,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4595 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5314,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,(R (R Z5717 u107 107) u109 109),Z2054,Z2054⟩,⟨Z3317,Z6715,Z3317,Z3317⟩⟩,⟨⟨Z546,(R (R Z4822 u93 93) u117 117),Z546,Z546⟩,⟨(R Z1364 u28 28),(R Z5434 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5852 u127 127),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3547,Z6832,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),Z4955,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,(R (R Z5534 u93 93) u109 109),Z1579,Z1579⟩,⟨Z2613,Z6160,Z2613,Z2613⟩,⟨Z3835,(R Z7070 u80 80),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R Z7253 u28 28),(R u65 Z23 65)⟩,⟨Z780,(R Z4983 u109 109),Z780,Z780⟩,⟨Z1659,(R (R Z5564 u93 93) u109 109),Z1659,Z1659⟩,⟨Z2677,Z6244,Z2677,Z2677⟩⟩,⟨⟨Z289,(R (R Z4390 u93 93) u109 109),(R Z7762 u28 28),Z289⟩,⟨(R (R u84 Z1022 84) u116 116),Z5236,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1937,(R (R Z5667 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z6512,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z452,Z4664,Z452,Z452⟩,⟨Z1202,Z5346,Z1202,Z1202⟩,⟨(R u121 Z2117 121),Z5774,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z6753,Z3372,Z3372⟩⟩,⟨⟨Z587,(R (R Z4847 u36 36) u100 100),Z587,Z587⟩,⟨(R u84 Z1425 84),(R Z5456 u109 109),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2418,(R Z5972 u80 80),Z2418,Z2418⟩,⟨Z3666,(R Z6879 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4108 u117 117),Z7367,(R u1 Z39 1)⟩,⟨Z864,(R Z5003 u107 107),Z864,Z864⟩,⟨Z1743,(R Z5584 u93 93),Z1743,Z1743⟩,⟨Z2827,(R Z6308 u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4452,(R Z7842 u116 116),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5254 u36 36) u100 100) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1975,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z1975,Z1975⟩,⟨(R u57 Z3029 57),Z6584,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z482,(R Z4728 u127 127),Z482,Z482⟩,⟨Z1223,Z5368,Z1223,Z1223⟩,⟨Z2194,(R Z5802 u107 107),Z2194,Z2194⟩,⟨Z3427,Z6773,Z3427,Z3427⟩⟩,⟨⟨Z620,(R Z4898 u117 117),Z620,Z620⟩,⟨(R u30 Z1449 30),Z5500,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2491,Z6036,Z2491,Z2491⟩,⟨Z3737,(R Z6934 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4252 u127 127),(R Z7568 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R (R Z5053 u117 117) u127 127),Z909,Z909⟩,⟨(R (R Z1788 u3 3) u36 36),Z5611,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6376,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z334,(R (R Z4506 u36 36) u100 100),Z334,Z334⟩,⟨(R Z1123 u94 94),(R Z5299 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),(R (R Z5699 u36 36) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6660,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4783 u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1288,(R (R Z5422 u93 93) u107 107),Z1288,Z1288⟩,⟨Z2252,(R (R Z5832 u109 109) u117 117),Z2252,Z2252⟩,⟨Z3489,Z6811,Z3489,Z3489⟩⟩,⟨⟨Z683,Z4937,Z683,Z683⟩,⟨Z1554,(R (R Z5520 u93 93) u127 127),Z1554,Z1554⟩,⟨Z2576,Z6108,Z2576,Z2576⟩,⟨Z3803,Z7042,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4320,(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R Z5218 u117 117),Z969,Z969⟩,⟨Z1885,Z5644,Z1885,Z1885⟩,⟨(R (R Z2925 u116 116) u128 128),Z6448,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4604 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),Z5320,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2064,Z5733,Z2064,Z2064⟩,⟨Z3321,Z6722,Z3321,Z3321⟩⟩,⟨⟨Z551,(R (R Z4826 u36 36) u100 100),Z551,Z551⟩,⟨Z1373,Z5438,Z1373,Z1373⟩,⟨Z2313,(R Z5858 u117 117),Z2313,Z2313⟩,⟨Z3570,(R Z6841 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),Z4960,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5539 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2626,Z6180,Z2626,Z2626⟩,⟨Z3859,(R Z7076 u80 80),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7179,(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4968 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R Z5548 u93 93),Z1606,Z1606⟩,⟨Z2652,Z6200,Z2652,Z2652⟩⟩,⟨⟨Z247,Z4348,(R Z7693 u28 28),Z247⟩,⟨(R u84 Z1002 84),(R Z5225 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1897,(R Z5651 u127 127),Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z6468,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4628 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5327 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u100 100),Z5744,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3328,Z6732,Z3328,Z3328⟩⟩,⟨⟨Z561,(R Z4834 u117 117),Z561,Z561⟩,⟨Z1384,(R (R Z5444 u36 36) u100 100),Z1384,Z1384⟩,⟨(R u126 Z2388 126),Z5866,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3610,Z6848,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4032,(R Z7294 u80 80),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4990 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R (R Z5571 u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6264,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R Z4404 u93 93),Z7775,Z296⟩,⟨Z1032,(R Z5243 u117 117),Z1032,Z1032⟩,⟨Z1956,(R (R (R (R Z5672 u36 36) u100 100) u107 107) u109 109),Z1956,Z1956⟩,⟨(R u121 Z2962 121),Z6532,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z465,(R Z4696 u117 117),Z465,Z465⟩,⟨(R Z1207 u20 20),(R Z5351 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5783 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3380,Z6758,Z3380,Z3380⟩⟩,⟨⟨(R Z595 u80 80),(R Z4864 u117 117),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1430,Z5467,Z1430,Z1430⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5992 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3690,Z6892,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4200 u93 93),(R (R Z7449 u28 28) u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),(R Z5031 u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1757,(R (R (R Z5590 u36 36) u100 100) u109 109),Z1757,Z1757⟩,⟨Z2833,(R Z6328 u80 80),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4470 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1081 30),(R Z5268 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1986 7),(R (R Z5688 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6604,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z487,(R (R Z4739 u36 36) u100 100),Z487,Z487⟩,⟨Z1228,(R Z5394 u109 109),Z1228,Z1228⟩,⟨Z2209,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2209,Z2209⟩,⟨Z3443,(R Z6786 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z647 u109 109),Z4924,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5508 u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2507,Z6056,Z2507,Z2507⟩,⟨Z3758,Z6950,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z152,Z4276,Z7597,Z152⟩,⟨Z935,(R (R Z5196 u36 36) u100 100),Z935,Z935⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5627 u109 109),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6400,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4528,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R Z5307 u117 117),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3198 126),(R Z6684 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z525,(R (R Z4801 u36 36) u100 100),Z525,Z525⟩,⟨(R Z1337 u94 94),(R (R Z5427 u93 93) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2280,Z5840,Z2280,Z2280⟩,⟨Z3505,(R Z6819 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4947,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1563,(R (R (R Z5525 u36 36) u93 93) u100 100),Z1563,Z1563⟩,⟨Z2596,Z6128,Z2596,Z2596⟩,⟨Z3823,Z7055,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R Z7196 u80 80),(R u1 Z16 1)⟩,⟨Z764,(R Z4973 u93 93),Z764,Z764⟩,⟨(R u30 Z1620 30),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2662 u116 116),Z6216,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z267,(R Z4367 u127 127),(R Z7737 u28 28),Z267⟩,⟨(R u84 Z1010 84),(R Z5229 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5656 u36 36) u100 100),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6484,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4636 u109 109) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5334 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u100 100),(R Z5755 u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3339,Z6742,Z3339,Z3339⟩⟩,⟨⟨Z574,(R (R Z4839 u36 36) u100 100),Z574,Z574⟩,⟨Z1391,(R (R Z5448 u36 36) u100 100),Z1391,Z1391⟩,⟨(R u126 Z2394 126),(R (R Z5870 u117 117) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3644,Z6855,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4068 u93 93),(R Z7303 u80 80),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4995 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2813 126),Z6280,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4416 u93 93),Z7793,(R u7 Z304 7)⟩,⟨Z1044,(R (R Z5247 u36 36) u100 100),Z1044,Z1044⟩,⟨Z1963,(R (R (R (R Z5676 u36 36) u100 100) u107 107) u117 117),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6552 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z472,(R Z4706 u127 127),Z472,Z472⟩,⟨(R u84 Z1213 84),(R (R Z5356 u36 36) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2177,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2177,Z2177⟩,⟨Z3386,Z6763,Z3386,Z3386⟩⟩,⟨⟨Z599,(R Z4888 u127 127),Z599,Z599⟩,⟨(R u84 Z1434 84),(R Z5479 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6008,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3708,Z6901,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4220 u107 107),(R (R Z7484 u80 80) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),(R Z5041 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1761 u100 100),(R (R (R Z5594 u36 36) u100 100) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2839,(R (R Z6344 u80 80) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4484 u36 36) u100 100) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R (R Z5284 u107 107) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R (R (R Z5692 u36 36) u100 100) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z6628,Z3071,Z3071⟩⟩,⟨⟨Z491,(R Z4770 u93 93),Z491,Z491⟩,⟨(R u57 Z1242 57),(R Z5407 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2214,(R (R Z5819 u109 109) u117 117),Z2214,Z2214⟩,⟨Z3469,Z6795,Z3469,Z3469⟩⟩,⟨⟨Z652,(R Z4929 u109 109),Z652,Z652⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5512 u93 93) u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2524 57),Z6072,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3763,Z6983,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z4296,Z7622,(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R (R Z942 u3 3) u20 20),Z5203,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R Z1817 u107 107),Z5632,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2888,Z6416,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),Z4548,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R Z5311 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R Z5708 u107 107),Z2044,Z2044⟩,⟨(R (R Z3232 u61 61) u64 64),Z6708,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4818 u93 93) u109 109),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1341,(R (R Z5431 u36 36) u100 100),Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5846 u127 127),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3524,Z6826,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R Z4952 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1574,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1574,Z1574⟩,⟨(R Z2610 u116 116),Z6144,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3829,Z7064,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,Z7232,(R u65 Z20 65)⟩,⟨Z775,(R (R Z4979 u36 36) u100 100),Z775,Z775⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5561 u93 93) u109 109),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2667,Z6232,Z2667,Z2667⟩⟩,⟨⟨Z271,(R (R (R Z4374 u36 36) u93 93) u100 100),(R Z7753 u28 28),Z271⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5233 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1925,(R (R (R Z5663 u36 36) u100 100) u107 107),Z1925,Z1925⟩,⟨(R u121 Z2954 121),Z6500,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z436,(R (R Z4648 u109 109) u127 127),Z436,Z436⟩,⟨Z1196,(R (R Z5339 u93 93) u127 127),Z1196,Z1196⟩,⟨(R u57 Z2095 57),(R Z5759 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z6748,Z3353,Z3353⟩⟩,⟨⟨Z581,(R (R Z4844 u36 36) u100 100),Z581,Z581⟩,⟨(R u84 Z1422 84),(R (R Z5452 u36 36) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2407,Z5960,Z2407,Z2407⟩,⟨Z3651,Z6865,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4092 u109 109),(R Z7358 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R (R Z4999 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R (R Z5581 u93 93) u117 117),Z1706,Z1706⟩,⟨(R Z2821 u117 117),(R Z6296 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4424 u36 36) u100 100),Z7822,(R u7 Z310 7)⟩,⟨(R Z1072 u117 117),(R (R Z5251 u36 36) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1972,(R (R (R Z5680 u36 36) u100 100) u109 109),Z1972,Z1972⟩,⟨(R u57 Z3020 57),Z6572,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z479,(R Z4716 u117 117),Z479,Z479⟩,⟨(R u84 Z1220 84),(R (R Z5360 u36 36) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2186,(R Z5799 u107 107),Z2186,Z2186⟩,⟨Z3415,(R Z6769 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z612,(R Z4893 u127 127),Z612,Z612⟩,⟨(R u84 Z1438 84),(R (R Z5487 u109 109) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6024 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3719,Z6925,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4240 u117 117),Z7513,(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z5048,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1779,Z5601,Z1779,Z1779⟩,⟨Z2849,Z6360,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4495 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R (R Z5291 u109 109) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R (R Z5696 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6648 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z499,(R Z4775 u107 107),Z499,Z499⟩,⟨(R u121 Z1271 121),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,(R (R Z5828 u109 109) u117 117),Z2246,Z2246⟩,⟨Z3473,Z6802,Z3473,Z3473⟩⟩,⟨⟨Z657,Z4934,Z657,Z657⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5517 u93 93) u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2547 121),Z6092,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,(R Z7000 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4308,(R Z7645 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),Z5209,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1876,(R Z5639 u117 117),Z1876,Z1876⟩,⟨(R (R Z2904 u54 54) u64 64),Z6432,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4596 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R (R Z5315 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u36 36),(R Z5725 u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3318,Z6717,Z3318,Z3318⟩⟩,⟨⟨Z547,(R Z4823 u93 93),Z547,Z547⟩,⟨(R Z1365 u28 28),(R Z5435 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5853 u117 117),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3548,Z6833,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z720 7),Z4956,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,(R Z5535 u93 93),Z1584,Z1584⟩,⟨Z2619,Z6168,Z2619,Z2619⟩,⟨Z3837,(R (R Z7072 u28 28) u80 80),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3996 u93 93),(R Z7256 u28 28),(R u65 Z24 65)⟩,⟨Z782,Z4985,Z782,Z782⟩,⟨(R u1 Z1663 1),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2731,Z6248,Z2731,Z2731⟩⟩,⟨⟨Z290,(R (R Z4392 u93 93) u109 109),(R (R Z7764 u28 28) u116 116),Z290⟩,⟨Z1023,Z5237,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5668 u36 36) u100 100) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z6516,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z453,Z4668,Z453,Z453⟩,⟨(R Z1203 u20 20),Z5347,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z5776,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R Z6754 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z588,(R (R (R Z4848 u36 36) u100 100) u127 127),Z588,Z588⟩,⟨Z1426,Z5459,Z1426,Z1426⟩,⟨Z2423,Z5976,Z2423,Z2423⟩,⟨Z3668,Z6882,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4110,Z7369,(R u1 Z40 1)⟩,⟨Z882,Z5007,Z882,Z882⟩,⟨Z1744,(R (R Z5585 u93 93) u127 127),Z1744,Z1744⟩,⟨Z2828,(R (R Z6312 u28 28) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z318 71),(R Z4455 u117 117),Z7847,(R u71 Z318 71)⟩,⟨Z1076,(R (R Z5255 u36 36) u100 100),Z1076,Z1076⟩,⟨Z1976,(R (R (R Z5684 u36 36) u100 100) u109 109),Z1976,Z1976⟩,⟨(R u57 Z3030 57),Z6588,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z483,(R Z4732 u127 127),Z483,Z483⟩,⟨Z1224,Z5376,Z1224,Z1224⟩,⟨Z2196,(R Z5804 u107 107),Z2196,Z2196⟩,⟨Z3428,Z6774,Z3428,Z3428⟩⟩,⟨⟨Z621,(R Z4899 u117 117),Z621,Z621⟩,⟨(R u30 Z1450 30),(R Z5502 u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6040,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3738,(R Z6937 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4256,Z7571,(R u71 (R u65 Z125 65) 71)⟩,⟨Z910,(R Z5055 u127 127),Z910,Z910⟩,⟨(R (R Z1789 u3 3) u36 36),Z5614,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6380,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4508 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),Z5301,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z5700 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),Z6664,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z515 u3 3),Z4786,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5423 u93 93) u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2254,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2254,Z2254⟩,⟨Z3498,Z6812,Z3498,Z3498⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4938 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1555,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1555,Z1555⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6112 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3805,(R Z7043 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4324 u36 36) u100 100),Z7654,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z997 84),(R Z5221 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1888,(R Z5646 u127 127),Z1888,Z1888⟩,⟨(R (R Z2926 u116 116) u128 128),Z6452,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4607 u107 107) u117 117),Z387,Z387⟩,⟨(R u71 Z1161 71),Z5321,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,Z5736,Z2070,Z2070⟩,⟨Z3322,Z6724,Z3322,Z3322⟩⟩,⟨⟨Z553,Z4828,Z553,Z553⟩,⟨Z1375,(R Z5439 u117 117),Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5859 u117 117) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3572,(R Z6842 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),Z4961,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5540 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2631,Z6184,Z2631,Z2631⟩,⟨Z3860,(R Z7078 u80 80),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7184,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4969 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u30 Z1608 30),(R (R (R Z5551 u93 93) u107 107) u109 109),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2658,Z6204,Z2658,Z2658⟩⟩,⟨⟨Z261,Z4352,Z7727,Z261⟩,⟨(R u84 Z1004 84),(R (R Z5226 u93 93) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1898,(R Z5652 u127 127),Z1898,Z1898⟩,⟨(R u57 Z2940 57),Z6472,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4630 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u100 100),Z5745,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3333,Z6737,Z3333,Z3333⟩⟩,⟨⟨Z564,Z4836,Z564,Z564⟩,⟨Z1388,(R (R (R Z5445 u36 36) u100 100) u107 107),Z1388,Z1388⟩,⟨(R u126 Z2390 126),(R Z5867 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,Z6849,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4044,(R Z7295 u80 80),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R (R Z4992 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6268,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z297,(R (R Z4407 u93 93) u117 117),Z7779,Z297⟩,⟨Z1034,Z5244,Z1034,Z1034⟩,⟨Z1957,(R (R (R Z5673 u36 36) u100 100) u107 107),Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z6536 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z467,Z4699,Z467,Z467⟩,⟨(R Z1208 u20 20),(R (R Z5353 u36 36) u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5787 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,Z6759,Z3382,Z3382⟩⟩,⟨⟨Z596,Z4865,Z596,Z596⟩,⟨(R u84 Z1431 84),(R (R Z5473 u107 107) u109 109),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z5996,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3691,Z6894,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4204,(R (R Z7450 u28 28) u80 80),(R u65 Z62 65)⟩,⟨Z895,(R (R Z5032 u109 109) u117 117),Z895,Z895⟩,⟨Z1758,(R (R Z5591 u36 36) u100 100),Z1758,Z1758⟩,⟨Z2836,(R Z6332 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4472 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,Z5270,Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z6608,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z488,(R Z4747 u117 117),Z488,Z488⟩,⟨Z1232,Z5397,Z1232,Z1232⟩,⟨Z2210,(R (R Z5815 u107 107) u127 127),Z2210,Z2210⟩,⟨Z3445,(R Z6789 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4925 u36 36) u100 100),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2509 57),Z6060,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,Z6955,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z4280 u107 107),Z7602,(R (R Z162 u3 3) u20 20)⟩,⟨(R (R Z938 u3 3) u20 20),Z5197,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R Z1814 u100 100),(R (R Z5628 u109 109) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2878,Z6404,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),Z4532,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R Z5308 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R (R Z5705 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),Z6688,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z531,(R (R (R Z4814 u36 36) u93 93) u100 100),Z531,Z531⟩,⟨Z1338,(R Z5428 u93 93),Z1338,Z1338⟩,⟨Z2281,Z5841,Z2281,Z2281⟩,⟨Z3517,Z6820,Z3517,Z3517⟩⟩,⟨⟨Z705,(R Z4948 u117 117),Z705,Z705⟩,⟨Z1564,(R (R (R Z5526 u36 36) u93 93) u100 100),Z1564,Z1564⟩,⟨Z2605,(R Z6132 u28 28),Z2605,Z2605⟩,⟨Z3824,Z7056,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R Z7198 u80 80),(R u1 Z17 1)⟩,⟨Z770,(R (R Z4975 u93 93) u117 117),Z770,Z770⟩,⟨Z1637,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1637,Z1637⟩,⟨(R Z2663 u116 116),Z6220,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z268,(R Z4368 u127 127),(R Z7738 u28 28),Z268⟩,⟨(R u84 Z1013 84),(R Z5230 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5658 u36 36) u100 100),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2950 121),(R Z6488 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4640 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1177,(R Z5335 u93 93),Z1177,Z1177⟩,⟨Z2083,(R Z5756 u107 107),Z2083,Z2083⟩,⟨Z3341,Z6743,Z3341,Z3341⟩⟩,⟨⟨Z575,(R (R (R Z4840 u36 36) u100 100) u107 107),Z575,Z575⟩,⟨Z1392,(R (R Z5449 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2401,(R (R Z5871 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3645,Z6856,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4072,Z7323,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z4996 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2815 126),Z6284,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4418 u93 93) u127 127),Z7795,(R u7 Z305 7)⟩,⟨Z1046,(R (R Z5248 u36 36) u100 100),Z1046,Z1046⟩,⟨Z1966,(R (R (R Z5677 u36 36) u100 100) u107 107),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6560 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,(R Z4707 u127 127),Z473,Z473⟩,⟨(R u84 Z1215 84),(R (R Z5357 u36 36) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2180,(R (R Z5794 u107 107) u109 109),Z2180,Z2180⟩,⟨Z3388,Z6766,Z3388,Z3388⟩⟩,⟨⟨Z605,Z4889,Z605,Z605⟩,⟨(R u84 Z1435 84),(R (R Z5480 u107 107) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2454,Z6012,Z2454,Z2454⟩,⟨Z3713,Z6919,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4224 u109 109),Z7492,(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z5044,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1762 u100 100),(R (R Z5595 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2840,(R Z6348 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4486 u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R Z5287 u109 109),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R (R Z5693 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6632,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z492,Z4771,Z492,Z492⟩,⟨(R u57 Z1248 57),Z5409,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z5820 u109 109),Z2242,Z2242⟩,⟨Z3470,Z6797,Z3470,Z3470⟩⟩,⟨⟨Z653,Z4931,Z653,Z653⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5513 u93 93) u109 109),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2535 121),Z6076,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,Z6988,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4300 u117 117),(R Z7633 u28 28),(R u84 Z184 84)⟩,⟨(R Z943 u3 3),Z5206,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨Z2897,Z6420,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4590 u107 107) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R Z5312 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u36 36),Z5712,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6712 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4819 u93 93),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1358,Z5432,Z1358,Z1358⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z5849 u117 117) u127 127),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3545,Z6828,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),Z4953,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1577,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1577,Z1577⟩,⟨Z2611,Z6148,Z2611,Z2611⟩,⟨Z3830,Z7065,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,Z7244,(R u65 Z21 65)⟩,⟨Z777,Z4981,Z777,Z777⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2668,(R Z6236 u80 80),Z2668,Z2668⟩⟩,⟨⟨Z287,(R (R (R Z4376 u36 36) u93 93) u100 100),(R Z7756 u28 28),Z287⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5234 u93 93) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1928,(R (R (R Z5664 u36 36) u100 100) u109 109),Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z6504,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4652,Z440,Z440⟩,⟨Z1197,(R (R Z5340 u36 36) u100 100),Z1197,Z1197⟩,⟨(R u57 Z2097 57),Z5771,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3355,Z6750,Z3355,Z3355⟩⟩,⟨⟨Z582,(R (R (R Z4845 u36 36) u100 100) u117 117),Z582,Z582⟩,⟨Z1423,(R (R (R Z5453 u36 36) u100 100) u127 127),Z1423,Z1423⟩,⟨Z2413,Z5964,Z2413,Z2413⟩,⟨Z3663,Z6868,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R Z7359 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R (R Z5000 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R (R Z5582 u93 93) u117 117),Z1712,Z1712⟩,⟨Z2825,(R Z6300 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),(R Z4436 u107 107),(R Z7832 u116 116),(R u7 Z314 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5252 u36 36) u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1973,(R (R (R Z5681 u36 36) u100 100) u109 109),Z1973,Z1973⟩,⟨(R u57 Z3021 57),Z6576,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z480,(R (R Z4720 u117 117) u127 127),Z480,Z480⟩,⟨(R u84 Z1221 84),(R (R Z5361 u36 36) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2187,(R Z5800 u107 107),Z2187,Z2187⟩,⟨Z3422,Z6770,Z3422,Z3422⟩⟩,⟨⟨Z615,(R Z4894 u117 117),Z615,Z615⟩,⟨(R u84 Z1440 84),(R Z5498 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6028,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3722,Z6928,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,Z7518,(R u65 Z70 65)⟩,⟨Z907,(R Z5050 u127 127),Z907,Z907⟩,⟨Z1782,Z5606,Z1782,Z1782⟩,⟨Z2850,(R Z6364 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4500 u36 36) u100 100) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1118,Z5293,Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R (R (R Z5697 u36 36) u100 100) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3107,Z6652,Z3107,Z3107⟩⟩,⟨⟨Z503,(R Z4776 u109 109),Z503,Z503⟩,⟨(R u121 Z1276 121),(R Z5420 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z5829 u109 109),Z2248,Z2248⟩,⟨Z3475,Z6806,Z3475,Z3475⟩⟩,⟨⟨Z663,Z4935,Z663,Z663⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5518 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2548 121),Z6100,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,(R Z7036 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4316 u93 93),(R Z7648 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5210 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,(R Z5642 u127 127),Z1879,Z1879⟩,⟨Z2914,Z6440,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z366 71),(R Z4602 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5316,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,(R (R Z5728 u109 109) u117 117),Z2058,Z2058⟩,⟨Z3319,Z6719,Z3319,Z3319⟩⟩,⟨⟨Z548,(R Z4824 u93 93),Z548,Z548⟩,⟨Z1369,Z5436,Z1369,Z1369⟩,⟨(R Z2294 u100 100),Z5854,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3550,Z6835,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),(R Z4957 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,(R Z5537 u93 93),Z1585,Z1585⟩,⟨Z2620,Z6172,Z2620,Z2620⟩,⟨Z3854,(R Z7073 u80 80),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4002 u36 36) u100 100),Z7262,(R u65 Z25 65)⟩,⟨Z783,Z4986,Z783,Z783⟩,⟨(R u1 Z1666 1),(R Z5566 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z6252,Z2735,Z2735⟩⟩,⟨⟨Z293,(R Z4396 u93 93),(R Z7767 u28 28),Z293⟩,⟨Z1024,(R Z5238 u107 107),Z1024,Z1024⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5669 u36 36) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6520,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z456,(R Z4680 u117 117),Z456,Z456⟩,⟨(R Z1204 u20 20),(R Z5348 u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5778 u127 127),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3375,Z6755,Z3375,Z3375⟩⟩,⟨⟨Z592,Z4849,Z592,Z592⟩,⟨Z1427,(R Z5460 u117 117),Z1427,Z1427⟩,⟨Z2425,Z5980,Z2425,Z2425⟩,⟨Z3670,(R Z6883 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,Z7382,(R u1 Z41 1)⟩,⟨(R Z885 u20 20),Z5015,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,(R (R Z5586 u93 93) u127 127),Z1746,Z1746⟩,⟨Z2829,(R Z6316 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z319 71),Z4464,(R Z7848 u116 116),(R u71 Z319 71)⟩,⟨Z1077,(R (R Z5256 u36 36) u100 100),Z1077,Z1077⟩,⟨Z1977,(R (R (R Z5685 u36 36) u100 100) u109 109),Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z6592,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z484,Z4734,Z484,Z484⟩,⟨(R u84 Z1225 84),Z5379,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2198,(R (R Z5806 u107 107) u127 127),Z2198,Z2198⟩,⟨Z3430,Z6775,Z3430,Z3430⟩⟩,⟨⟨Z623,Z4921,Z623,Z623⟩,⟨(R u30 Z1455 30),(R Z5503 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6044 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3739,(R Z6939 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4260 u93 93),Z7572,(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,Z5193,Z915,Z915⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5619 u107 107),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R Z2874 u117 117),Z6384,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4510 u36 36) u100 100) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),(R Z5303 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),(R (R (R Z5701 u36 36) u100 100) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3121 u116 116),(R Z6668 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z4787 u36 36) u100 100),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1322,(R Z5424 u93 93),Z1322,Z1322⟩,⟨Z2255,(R (R Z5836 u109 109) u127 127),Z2255,Z2255⟩,⟨Z3500,Z6815,Z3500,Z3500⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4939,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1557,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1557,Z1557⟩,⟨(R (R Z2582 u54 54) u58 58),Z6116,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3806,Z7049,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4328,Z7659,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z998 84),(R Z5222 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1893,(R Z5647 u117 117),Z1893,Z1893⟩,⟨(R Z2928 u128 128),(R Z6456 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4616 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5322,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,Z5738,Z2071,Z2071⟩,⟨Z3324,Z6725,Z3324,Z3324⟩⟩,⟨⟨Z555,(R Z4829 u107 107),Z555,Z555⟩,⟨Z1377,Z5441,Z1377,Z1377⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5863 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3575,(R Z6844 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z745 71),(R Z4965 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5541 u93 93) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2632,Z6188,Z2632,Z2632⟩,⟨Z3861,(R Z7133 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44106 ok44106)
