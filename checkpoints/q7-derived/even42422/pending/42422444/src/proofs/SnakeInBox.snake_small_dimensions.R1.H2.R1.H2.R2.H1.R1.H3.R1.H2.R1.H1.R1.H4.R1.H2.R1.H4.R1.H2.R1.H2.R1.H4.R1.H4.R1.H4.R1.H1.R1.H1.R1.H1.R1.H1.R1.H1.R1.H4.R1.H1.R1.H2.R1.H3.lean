import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s19753 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1103490770289606676) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 1044946176573243466) (lf 24741897609229) (lf 24741897609229)) (lf 6241820701) (lf 3342661)) (node (node (lf 3288604689) (lf 1130534359360454692) (lf 3288604689) (lf 3288604689)) (lf 1581241) (lf 128108608413863) (lf 9150449837458353291292)) (node (node (lf 972878685320429704) (lf 828750301493461000) (lf 972878685320429704) (lf 972878685320429704)) (lf 1468229558850879559) (lf 2007267) (lf 139650460008506)) (node (node (lf 15100813469) (lf 828753601639006240) (lf 15100813469) (lf 15100813469)) (lf 16040714439) (lf 17249067247) (lf 1867876))) (node (node (node (lf 2483200005) (lf 1130514567211335702) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 1144037465621381278) (lf 3408225)) (node (node (lf 10403094675) (lf 1130512369530224682) (lf 10403094675) (lf 10403094675)) (lf 12953559197) (lf 8121032805) (lf 139648446742556)) (node (node (lf 15944730714125) (lf 7969741112153366380552) (lf 15944730714125) (lf 15944730714125)) (lf 57729259986953) (lf 2023543) (lf 126457259802696)) (node (node (lf 11476983971) (lf 8560081973902582349860) (lf 11476983971) (lf 11476983971)) (lf 696403) (lf 3285391) (lf 136354877866086))) (node (node (node (lf 42334217805837) (lf 1130534358689366042) (lf 42334217805837) (lf 42334217805837)) (lf 16040452263) (lf 17248821409) (lf 3424633)) (node (node (lf 14295408773) (lf 16443179076) (lf 14295408773) (lf 14295408773)) (lf 21475369008) (lf 7449698347) (lf 8412634126500250615852)) (node (node (lf 8117414157133615939732) (lf 972852292208853000) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1663051) (lf 141303956185305) (lf 123158993305676)) (node (node (lf 1026915284114751620) (lf 1071957877524906022) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1777753) (lf 3293455) (lf 1130500272620437512))) (node (node (node (lf 647185) (lf 1130494776941264932) (lf 647185) (lf 647185)) (lf 1532083) (lf 1099008067021611234) (lf 3441023)) (node (node (lf 14563860617) (lf 1130525565549002822) (lf 14563860617) (lf 14563860617)) (lf 13624729795) (lf 69826438291535) (lf 126455380754476)) (node (node (lf 1302683) (lf 1044936278015803404) (lf 1302683) (lf 1302683)) (lf 1062970472097464460) (lf 2105589) (lf 125358553464916)) (node (node (lf 7046832165) (lf 891809487940780080) (lf 7046832165) (lf 7046832165)) (lf 1117015867454554312) (lf 3260711) (lf 1130496974353940492)))) (node (node (node (node (lf 1597573) (lf 1130531059751780372) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 1044957171689521246) (lf 97318390292621) (lf 97318390292621)) (lf 15101304989) (lf 3260743)) (node (node (lf 1187981) (lf 134702523793446) (lf 1187981) (lf 1187981)) (lf 1531963) (lf 8781695141208057757862) (lf 9150485866255372320796)) (node (node (lf 10404224882845128286226) (lf 8560009900915381501960) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 127007486173379) (lf 2023635) (lf 125357211287616)) (node (node (lf 12953329809) (lf 891800691847757856) (lf 12953329809) (lf 12953329809)) (lf 15101190345) (lf 17249067233) (lf 139653412798566))) (node (node (node (lf 10000343173) (lf 1103509462121775126) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 53332690018337) (lf 3424613)) (node (node (lf 14161207443) (lf 1130534359763107882) (lf 14161207443) (lf 14161207443)) (lf 17114341563) (lf 128108608659657) (lf 9371954881531346681884)) (node (node (lf 88521223397517) (lf 792708305771692040) (lf 88521223397517) (lf 88521223397517)) (lf 57730333745161) (lf 17114800375) (lf 123158724870216)) (node (node (lf 15235113123) (lf 891802890871013412) (lf 15235113123) (lf 15235113123)) (lf 1744981) (lf 3211529) (lf 1130484879457419272))) (node (node (node (lf 95118293082253) (lf 1130496975696117792) (lf 95118293082253) (lf 95118293082253)) (lf 4362477613) (lf 843875) (lf 3187075)) (node (node (lf 152834129715218) (lf 134704671424600) (lf 152834129715218) (lf 152834129715218)) (lf 12953526449) (lf 893029) (lf 8486457131592242069548)) (node (node (lf 1302559) (lf 8560262102494514708488) (lf 1302559) (lf 1302559)) (lf 13826097355) (lf 9445854497302812360888) (lf 139651667968076)) (node (node (lf 1324114368627269666) (lf 8191246172719034187814) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 66526963769417) (lf 3211543) (lf 137997836648456))) (node (node (node (lf 1433745) (lf 134702523777060) (lf 1433745) (lf 1433745)) (lf 20669939748) (lf 1099008067021611172) (lf 94568469331996)) (node (node (lf 14563942549) (lf 1103509465611436106) (lf 14563942549) (lf 14563942549)) (lf 15235375299) (lf 139654017433774) (lf 105565599039546)) (node (node (lf 1826975) (lf 828759098391920660) (lf 1826975) (lf 1826975)) (lf 7449731147) (lf 2007277) (lf 139652204838996)) (node (node (lf 3959791659) (lf 8560262124484747264048) (lf 3959791659) (lf 3959791659)) (lf 1558297154291384394) (lf 3391797) (lf 1103500665357533196)))) (node (node (node (node (lf 106663500726404) (lf 1130493676490096662) (lf 106663500726404) (lf 106663500726404)) (node (lf 130304007577741) (lf 1044943972181000260) (lf 130304007577741) (lf 130304007577741)) (lf 1826911) (lf 3391829)) (node (node (lf 11879587985) (lf 1130514568285077542) (lf 11879587985) (lf 11879587985)) (lf 12550824107) (lf 1908841) (lf 9371864809538799108124)) (node (node (lf 837756402579759250) (lf 738665110243147784) (lf 837756402579759250) (lf 837756402579759250)) (lf 126457663258823) (lf 2056371) (lf 126456722931776)) (node (node (lf 1335331) (lf 6494001601647080685604) (lf 1335331) (lf 1335331)) (lf 15101141137) (lf 17248821441) (lf 125359358771296))) (node (node (node (lf 11074183301) (lf 1130494776270176282) (lf 11074183301) (lf 11074183301)) (lf 11879702699) (lf 15101321433) (lf 3457387)) (node (node (lf 1220629) (lf 138000521003056) (lf 1220629) (lf 1220629)) (lf 1532079) (lf 128108541542600) (lf 139648446742556)) (node (node (lf 121506572230797) (lf 101164197117960) (lf 121506572230797) (lf 121506572230797)) (lf 13490512009) (lf 2089207) (lf 9150611991234194735176)) (node (node (lf 6778298403) (lf 7969786164642314584102) (lf 6778298403) (lf 6778298403)) (lf 51132995510293) (lf 3178765) (lf 1130488177992351752))) (node (node (node (lf 112710479093893) (lf 138001058627616) (lf 112710479093893) (lf 112710479093893)) (lf 864788446912544912) (lf 15504007363) (lf 3416479)) (node (node (lf 152834129715218) (lf 138004280049768) (lf 152834129715218) (lf 152834129715218)) (lf 106115557105825) (lf 7315693613) (lf 125355869110316)) (node (node (lf 2080595991) (lf 828743704692031500) (lf 2080595991) (lf 2080595991)) (lf 42336231399437) (lf 2089211) (lf 9150593979034708475980)) (node (node (lf 126455515504802) (lf 1044936280029069354) (lf 126455515504802) (lf 126455515504802)) (lf 123709622493385) (lf 3162395) (lf 1103500665089097736))) (node (node (node (lf 1695919) (lf 1103490771363348516) (lf 1695919) (lf 1695919)) (lf 1515687) (lf 57731273252903) (lf 94568469331996)) (node (node (lf 12416458889) (lf 1103512765085892696) (lf 12416458889) (lf 12416458889)) (lf 97926090784102505085681668) (lf 974931) (lf 116560715481146)) (node (node (lf 10625756950164884652048) (lf 828753600967917590) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1695947) (lf 1941693) (lf 126458065109076)) (node (node (lf 837765199746654370) (lf 118759604551748) (lf 837765199746654370) (lf 837765199746654370)) (lf 794717) (lf 3359035) (lf 1130488178797658132)))) (node (node (node (node (lf 4630585349) (lf 134702523662358) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 8781650087062056714310) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 140202833862815) (lf 3277145)) (node (node (lf 1543675923) (lf 1130534359494672422) (lf 1543675923) (lf 1543675923)) (lf 12953559227) (lf 66527500755017) (lf 123155772080156)) (node (node (lf 102265185853586) (lf 6494001586253917896712) (lf 102265185853586) (lf 102265185853586)) (lf 57729259987013) (lf 9224480056518695862450) (lf 7822338331533634011208)) (node (node (lf 11208532131) (lf 8560036937906308562980) (lf 11208532131) (lf 11208532131)) (lf 123159128408208) (lf 3219847) (lf 9372063005305799114848))) (node (node (node (lf 13490004101) (lf 137999044608026) (lf 13490004101) (lf 13490004101)) (lf 11745452199) (lf 15101305049) (lf 3391859)) (node (node (lf 14295408787) (lf 1103500667773452336) (lf 14295408787) (lf 14295408787)) (lf 2089135) (lf 7449976907) (lf 109962706092076)) (node (node (lf 103914386137229) (lf 999900281473581064) (lf 103914386137229) (lf 103914386137229)) (lf 14564270217) (lf 206716307161192) (lf 8265096220299510841420)) (node (node (lf 125905692565667) (lf 909828290939273254) (lf 125905692565667) (lf 125905692565667)) (lf 9003002018649834406036) (lf 3162383) (lf 1103473177297993736))) (node (node (node (lf 918820095555379332) (lf 1103509462792863776) (lf 918820095555379332) (lf 918820095555379332)) (lf 105564995944592) (lf 13134568226422340206660) (lf 3539325)) (node (node (lf 14563860629) (lf 134704670638148) (lf 14563860629) (lf 14563860629)) (lf 1597507) (lf 15906480301) (lf 139649520484396)) (node (node (lf 10805829783) (lf 828753600296828940) (lf 10805829783) (lf 10805829783)) (lf 15906480331) (lf 2105595) (lf 9150621000632472748108)) (node (node (lf 3288653833) (lf 909828291610361904) (lf 3288653833) (lf 3288653833)) (lf 16711885013) (lf 3211553) (lf 1130485979237498892))) (node (node (node (lf 2214731789) (lf 1103503965503078436) (lf 2214731789) (lf 2214731789)) (lf 1466519) (lf 128108608643239) (lf 8486340029205837201436)) (node (node (lf 828750302433935496) (lf 1103512766159634536) (lf 828750302433935496) (lf 828750302433935496)) (lf 1630279) (lf 679987) (lf 1523770)) (node (node (lf 123705863954589) (lf 828753601236353050) (lf 123705863954589) (lf 123705863954589)) (lf 13893198023) (lf 210015244697710) (lf 126458870415456)) (node (node (lf 102266259726498) (lf 972886383511928902) (lf 102266259726498) (lf 102266259726498)) (lf 6510321749) (lf 3522881) (lf 1103473178103300116))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1103500665894404116) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 26941055082509) (lf 999917876880851032) (lf 26941055082509) (lf 26941055082509)) (lf 6241755165) (lf 3162439)) (node (node (lf 9731940489) (lf 1130496976098770982) (lf 9731940489) (lf 9731940489)) (lf 16711688377) (lf 131407143297191) (lf 7527172387765978988572)) (node (node (lf 972878685320413320) (lf 720650711733633032) (lf 972878685320413320) (lf 972878685320413320)) (lf 1468229558850871362) (lf 2007219) (lf 112163071557696)) (node (node (lf 106113677893777) (lf 101165807730720) (lf 106113677893777) (lf 106113677893777)) (lf 16040845519) (lf 17114718431) (lf 136354743648356))) (node (node (node (lf 4630683653) (lf 1103500666028621846) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 1144037465621381278) (lf 3490145)) (node (node (lf 12013707411) (lf 1130514568553513002) (lf 12013707411) (lf 12013707411)) (lf 12684992669) (lf 7047258185) (lf 8412724189696705167388)) (node (node (lf 18143888187405) (lf 8560036922513145774088) (lf 18143888187405) (lf 18143888187405)) (lf 57730333745221) (lf 8523817079) (lf 1638472)) (node (node (lf 12013854883) (lf 101166076166180) (lf 12013854883) (lf 12013854883)) (lf 14295916739) (lf 3318163) (lf 139654620758136))) (node (node (node (lf 9887652997286160605188) (lf 1103472079396962336) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1958063) (lf 9445746397716005191840) (lf 3449251)) (node (node (lf 117108525670533) (lf 134703463465030) (lf 117108525670533) (lf 117108525670533)) (lf 21475368992) (lf 1630363545496207434) (lf 112161729380396)) (node (node (lf 8117414157133615939724) (lf 1044909887320522760) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 630859) (lf 141303956185273) (lf 126457528238156)) (node (node (lf 125355399856260) (lf 891803990382641190) (lf 125355399856260) (lf 125355399856260)) (lf 53332287332425) (lf 3195157) (lf 134702523547656))) (node (node (node (lf 647199) (lf 1130496975964553252) (lf 647199) (lf 647199)) (lf 1466531) (lf 9003074085041039229092) (lf 3506559)) (node (node (lf 14564139159) (lf 1103509465343000646) (lf 14564139159) (lf 14564139159)) (lf 14161600707) (lf 140203773452495) (lf 136350985551916)) (node (node (lf 14966579355) (lf 828747003763834900) (lf 14966579355) (lf 14966579355)) (lf 1695823) (lf 2105581) (lf 126458065109076)) (node (node (lf 7046733833) (lf 972874282441408560) (lf 7046733833) (lf 7046733833)) (lf 6241738779) (lf 3457325) (lf 1130500272888872972)))) (node (node (node (node (lf 1335443) (lf 1130534358286712852) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1071978769453793374) (lf 95119232770189) (lf 95119232770189)) (lf 14832804045) (lf 3342663)) (node (node (lf 10805715081) (lf 138001058676774) (lf 10805715081) (lf 10805715081)) (lf 32439015923739) (lf 9076843046387410583718) (lf 112160655638556)) (node (node (lf 87421711769747) (lf 6125057697579801018376) (lf 87421711769747) (lf 87421711769747)) (lf 113263121064130) (lf 2023603) (lf 126456722931776)) (node (node (lf 15101075617) (lf 1044923081460056096) (lf 15101075617) (lf 15101075617)) (lf 15101173961) (lf 17249067201) (lf 2031736))) (node (node (node (lf 11074084997) (lf 1130534358420930582) (lf 11074084997) (lf 11074084997)) (lf 3154468903) (lf 1585320401457348696) (lf 3457381)) (node (node (lf 12013756563) (lf 134702523875376) (lf 12013756563) (lf 12013756563)) (lf 1581231) (lf 136904835915977) (lf 125354795368476)) (node (node (lf 86322065875085) (lf 7305703361494888349704) (lf 86322065875085) (lf 86322065875085)) (lf 12101532535098123517960) (lf 16712130791) (lf 9371954905720602493000)) (node (node (lf 8338730055520019054755) (lf 828755801064947750) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 51132995624981) (lf 3227913) (lf 1103464381204840456))) (node (node (node (lf 112710479126669) (lf 1103478676466827296) (lf 112710479126669) (lf 112710479126669)) (lf 11215908654132681342992) (lf 15504023779) (lf 3219847)) (node (node (lf 152834129715218) (lf 134705074077790) (lf 152834129715218) (lf 152834129715218)) (lf 12953526433) (lf 893005) (lf 116559775957036)) (node (node (lf 2214846491) (lf 6051198665889813790732) (lf 2214846491) (lf 2214846491)) (lf 13691871426) (lf 9445854497302812229816) (lf 8412724216084984234060)) (node (node (lf 11745419427) (lf 8560289140584953397286) (lf 11745419427) (lf 11745419427)) (lf 1549291054346960968) (lf 3227927) (lf 1103490769484300296))) (node (node (node (lf 1695889) (lf 138001058660388) (lf 1695889) (lf 1695889)) (lf 20669939732) (lf 1892455) (lf 8264916049926136627228)) (node (node (lf 12416360585) (lf 1130534361910591562) (lf 12416360585) (lf 12416360585)) (lf 1017928978064261315) (lf 1144045712428351662) (lf 105565599039546)) (node (node (lf 1318945) (lf 101165002424340) (lf 1318945) (lf 1318945)) (lf 6375989319) (lf 2007261) (lf 8486511196778003169364)) (node (node (lf 3959808043) (lf 8781695110963702595632) (lf 3959808043) (lf 3959808043)) (lf 1558297154291384346) (lf 3424565) (lf 1130534357749841932)))) (node (node (node (node (lf 872488965) (lf 1130494776001740822) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 1044953867785797700) (lf 103915460010125) (lf 103915460010125)) (lf 8523620447) (lf 3490133)) (node (node (lf 1319057) (lf 1103500667102363686) (lf 1319057) (lf 1319057)) (lf 12550758555) (lf 66527500755045) (lf 116558702215196)) (node (node (lf 86871888846994) (lf 7305649318299359805448) (lf 86871888846994) (lf 86871888846994)) (lf 126457663250626) (lf 1859795) (lf 9371981922920320254016)) (node (node (lf 2885984291) (lf 828753601907441700) (lf 2885984291) (lf 2885984291)) (lf 123159128408264) (lf 1157564758855778496) (lf 126458870415456))) (node (node (node (lf 738671712145571973) (lf 1130496975293464602) (lf 738671712145571973) (lf 738671712145571973)) (lf 11879702695) (lf 123710025179297) (lf 3285391)) (node (node (lf 5704491029) (lf 1103490772168654896) (lf 5704491029) (lf 5704491029)) (lf 1532063) (lf 1117020816129425608) (lf 102266124582956)) (node (node (lf 88521223348365) (lf 891813890416492552) (lf 88521223348365) (lf 88521223348365)) (lf 119310502125705) (lf 2023655) (lf 126457259802696)) (node (node (lf 368677) (lf 8560081975002093977638) (lf 368677) (lf 368677)) (lf 12544200349672429731908) (lf 3195149) (lf 1130491476527284232))) (node (node (node (lf 112711552835717) (lf 1130514567882424352) (lf 112711552835717) (lf 112711552835717)) (lf 105564995961004) (lf 15504007331) (lf 3441021)) (node (node (lf 1237139) (lf 134706147819630) (lf 1237139) (lf 1237139)) (lf 106115288670369) (lf 7315497005) (lf 126455380754476)) (node (node (lf 6375596059) (lf 8559955859918876213260) (lf 6375596059) (lf 6375596059)) (lf 59928551661581) (lf 2056379) (lf 9371954907919625748556)) (node (node (lf 3288653861) (lf 8560262121186212380714) (lf 3288653861) (lf 3288653861)) (lf 15101272277) (lf 3195163) (lf 1130525561388253192))) (node (node (node (lf 113261375897744) (lf 1130512369127571492) (lf 113261375897744) (lf 113261375897744)) (lf 1515671) (lf 65428391780423) (lf 9371720694350722990108)) (node (node (lf 14563942537) (lf 1130534362850115672) (lf 14563942537) (lf 14563942537)) (lf 97926681079912863791333380) (lf 974899) (lf 116560715481146)) (node (node (lf 10625756967207516225552) (lf 101165136642070) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1695943) (lf 1810621) (lf 136353669906516)) (node (node (lf 95669055742114) (lf 122058139484228) (lf 95669055742114) (lf 95669055742114)) (lf 761941) (lf 3391803) (lf 1130491477332590612)))) (node (node (node (node (lf 1409392645) (lf 138001058545686) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 8560262138778398425162) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 139653010940110) (lf 3342681)) (node (node (lf 1812111379) (lf 1130500274902138922) (lf 1812111379) (lf 1812111379)) (lf 12685107373) (lf 8121032807) (lf 125354795368476)) (node (node (lf 1286173) (lf 828753600028393480) (lf 1286173) (lf 1286173)) (lf 40136939708425) (lf 2040053) (lf 116561655005256)) (node (node (lf 11476967587) (lf 828759099465662500) (lf 11476967587) (lf 11476967587)) (lf 123159128375440) (lf 3227907) (lf 126459138850916))) (node (node (node (lf 13490069641) (lf 1130512368456482842) (lf 13490069641) (lf 13490069641)) (lf 1433771) (lf 15101304993) (lf 3252619)) (node (node (lf 117108525670547) (lf 1130525564072607792) (lf 117108525670547) (lf 117108525670547)) (lf 2089119) (lf 7449976875) (lf 7822338316140471222316)) (node (node (lf 121506572181645) (lf 1044936277747367944) (lf 121506572181645) (lf 121506572181645)) (lf 15638012041) (lf 206716307161176) (lf 8412670172889455689804)) (node (node (lf 125905692565637) (lf 972878685722574886) (lf 125905692565637) (lf 125905692565637)) (lf 1098997070630109332) (lf 3211535) (lf 1130494775062216712))) (node (node (node (lf 918828891648401540) (lf 1130531060557086752) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466419) (lf 13134568226422340206628) (lf 3359103)) (node (node (lf 10805764233) (lf 134705744511044) (lf 10805764233) (lf 10805764233)) (lf 4765294659) (lf 1957999) (lf 123156845821996)) (node (node (lf 1319071) (lf 828759097855049740) (lf 1319071) (lf 1319071)) (lf 13758980237) (lf 2056429) (lf 136353133035596)) (node (node (lf 7046832167) (lf 972878686393663536) (lf 7046832167) (lf 7046832167)) (lf 15101272265) (lf 3244321) (lf 1130491476795719692))) (node (node (node (lf 3288473613) (lf 1130525563267301412) (lf 3288473613) (lf 3288473613)) (lf 1368215) (lf 131407277777095) (lf 102265050841116)) (node (node (lf 972865490509791368) (lf 1130534363923857512) (lf 972865490509791368) (lf 972865490509791368)) (lf 1468216364308684866) (lf 1666396739890462770) (lf 139650460008506)) (node (node (lf 15100813471) (lf 101165405077530) (lf 15100813471) (lf 15100813471)) (lf 14966972619) (lf 210015244697694) (lf 1835104)) (node (node (lf 1417261) (lf 999907981276201030) (lf 1417261) (lf 1417261)) (lf 6510321741) (lf 3547567) (lf 1103478675661520916))))) (node (node (node (node (node (lf 1204357) (lf 1103503964429336596) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 1044953873154637912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 15101305045) (lf 3211591)) (node (node (lf 10805715085) (lf 1103478676869480486) (lf 10805715085) (lf 10805715085)) (lf 2039993) (lf 9076870068535266394310) (lf 7822320292945868685340)) (node (node (lf 1269787) (lf 7305631303900850290696) (lf 1269787) (lf 1269787)) (lf 127007083520195) (lf 2056439) (lf 116561118134336)) (node (node (lf 123705863938193) (lf 891813892027105312) (lf 123705863938193) (lf 123705863938193)) (lf 13893214409) (lf 9445881521099734106334) (lf 139653278580836))) (node (node (node (lf 4630814725) (lf 1130522263792844822) (lf 4630814725) (lf 4630814725)) (lf 3288719403) (lf 139652943691934) (lf 3514795)) (node (node (lf 14161191059) (lf 1130525563669954602) (lf 14161191059) (lf 14161191059)) (lf 864795044787617948) (lf 8121032777) (lf 123155772080156)) (node (node (lf 10478164982626875768844) (lf 828755799051681800) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 48933166948361) (lf 8121147495) (lf 136352864600136)) (node (node (lf 15235080355) (lf 891813892295540772) (lf 15235080355) (lf 15235080355)) (lf 14295916691) (lf 3383707) (lf 1130480481410842632))) (node (node (node (lf 9887797112474236461060) (lf 1130493677161185312) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450033) (lf 1859683) (lf 3506553)) (node (node (lf 954848892909928580) (lf 138001998348358) (lf 954848892909928580) (lf 954848892909928580)) (lf 175926222913568) (lf 1630362445313294378) (lf 9150503889449974857772)) (node (node (lf 8117414155484147122316) (lf 7969885227341442498568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 113263389532354) (lf 136904835801273) (lf 1671244)) (node (node (lf 125355869642884) (lf 972868784883269670) (lf 125355869642884) (lf 125355869642884)) (lf 66526963769429) (lf 3227925) (lf 138001058430984))) (node (node (node (lf 1216014783430770704) (lf 1103478676735262756) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1466515) (lf 1099005867797004452) (lf 7527046286976412385308)) (node (node (lf 10805747849) (lf 1130534361642156102) (lf 10805747849) (lf 10805747849)) (lf 15235342531) (lf 139654017630382) (lf 139649520484396)) (node (node (lf 1302679) (lf 828750302298767380) (lf 1302679) (lf 1302679)) (lf 5302214727) (lf 2105565) (lf 1736788)) (node (node (lf 7046832137) (lf 7969885249331675054128) (lf 7046832137) (lf 7046832137)) (lf 6375956507) (lf 3309873) (lf 134702523580428)))) (node (node (node (node (lf 1597587) (lf 1130488178931875862) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1071984267011932264) (lf 97318390243469) (lf 97318390243469)) (lf 14832803997) (lf 3408201)) (node (node (lf 11879456905) (lf 137999849914406) (lf 11879456905) (lf 11879456905)) (lf 172627285393450) (lf 9076870068535266164902) (lf 8412634117704157593628)) (node (node (lf 102815008792731) (lf 6493992579054663139336) (lf 102815008792731) (lf 102815008792731)) (lf 1035941177416278210) (lf 2056419) (lf 1572928)) (node (node (lf 123708011454609) (lf 7969885240535582031904) (lf 123708011454609) (lf 123708011454609)) (lf 13758963857) (lf 17249018081) (lf 2080894))) (node (node (node (lf 10000375941) (lf 1130491477735243802) (lf 10000375941) (lf 10000375941)) (lf 7449468971) (lf 1585320401457348640) (lf 3506533)) (node (node (lf 14161240211) (lf 138001058758704) (lf 14161240211) (lf 14161240211)) (lf 1581215) (lf 136904835899593) (lf 126454307012636)) (node (node (lf 103914386186389) (lf 7969786148149640167432) (lf 103914386186389) (lf 103914386186389)) (lf 14564270279) (lf 2040055) (lf 8486529204579442917448)) (node (node (lf 1351717) (lf 828759099599880230) (lf 1351717) (lf 1351717)) (lf 51133264076821) (lf 3260681) (lf 1130485978969063432))) (node (node (node (lf 112711552868493) (lf 1130500274231050272) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783085) (lf 15369789635) (lf 3375485)) (node (node (lf 18656452626) (lf 138003608961118) (lf 18656452626) (lf 18656452626)) (lf 12953460897) (lf 892973) (lf 9371900847131911159852)) (node (node (lf 2214846487) (lf 6124985642184786214924) (lf 2214846487) (lf 2214846487)) (lf 13826089154) (lf 9187586568371679461560) (lf 8486511192379956658252)) (node (node (lf 15503515811) (lf 8781650069469870669862) (lf 15503515811) (lf 15503515811)) (lf 1549304248486494280) (lf 3277079) (lf 1130512367248523272))) (node (node (node (lf 1433759) (lf 134701180813348) (lf 1433759) (lf 1433759)) (lf 169328146415636) (lf 61029942616135) (lf 8412490002516081475612)) (node (node (lf 14563844233) (lf 1103503968992739416) (lf 14563844233) (lf 14563844233)) (lf 46734412161093) (lf 1144045712428351662) (lf 8265060181606887161914)) (node (node (lf 53330676293661) (lf 1044936278552674324) (lf 53330676293661) (lf 53330676293661)) (lf 7449731143) (lf 2007229) (lf 123159530176596)) (node (node (lf 102816082665643) (lf 108863999754308) (lf 102816082665643) (lf 102816082665643)) (lf 1558296054108602394) (lf 3473717) (lf 1103464382010146836)))) (node (node (node (node (lf 1409359877) (lf 1130496975025029142) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 8560262136579375169606) (lf 130303739076749) (lf 130303739076749)) (lf 69825498701855) (lf 3539285)) (node (node (lf 1450129) (lf 1130525563401519142) (lf 1450129) (lf 1450129)) (lf 102816351084699) (lf 57731273498697) (lf 8412670146501176623132)) (node (node (lf 102265185861787) (lf 7969732104954111623176) (lf 102265185861787) (lf 102265185861787)) (lf 1646665) (lf 1859763) (lf 136352327729216)) (node (node (lf 3422855203) (lf 7305658340891777351716) (lf 3422855203) (lf 3422855203)) (lf 1008919579920498832) (lf 3187075) (lf 136354475212896))) (node (node (node (lf 1122313) (lf 1130500273828397082) (lf 1122313) (lf 1122313)) (lf 1450159) (lf 17248821471) (lf 3482023)) (node (node (lf 10182981046450943836164) (lf 1130512369932877872) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 2089147) (lf 136355080093896) (lf 8412580083304722071596)) (node (node (lf 103914654638221) (lf 909828288926007304) (lf 103914654638221) (lf 103914654638221)) (lf 128106595147913) (lf 2039929) (lf 136352864600136)) (node (node (lf 827429) (lf 101166210383910) (lf 827429) (lf 827429)) (lf 12544200349672429731860) (lf 3244301) (lf 1103472077786349576))) (node (node (node (lf 112711552966797) (lf 1103500666699710496) (lf 112711552966797) (lf 112711552966797)) (lf 97318457409680) (lf 1876069) (lf 3473789)) (node (node (lf 10805764245) (lf 138004682702958) (lf 10805764245) (lf 10805764245)) (lf 141300197630113) (lf 15906676941) (lf 1409068)) (node (node (lf 6375596055) (lf 828747003226963980) (lf 6375596055) (lf 6375596055)) (lf 12249124504285601103884) (lf 893021) (lf 125358016593996)) (node (node (lf 2617548809) (lf 101166881472560) (lf 2617548809) (lf 2617548809)) (lf 136903762026697) (lf 3490077) (lf 1103509461182251016))) (node (node (node (lf 1187857) (lf 1130514568150859812) (lf 1187857) (lf 1187857)) (lf 12416508055) (lf 61029808136231) (lf 7527109337371195686940)) (node (node (lf 14564139169) (lf 1103509466953613406) (lf 14564139169) (lf 14564139169)) (lf 97926681115941660810297348) (lf 811091) (lf 123157785346106)) (node (node (lf 10805829789) (lf 1044936278686892054) (lf 10805829789) (lf 10805829789)) (lf 1827023) (lf 9445858999802391134396) (lf 139652204838996)) (node (node (lf 102266259734699) (lf 127555697705028) (lf 102266259734699) (lf 102266259734699)) (lf 761933) (lf 3350935) (lf 1103472078591655956)))) (node (node (node (node (lf 2483134469) (lf 137998776172566) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 8781695136252470034526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 123160269275294) (lf 3359067)) (node (node (lf 1812127763) (lf 138001058709546) (lf 1812127763) (lf 1812127763)) (lf 12685107357) (lf 7047274569) (lf 126454307012636)) (node (node (lf 18143888236565) (lf 747672309497905160) (lf 18143888236565) (lf 18143888236565)) (lf 57730333745223) (lf 2007269) (lf 123158724870216)) (node (node (lf 12013838499) (lf 7305703376888051138596) (lf 12013838499) (lf 12013838499)) (lf 123158994157712) (lf 3252619) (lf 136354743648356))) (node (node (node (lf 109960827576452) (lf 1130514567479771162) (lf 109960827576452) (lf 109960827576452)) (lf 16040452267) (lf 17248821465) (lf 3375481)) (node (node (lf 10537312389) (lf 1103509463866605616) (lf 10537312389) (lf 10537312389)) (lf 1144019870952046750) (lf 7315480619) (lf 112161729380396)) (node (node (lf 6936696433977169445004) (lf 1071957875511640072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 128107668906121) (lf 206716307046488) (lf 8486457149184428113996)) (node (node (lf 94569074278532) (lf 999900283486847014) (lf 94569074278532) (lf 94569074278532)) (lf 1098999269653364884) (lf 3244303) (lf 1130496974085505032))) (node (node (node (lf 918828892453707908) (lf 1130534359092019232) (lf 918828892453707908) (lf 918828892453707908)) (lf 483379) (lf 13134568226422339960868) (lf 3383707)) (node (node (lf 14563942551) (lf 138004682096708) (lf 14563942551) (lf 14563942551)) (lf 5033730115) (lf 8523735143) (lf 125355869110316)) (node (node (lf 14966595743) (lf 101164465553420) (lf 14966595743) (lf 14966595743)) (lf 14832738445) (lf 2056413) (lf 139651667968076)) (node (node (lf 7046750217) (lf 1044936280431722544) (lf 7046750217) (lf 7046750217)) (lf 16711950553) (lf 3277089) (lf 1130493675819008012))) (node (node (node (lf 2214731785) (lf 1103509463061299236) (lf 2214731785) (lf 2214731785)) (lf 2023575) (lf 131407277777063) (lf 9150422815860589019164)) (node (node (lf 972878685320429716) (lf 5460866824533992112136) (lf 972878685320429716) (lf 972878685320429716)) (lf 12027736546106405347394) (lf 2023669) (lf 123157785346106)) (node (node (lf 10805813393) (lf 891813891624452122) (lf 10805813393) (lf 10805813393)) (lf 16040714443) (lf 210015244632158) (lf 136354475212896)) (node (node (lf 26941055131685) (lf 1044943977549987910) (lf 26941055131685) (lf 26941055131685)) (lf 6510321693) (lf 3178821) (lf 134702523645972))))) (node (node (node (node (node (lf 1335429) (lf 1103509461987557396) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786243596) (lf 1071975470918910040) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 15101305037) (lf 3227975)) (node (node (lf 11879456909) (lf 1130500274633703462) (lf 11879456909) (lf 11879456909)) (lf 16711688377) (lf 9076870068535266394278) (lf 109961632350236)) (node (node (lf 3959660571) (lf 7969714090555602108424) (lf 3959660571) (lf 3959660571)) (lf 127007486189767) (lf 2023651) (lf 9150539929242110165056)) (node (node (lf 123708011454621) (lf 1044936279357980704) (lf 123708011454621) (lf 123708011454621)) (lf 15101190349) (lf 17249067257) (lf 1884262))) (node (node (node (lf 9463472261) (lf 1130525562327777302) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 1843297) (lf 3391845)) (node (node (lf 10403111059) (lf 1103509463463952426) (lf 10403111059) (lf 10403111059)) (lf 1581243) (lf 136904835916005) (lf 9150593952646429409308)) (node (node (lf 88521223397525) (lf 828759097586614280) (lf 88521223397525) (lf 88521223397525)) (lf 57729259970569) (lf 8523800679) (lf 139651399532616)) (node (node (lf 12013887651) (lf 1044936279626416164) (lf 12013887651) (lf 12013887651)) (lf 116562394103954) (lf 3178761) (lf 1103463281693196296))) (node (node (node (lf 9887797121270329483268) (lf 1130494776672829472) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4362477615) (lf 827491) (lf 3539321)) (node (node (lf 1237015) (lf 138002266783818) (lf 1237015) (lf 1237015)) (lf 12953559201) (lf 1941613) (lf 116559775957036)) (node (node (lf 8117414157133615890572) (lf 8560181037701221892104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 113263389532354) (lf 9445854497302812360920) (lf 136353133035596)) (node (node (lf 1368103) (lf 7969885243834116915238) (lf 1368103) (lf 1368103)) (lf 66526426865737) (lf 3162391) (lf 134699301765128))) (node (node (node (lf 1302673) (lf 1130500274499485732) (lf 1302673) (lf 1302673)) (lf 12550824099) (lf 1099008066820260004) (lf 7822194192156302082076)) (node (node (lf 12416458901) (lf 1130525565817438282) (lf 12416458901) (lf 12416458901)) (lf 14161633475) (lf 131407076245678) (lf 9372062976718496792620)) (node (node (lf 14966579351) (lf 828753600833699860) (lf 14966579351) (lf 14966579351)) (lf 6375989323) (lf 2105533) (lf 136353669906516)) (node (node (lf 1400875) (lf 8560181059691454447664) (lf 1400875) (lf 1400875)) (lf 5570650139) (lf 3375413) (lf 138001058463756)))) (node (node (node (node (lf 1597603) (lf 1130491477466808342) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 972886377069330500) (lf 130304007577765) (lf 130304007577765)) (lf 14832738461) (lf 3490125)) (node (node (lf 1187977) (lf 1130512369261789222) (lf 1187977) (lf 1187977)) (lf 172627285393434) (lf 9076870067985174806694) (lf 112160655638556)) (node (node (lf 102814874558611) (lf 828752500516749320) (lf 102814874558611) (lf 102814874558611)) (lf 126457260597442) (lf 2056403) (lf 125357211287616)) (node (node (lf 8265006124671624773776) (lf 8560181050895361425440) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 15101173905) (lf 17249018049) (lf 139654620758136))) (node (node (node (lf 11074117765) (lf 1130493676758532122) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 15101321437) (lf 3391851)) (node (node (lf 7748434236364146507923) (lf 134701986119728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2089153) (lf 136355080093924) (lf 136349911810076)) (node (node (lf 103914386186381) (lf 8560081958509419560968) (lf 103914386186381) (lf 103914386186381)) (lf 15638012103) (lf 17114783975) (lf 125357748158536)) (node (node (lf 303139) (lf 7305703377987562766374) (lf 303139) (lf 303139)) (lf 48933972254741) (lf 3326217) (lf 1103466580228128776))) (node (node (node (lf 95118293049477) (lf 134702523744288) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766673) (lf 15369789603) (lf 3391869)) (node (node (lf 18656509975) (lf 134705745166440) (lf 18656509975) (lf 18656509975)) (lf 17248559265) (lf 7315693645) (lf 123156845821996)) (node (node (lf 6375612447) (lf 6493920523659648335884) (lf 6375612447) (lf 6375612447)) (lf 1679437) (lf 9445854496202495295672) (lf 123158993305676)) (node (node (lf 15503581351) (lf 828759099868315690) (lf 15503581351) (lf 15503581351)) (lf 1549304248956297288) (lf 3326231) (lf 1130514566271811592))) (node (node (node (lf 1695903) (lf 137999715696676) (lf 1695903) (lf 1695903)) (lf 20669825044) (lf 61029942616103) (lf 8486276978811053899804)) (node (node (lf 14564139157) (lf 1103509466550960216) (lf 14564139157) (lf 14564139157)) (lf 55531042054213) (lf 974947) (lf 112162668904506)) (node (node (lf 10625612834976808796176) (lf 8560009908611962896406) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 7449862223) (lf 1941725) (lf 125358553464916)) (node (node (lf 102815948431523) (lf 111063023042628) (lf 102815948431523) (lf 102815948431523)) (lf 1810525) (lf 3522869) (lf 1130485979774369812)))) (node (node (node (node (lf 2483101701) (lf 1130500273559961622) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 8560289158177139441734) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 140202833862863) (lf 3178841)) (node (node (lf 1204243) (lf 1103509463195516966) (lf 1204243) (lf 1204243)) (lf 9224218816401005428890) (lf 7047274597) (lf 116558702215196)) (node (node (lf 102265051635858) (lf 8560027915313891016712) (lf 102265051635858) (lf 102265051635858)) (lf 48933166964805) (lf 1728691) (lf 139650862661696)) (node (node (lf 2886000675) (lf 7969741127546529169444) (lf 2886000675) (lf 2886000675)) (lf 113263389507728) (lf 3195139) (lf 139653010145376))) (node (node (node (lf 1188989885118226436) (lf 138001058578458) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 16040468655) (lf 15101321377) (lf 3359091)) (node (node (lf 10537312403) (lf 1130514568956166192) (lf 10537312403) (lf 10537312403)) (lf 17114292383) (lf 136355080077512) (lf 109962706092076)) (node (node (lf 121506840682637) (lf 972878683709308936) (lf 121506840682637) (lf 121506840682637)) (lf 15638143177) (lf 1693419988264484952) (lf 139651399532616)) (node (node (lf 6778363941) (lf 891813892429758502) (lf 6778363941) (lf 6778363941)) (lf 1098999269854716114) (lf 3260685) (lf 1130493675550572552))) (node (node (node (lf 774704907479523460) (lf 1130525562998865952) (lf 774704907479523460) (lf 774704907479523460)) (lf 105564995960976) (lf 57731139018789) (lf 3506557)) (node (node (lf 10134659209) (lf 134703462531140) (lf 10134659209) (lf 10134659209)) (lf 9445602263833815416992) (lf 15906676909) (lf 136350985551916)) (node (node (lf 10805829787) (lf 828750301761896460) (lf 10805829787) (lf 10805829787)) (lf 14832738507) (lf 25502253148) (lf 126457528238156)) (node (node (lf 7046750245) (lf 891813893100847152) (lf 7046750245) (lf 7046750245)) (lf 14564368585) (lf 3178785) (lf 1130534357481406472))) (node (node (node (lf 1140957193) (lf 1103500666968145956) (lf 1140957193) (lf 1140957193)) (lf 1466535) (lf 128108608643271) (lf 8264979100320919928860)) (node (node (lf 14564139145) (lf 1130534363252768862) (lf 14564139145) (lf 14564139145)) (lf 97926681115943859833552900) (lf 811059) (lf 126456320278586)) (node (node (lf 106113677910173) (lf 828750302701420570) (lf 106113677910173) (lf 106113677910173)) (lf 1958095) (lf 1720444884563640414) (lf 125359358771296)) (node (node (lf 102266125508770) (lf 909835988728627270) (lf 102266125508770) (lf 102266125508770)) (lf 761885) (lf 3408193) (lf 1130493676355878932)))) (node (node (node (node (lf 4630618117) (lf 1130512368188047382) (lf 4630618117) (lf 4630618117)) (lf 8707709974640019669132) (lf 139653010940062) (lf 3490139)) (node (node (lf 10134659219) (lf 138000118349866) (lf 10134659219) (lf 10134659219)) (lf 12953559213) (lf 66527500738633) (lf 1277980)) (node (node (lf 18143888236557) (lf 7305658325498614562824) (lf 18143888236557) (lf 18143888236557)) (lf 48933166964745) (lf 2007253) (lf 125357748158536)) (node (node (lf 15235063971) (lf 7969786163542802956324) (lf 15235063971) (lf 15235063971)) (lf 1728595) (lf 3260675) (lf 139653278580836))) (node (node (node (lf 1155085) (lf 1130525562596212762) (lf 1155085) (lf 1155085)) (lf 1433767) (lf 15101272225) (lf 3408249)) (node (node (lf 14295474325) (lf 1130534360165761072) (lf 14295474325) (lf 14295474325)) (lf 1581121) (lf 7449894955) (lf 8265060173910305767468)) (node (node (lf 8117288054694580748428) (lf 891787497708224520) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1044953874296258696) (lf 141303956300009) (lf 116561923440716)) (node (node (lf 125355869642914) (lf 1044936279760633894) (lf 125355869642914) (lf 125355869642914)) (lf 1098999269854716052) (lf 3260687) (lf 1103478674856214536))) (node (node (node (lf 385041) (lf 1103473179177041956) (lf 385041) (lf 385041)) (lf 417827) (lf 128108474425509) (lf 3408255)) (node (node (lf 12416376969) (lf 1103500669249847366) (lf 12416376969) (lf 12416376969)) (lf 5033746499) (lf 8523735087) (lf 9150611975841031946284)) (node (node (lf 10671579287) (lf 891813890684928012) (lf 10671579287) (lf 10671579287)) (lf 15906480269) (lf 2056381) (lf 123159530176596)) (node (node (lf 3288637449) (lf 1071957878195994672) (lf 3288637449) (lf 3288637449)) (lf 16711885001) (lf 3227943) (lf 1130494775330652172))) (node (node (node (lf 3288473609) (lf 1103512761596231716) (lf 3288473609) (lf 3288473609)) (lf 1107986675349635222) (lf 135805324288199) (lf 9371783744745506291740)) (node (node (lf 972878684649324680) (lf 828747002958528520) (lf 972878684649324680) (lf 972878684649324680)) (lf 1468229558448218178) (lf 2056437) (lf 125356808634426)) (node (node (lf 12953329821) (lf 1044936278955327514) (lf 12953329821) (lf 12953329821)) (lf 14966972615) (lf 141304358887647) (lf 139653010145376)) (node (node (lf 26941055131661) (lf 1071965575314260038) (lf 26941055131661) (lf 26941055131661)) (lf 6241820749) (lf 3195205) (lf 138001058529300))))))
set_option maxRecDepth 524288 in
private def p19753 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92c2d185e4907f206c0a888368cd319a441f8155101919a60a88153104d16662cc803c860b066401781bc85d70bac18245f18c92171a182c2711102009c43942eb8cd2157c2ad823f0be208642ca855d0a1e1434033814902d205940b0815b11aa08b447981d104e221bc013803d00b6015c0a080b700220c141ad82ea91e7219c408882f108a21ec040836f156523960328a8b0b4d2376466836f00c92356138889c8cd3157c2ad823f0be208642ca855d000e002c0078aa71102019c037816902b6015c1a681410cd2002c55388d511ba20d445d83e5116d23760ef84c1118e03ac3e748d5905e21ec1f288749103157c2ad823f0be208642ac85530aa20af4138885d05ae05fc02b487390d621be45681df0f8921762af85590aa61544033808511b9202e43787b7063621ca334c833114a0f9445145f18aa606840fc45958be207ae2ca888103d62af444c81d503ae1f5c47d802714a116862d085cd019116560f586690416083445488bf044a16540a4816902ca05840ad88f71056210442e86d301022aca2cac59502362a9442081eb0cd2083445f85f1113207643eb88d501e203ac42e811d101516560f58669041a22fc2ca87d703b217c444c47eb82a203222e9c129154916562ca885d01e223522ccc4a9038516560f58669041a22fc2a88a990102166403885d30fae235413980f7105623cc47280c90b8e16542eb8171084e10a454945d38b3208fc44c81eb0cd208340ec88be8b3305ac0f58669041a157c2ac85530aa20af414082d683d71fac3348abf156e217403c8ac111522a7c0b4816502c223dc4158841023e02743698a99156a019406485c90b32174c0f58108953f19a455f82350aa6154454f82bc958319a455f82350aa615440fc800b001e2a9c4208ac1057a01bc0b4834d11ee0f944754ac18cd22a7c55fc55f0ab6154c10e822104762aea55ec6690abe156c2a9855100ce01a415e824f011208741108abb833607e2301c6490c052ae632585ba956f056c2a98551046a0b3415e46698cd2235255ac09d155d289e2af85590aa615445134aab8aa6154415e8073057e0d8c0b780651516175a552c553022919a62a98551154a0b2c33488bf05920af403382508597154c2a8815b05960af2334ca9d115219a40fe888103fe1fac5548aab0fad2ace04e8ab180ca2abe2de8aad8b3a172c0654aab84e2076444c4aa9805e157c2ae8083037a015c00580eb02822a9e0b08a88954b01a454e88a90cd208d445f81fd110207fc3f5802f00ae08fc44c806d005e06f40058a89154a076407587d6954b157c2ae814101e207643eb4aa38b8e19242d34aa18bb21ae632585c28cd319a446a82c9117e1ae40df888103a609c444c46698cd2154c2a882bd0d7208fc11a8899117e074c0df8880953f0b2446a4a9d8aa60712548c35b0691239604b809d152119a62af855d00ce01bc0b4816102b623dc420885d07ca239447583490cd20d6c0a1462f8cbe19443174a9b8aa62a3a0e2c23b03e906fe0df800703892a660a48553029605344208a8f10552a4e21088f6951f029c08c4a8b8c9216e2472c11b023a047c40587eb005a015a369c36b06ce239453588ea8d731b4c2ac850509fe1ae414285488d731b4c35c854511a91b4e54586d30dc5289e034808d11bb0b5c15e46d38d720f042488a870a4615e451385368d73156c28684ff08c22a4c3698a8f094e1ae4479855b0a1a13fc46e88e5061e119c54bc009152b003c0de48dd862e2372549c6d30dc52a465448840951f2a2c25686e2951b149c2bc85a58cb61694326c64d0aad2a2e2ad850d09fe1182544c55302311b4e2f8850d0a0a2a2447d848709361b4a544c551092228a436c4a878aa21b62514c523145117c613888d48bcf147c20583b6834b179c2f841a38346069428c4a778542103c53b4a858a4615ea53dca7b0be129fe31f85e98ca217a2216c557085a29fc3274a838a5a146c2c782830a952a060cf801094ff19443104a7d82da0b0a2f3c65d0bcd297613585eb8aae29742f5461d8cba187253dc65d0c7929e632185ea94ef060c025814294eb0a842ba439d847207ca1c9c39300d60e72539c51d08c215bc1db4a718b0e15220cec19d033629a2537ca69033629b611d81f2868b0b841a24a6b86f20b841a6454f8b1a153a14bc55305360a5a534c553052d299e033806b0839299614f857494c71824530c6330b99297e186847788ee11fc28c46298aae18a452ec6430ca5067e0ce819f0a31296e1bc830a94b30e0c0394a5786ea29560ae841c94a7163c2a74a4d8a56153220fc551149a107a528c33b0079293e28d85290a951f4e21b844186ea0e6a21dc08d00790b4e04882d304ad0d161bc8344886b110421d8574885f10d42178574883f1f3c1f287d28837107c037841a948f0dcc5234a4d82ba10dc525c375084129261b983310615291e198839a948b155c160864f0ca217da521c40f054615d2520c40f0ae928fe1fa834309960fa451ec5570c3a28ee32e864c947308f40fa4a378a72116c31f86278ca2189a51ac5570bc618d432a4a33880e15d21f6c3f506860fb2518c3f107d528be05280ad028128b61c4839100e528ae291848b091e124426d8a298a7215e4513c63d144b197432d4a23815a044a510c77b078a1d921d2c3a3074a004250fc4f304d1) (ReplayFast.packedGroup 6 0x221c445825115ae07ec27687de90cf058441882bf00fa019c0368247110e23cc12887df03f6004c276482f8fb22b922d1c16100ce01b40ec85a304ae20d22d1c14903b201f456685cd0c6616fc2f08a9b03aa0722276c11f008507260a4806f00da15444338197045601940e485a308d613b445f480b857e2b9c2af855d02d605840a1882f03aa076440583e510f605a445d487b80da2a440b4887a905f058403681d903aa20ba405c14910162a5631985cd019d202e0b5807d0b5a2a54405482f905e20d254ac55f0aba05ac0b081431102005c036887503b22a52405c55f0aba05840a1814100da00d401b81d903aa202c43a8a95952222da405c02d00de29ac1a4834d1016015454a4ae78abe15740b58161028620c4573888111212b9e1f28ae582d2225247bc06f00da15441b2836911c223dc571c48309d92266274889895c30064193803695bf11ac0e846d386de1b4a56ec36706d62084535881e9573000c0328ab90b2d219e2a988671576226a56dc07107352b660cd821c8c1717d43054ad78446021c56ac2c904ad2b4e2a9820903e92b4611b84e891ab2354032420b805e082c0cd81bc8b7716ec03246678062199a567c5ab0b692b3604e80c8959715442a98161158f08d415e4a9b80da2a6a562ca890142051a553c00b154d2af611881f8956b154c54241c78cb6071c07c45f38ca217ca554c07d029a05bc06485990bb52a6e03382569533024412b482f905e2a46043820d04a123ce043820d11e52a1e55b8834950b068411c81f8944f14e4468c5570c7e1944327482b89d220aa456c5230a71218e0ad8ab7154e174c0058005157e06f242dc7bb110d190e19783968c83190c3204845903620f632d88368c231944308482584ba09aa3fbc2c9106d1fce12e82688cb7057c54d45c38cba196c54242eb8b86192c2d441519066130441e408b848a1fc40c6859502a2222c0e981d903b621ac3e288d105d6019c0458a2685d700ac2868505007a0cd417547f18aa2090c3f0c37709d11f761bb80728fb708941138882860b229418280d182aa03423ecc36b06ce2af23dbc08311591eb612187a98aa213a20e3c0a1154d05461228151038e1eea333c1990379168603584e882a305440e3c2430aa2154c0e384e18486154403784e8838f0a0415e415182a203c427081510b42052454d8595038e2a7428685050596130454384dd0bbe29ac24786e08bbf214c0a688208b4303c406f859c82a313840a4815104e61674544800b000a06f43db459d8fba20340a5880e85970524424814b029a20cc54d881482a313842ca8a9d04e60b2c038815103b21ef20a8c4c103b205243d687cf02a20d343d8800d151113862ca8227153a09cc54381d90b3a03c407387ad0f7a1ea40cb80990192173431984e1156a2a422cec1db03b2074c2ca8a9d0fc216843de85df0b3916860e981db0fc22a1c2ca8273044e2a74075866710c620443fb819701321684270466783a6076c3f0859504e6089c54e8667102a0c1406485cd0c6616fc032836906da2282333c02b01ee13fc2ae850f01d60ee43ed81d303b61f84543859504e6089c2af8553032e2aa40de81470016045c27086330b9a1fc441287ef103a0ebc3ec81230ccd1fc6064809d01321fc2270c5bf0bc2019427081c88fb7074c0ed87e103b209cc2af855d0aa6203c3d98ac5108a03ac3f980990192171c55481bd0c921f6c0a3800b0b62006c08b8043024220b23f0c0751532020442d824b108907f656381fd0fc12b260b484248bbf0da41b687cc8b3b165411480650b7a16742ef819709822b243e642eb891e0baa450c8a314d62282564c47503912a4603f8a9109821f3a3dbc1d303b21eda563c20303fe218a562c02b03a62112561c5db0b5718ec2d547cd8f9e29ac3e647bb84e606343dd859510262b0c0a4814d02a2211c41882cb151201c411d800d11060d3426088908f7702043dd8846958706344098595158208a403285bd0b3a172c54f80c895830da41b68abd912229ac44747bb80fe03c43dd4a9f812e027454f4ab580fe01ec44087a4953f2a9c4184a99810201fc3d94a9384d229fc29c4a91953a020403f884901e21ef23eec14d02a220b20fec1fd0fb92a2e2888505059609fa2d9c64b0b6528ee27d8557147618da2d2c5a50af523ee2d28a8491e700bc02b48dd8296047c032804511ab16e432485b0915b009c02b488186e22a42439c59d10df16f4032485d8c76181a41fc5110a0a09fa2f2c23b03f117062e9884c8b470da41b688b714d622d2175c5510dc21374372418d85d62afc54e8271031a2272182c097013a2a9c419418d8b2a09c411f855f0ab2154c2a885a3031a0b5c15e827b029205a40b08304831b168c2ca82eb04e22afc11f85530aa2056c15e827b031a1f9a125c02b14a1063640d85c102a201ec0ff82bf045a06340398363049506362a8806b031a108446686e508261b6a2e0c83702fe2a922d1c2711159107e1b8807285d709c42ca82eb029205a40b2816102b6107a2ccc63b0b95107e45683058452206c4288837013a020406488dd0b9618ec2de42eb847e21741758199005e16542af85590aa6154415e8073057e0b5c13d85d3060a07ec0e8883f106e22b42868505083e0dcc242441f84520d8c0cc8599083e01fc125441f86e2107a125c0650b82)) (q (ReplayFast.packedGroup 6 0x196c03281c91552055442b41c9901e053c413406580ca07ac0e4822704571f7c0c6422780ca07ac0e481490aa2154c11f827b057a0afc55a8ab7044e2a9408c86390122046c04b837d0fb608b42ca422780ca07ac11781c883d7052411584df0b81072603281490aa620344098119001a0d34038836306fa07ac2dc4065829215442a98227156a08fc15e82bf04f601942f0822b154a04642e0811b012e2adc36987db038f13042ca4065844e05242a88553047e09c415e8ab50abe156403281c9154a071c112c17f05ad071e0e48035156e071a0e4c1c902a220cc11286d31069019611381490aa2154c11f8271057a157c2ac85d7154a046404b863905ae060c039836300ca16f431d85cb019209c40e488448c73154c0a48119012e2a9408d823f04f62adc048806b06c62aac0328aaf101d175e113822f84e2072441b42278a221414113822b0cb6170456582c904fd08ae03f807d03922a1c41642278292144428285510aa608bc11182bd057e089c32d8aa502322a2c13f811b0016025c16481f904561f6a113c5530292154411182bd039220c411387f7106908be0a485531026046400585e50bae203411785950f520764560422f845e175e40688130b7208ec12187a90b2a18e426081d9112116e62a981490232025c552811b0cb6154415e8a8b057e01942dc85bd0c9218ec2eb85cb02de03244074813901a072441a81d9106120360e481490a2214142a88553046a0af4164883d04fd16fe1c185be8fbf0df42df47a9916e226c26088be8b83052403e807f0b821ea2048c55f0aba154c0484151839205423edc81515522122048caa50232028403980870122051a3d6c6030b4d1b4e1bb86d2845f0d8c3d641eb845e07aa115c7db0456221a3ecc23100e51eee04386fa89bf08d426f422f845208bc44346fb846601ca369c55115a116fe2a885be8c0f01ac03882548b7f090427441c9839205242a8842586ea1092182c383084907260e485bf060a076445d45bf8f762252182c1490aa2154c11a87df057907263f881c9031a16fc0e481490466137a0e4c5bf03920c1411a881a860b1fc42df81c90b2a01c41a682d9044629ac0a98235101a1f6423a8812839316fc0a481c909be206a0e4c3050fe2165411685bf14d61b4c0a9814900ca16e42de86490c7616c437d880d11020dc41a4834d069e0b640398607012611d40e488469027216c445480d911e076445a46fb8b7e052426fc371012a01ca182c5bf0fe21b4c0a981490aa2154c2ca8305156a08fc15e818d102609ec15f8ab7102a212404e8aa91562041c26f86fa860b0c1411d83050b7e154c40643058b7e1fc436981531152220c117881d102621cc182481d846a18e2182c5cb060a2054139889c903722043d44813829201d420f480d83f2003c3f3c37106991f8e00980468b7f0f942df823f046a20322dfc7f107ca23ac36981530fc6228c11685e100ca16f431d85cb0b7e1f9a2f0c07d00fe1784429481180d6095a406c89103b222da3f3c1490aa2154c44882bd03b2231c16488b68fc70f942a98ab503f222440cd81d510e91f7e16488cc8b7f09ec56685be8fb30dac43986068f5301fc03b87e28c0f181c17e831b111a076445846399136076444145e1956e22da2e6c37d09d1138612184e88293056c0a44197887e0e6a0a4c14900fa065c13888508293065c0b0806f00da13840a4883b14d618e43f345bf8b7e209a0a4c16909c2065c55a81490b9a17840b287a90b2a08b403285bd0c76172c3ec8acd104d1f660cb8ab509c217340b287a90b2a08b42f0814907ca1f645358ab310411f6627081491566207a3d4c19704e21384037806d0c7223122f0c06f00da1ea436988e111ee17822e6c8a107ca2292270c161032e2ad40a484e10fb217344208833101a08b403245cd82d205943ec84e1032e2ad40a485950fbe019411685cd013a20522e6c197156a05240378595045a205445283e50196228c2e6834d0c660b6430482fb0636227a3efc5bd0c76172c0a48acd02ca1f640cb806f00da209c1f28821069a1f7c40e480d8fb213840cb816100de01b43f3834d0fbe20e2405c09f01891fbe033806d04a91f9e0cb8ab502c205460a888408fbf16f431d860705b2003c18d8adf05f91f66270836d0b291eee13888cc8c73154457145e194d6239a2e3c5b900c9065e0b28196839322343ef8019023e01120cbc1c900da154c4098197102a07e40cd81d51021065e0e4806f00da154441581c9102608ac0b4882715ba058440681970b7f0f944104197832e0584406814900de29ac1a6881f05b211d440e801906360bf430286070c9618ec2cb85bd0006019404d807d0fde203c073881a832f01b42a98191032e07e440a44ed80da13a20e4c06d018e07242768a8b00ce01b40ec885115aa21322d1c6510c7213ea276c1c9018e01b454588468393168c27681c902d222543ec8a9f02c220c403e814900de01b42a88acd1552173408f86330fbe16fc5698065110608b444c45a389da0724063806f00da1544443883f09d21eea0e4c16103b2072441a88370592168a0e4c14903b201f404e8acd1552173408d811f0c66168c2df85e103aa072416487e711e621aa276c2bf00fa05840a4806700da202c2d18831159a171c2e686490c6616c42df882f00ca219c430801703be) (q (ReplayFast.packedGroup 6 0xbea52dc009001e0e941dd4a59845201ec4374a41853a290252bc2e90a31294e041803c94a30a8c0a18827149f028408c4a4d8a4a1e1c27882b90576293c2c485210b0a136c271807314a20fd45264a51949a13bc1a184cb0c6e18ac2614a4f8822105c0398a3f149b0e3c3a242998aa60a642ba4a478b222992325c64b067d116622384588c2b13c4279861491d7056c44344e584861392316c44b11d5183e307862c87d30fc420983e894770a8c26c80550439279648d89b5063626da4f1c9ab137213044e049e18a5625962c7854892c727444b081ff13b923de1ee854a91d712a423048e783160b5a470c96512c6047c4a848dd8c7e17a4412461b87a20eda2f6c61b0bd9235605881448bd717ac3f948cd8c7e231e2f487f28c2b0ed413585ef0c29231612e8a5c87d7104c1f547e3802600dc56787e2917f10240c08142908321041d948bb8ae60b5a45bc2390342074245ac233115122c626684dd1519069e0d381a90a3122a60cc81d0914b211415180589147108c450c0670731227e1b385c6913b07944df489b810e082402d45798a4e15e244cc15b00e522561c08310846308c412a489186e60e5a0f8c19b03e10a2e14585a2911f127c399488d8932124c39745c38b8618f2328c0230ca1221e11d807285d70c941d7803705d602d2441c35f073102ae055811890f7114443ac5330a31160e03580690b0613a202ec46709aa135c02e487386da11b417e486780e201ac0e88379800e00f2186c3790619218e14981f684b3021c02d425384b201a41294861881e01540a3485b88860f6c1cb48578b1e15d2429c405076d214641f83b6909b02241cc430d85c20c32424c443108f052416b48458112016a420c6130ca513d6308862708b213d41d944c58c6e18ac262483f8a26118241ec44f089a00420c2c29b0ae905e60c2817900e520ee468853683e7066c0f9483991a214ea41bc3690b8d20d600281bc906729dc03948318062070a04bc15d0126025a417c01b00f220b431285f10b6120b60918042905714740e1409180f60d4400f8090904f10240a3482180320c6c17e87ad006d207e40f89e5064a278240fc31b063e278a40ec37709cd04460af80a70221206e26c83608f8b010c3e28170902f09540388396886b025412a42e5881a15d216ac5310b090b4617282e30a3104de09b843505aa0b442ba4435826a10d412b825900e201541cc421b86ea0ce41cd42118422086a3e9c0950fa520560b28072902700dc407cacf008920361f8859e8fef08dc12847eb812a095a166c2cd046a2a623efc22d10dd1f6e03883948faf102c2ba47d385921f3e11a8256829308d40a447cd82d21f023e4c2db05f505260b4814889db059427647c58b6617623d4c3830f511f061218a588f7b0dfc18847b38b8a16d23d8c37f06151ea62c186548f4b0974146465d811e2942065c3730615000e0658a61000519661b983948caf085410985748277022409d835d00b1195612184ea8ca30ebc05a464f82d21072325c3730625086e1af805a842f086c2b882168c93160c211463b955a16d231ac08900ad18ce2c38a4e8c6301e446e4625829a03222fdc6510c9d166e31d859a8b8b18ec2e245c78c92171a2fcc5fb0bf117be2fd85ee8c471894311461f8c4a187a309c6250c25183e312860e8bab18942ea462b8c6a18c230dc6350c5513ee32e84fa8beb17d430d46018bea180230cc6330c31177631985dc8b2f192c2cb45ff8c9617fa2abc6590aad194e32b85568c9f193c2ab46378caa155a2cfc6530aad13ee31b84fa8007167c001459b8b36000a2cbc597000519a604e87ea8213052c084465b8a3629c22a7c51b0a9d18e628d8a4c8bc7146c52945e1811e291a2efc0930fa5118e28e84628b0b15442c245478a36151a1dcc51f0771118628e846088d3147423444658a3a1192233c51d08cd0efe28f83be8777147c1dd43b78a3e0eda1dec51f0779152628d85488a9b146c2a6454b8a36152a032c0650f99175e1708a5a887700ac21d424b811e092a2e9c0650fad174603287ce8b9701943e445c180ca1f022dfc0650f7916f603287b28b7301943d2459d80ca1ec22cac5890ae913b612187dc87cf13542ba41098136047408443e38c6a178a09fc35f086904f609f857302790d8e21b8a56860b19242e842cb80f6080c00e804281930264064422f843e021c12b422b80ca1f12113c1b5146d07f606980ae83d700ac01e41c987ce0f8c51d418d80de13b20a8c09506e601ca0a4c095012f0dd4039409191aa011a032c5510aa6052403281c9047e0af415f827b02a2063455b859d012e0dec048418d82a208ac0e44151839205242a88553047e09c415e8ab50abe15640a881eb05ae174c55f818d0116218c0fe418d839207ac0c6814902a208fc55285530aa20af42ac855f04e20b5c0c18073070609ec032881702aa22ea0f5c151039205242a88553047e09ec15e82bf156a2adc04881eb012e0e0c2ca4151839209ec55a80650cd216fc0a841c9829215442a981c91026196c08c800d069a01c41bd82bd15160afc04b41c98292154c4098119001617942a9881302920464002800b0cb620340e485950f5207ac2e98abf011606f40fe41eb80ca0b2c26085de8393052432d85510aa6090c15e8a8b057e0c1404bc5530292046404b8aa50236) (ReplayFast.packedGroup 6 0x1034136426b89ba15e20cec26b0c521b6c47d840d098e147414e85530aea1234061852108ce06f40ce812b06c21af626584cd0d7923ee26686e28d8b132c26686c48db71dec135841307e2194c31186db07d20d0c3a246db881a0a7426a836108560f041db83bf0a26145c0958b348c53103414e851d0aa614d436d84c70c5215d236dc6db0ef5235620680bf0dcf0f5c1df46db88260fc447d463785ce18a615385928b9b096c1344521881a144c227844d163a0ef2261c1b304d112361df83bd0a8220fa1f1c4cd0db50df6245848707020c2a174c4d50c590b9e28e84d50cc509ae1a08a6b0ef60f8c135848d06920df457f86e508261b0c31486e084d70f8c3bd840d053a154c26183f1054e1b9c28e85930aea13541a582e705d209aa261c77b081a0a7428e8341054e154c2c98575098e0fa2246c40d053a14742a984d5091a15d4230854116450fa61f883e887c70f8c3bd43e98c9a187420983e909e216921f1c4cd14d60d041f182b10b9a2bfc3c684c30f0d0f8e1538261099a103414e851d0aa6164c2ba84d506960b9c17485190a420fc41f1892f0f450f8e20985a484db0f645a142058b3e18dc53c83e304da081401f88d496930f7c31c42c58bf617dc1624b47889612442324b4589aa119a364c5870d9128de1e08b42891b0ba43f3426b877a0edc05883c1091a131c135448d88ce11840d684910919272e51b863f09ee272a2f6c4f30bd91236246853c968702fc1df4b418826149a59ec4130ef91a9e1f883f70d4d2cce2898509167929b65368a688ea70fc41fa875289f313e45994b3f8a4a1e2259ec1cd091d24be2cf8a79076e0ef41e080b1125e20e2599ca790e971d2c136426b9072167c279826a8e9702c41de46a38d460fec1fe868c8d471d2c20186a28d231a443a984030d511a461fd83fd0d2118be1248a4489871374261862f0af1290628d855304c214b428c4629899618a2122c245166518a6261862f0a4d11663148458943f17bc50f46638aa629022bbc6630a4f1374293857696770e844204b39836e2c9a59bc4fd0a02121259aca6f08cd2cce0b582c48d9314a42c2462b8d761b24265862a9663062c2214a5785ce295a50aca150aad18ae31b862b09852cbe1e287768d83132436044c38892137426146c1899a132c3604b2d878a02cc29d4b2b805e0162594c3c50a77185429d4b27888e1324314845a964b0b9c05680109647102c1b883b707460d320c2c55303092c861b8839a95e301a40358af0963f01ac1a64b1d8176004253fca7f0a792c6e14f885696332a2c2344b1780da01bc5784b15871a01ca3d2c17500e5162e2c58584834b06943d24a7b915a29ec3d24b13904a29fc4564b11869a0ba42304af183f2003c1a6466195e21982587c3c70e451ca61e38728961b057c0538112961706b4233453b8a762b7e31f85e90c222b7a584c093073527364e6853c960f18fc29e4b058bf6167c31f8a79125e14e257fc4a708962bfa092c16d02492c0e2538a98960315144804aff8a56121257ec4dd0f252bee26e87708e370f2438d448d891a18fa57cc3a107d12bde2098946844f12841134af58012070a42bc51b10ad2bce0dd846695e319044564aef8d5e02cc3b9426b94f209aa576c5fb0c7e22b2575c337065a1222574c32f091e12ba573c0a101891c961e183c50e492b960ab818e95c713243554adf876a13e41354add8a4620e2556c8d10a7929462048a508f8b01e43e24a8d81022ab2451c07d02e1011e1ba88a2803b00740234a0f951a283a441c0891105223e249888e905b006c416461b880a186a210c16308412b5e0b181129553006c55448a581122292108c08904212ade2a9816102292aae0b18aaa94a711e455b4027804e294a09dc02d02750e0e1c1823d00e52b56058826e95a7002c00281c295a3145c13f4acf954600da566c2db05fd2b2e1be823d09cd19261c181690c91274601880c4911b280450684c113a11d5626584c90ea91f0620283b88e6314cc22584848e5b1cc4446872c8107020c3e04ac1804e0cec52941c1833607021cec453002106860d0839c955702b408c4995932a076455542d585aa0af2210c37b084119b60d981b50cd92ade28385010a1a144c0d1823303a12ad62078146955b048c55643b387e60e841d94ab38862107221ec39b087310e421e4aaf829a0204558443d887a15d231dc01b0132053431d8aa8955b080c02148d7864e235a555c1d513392aa6091807900891ece00d80790f652a962308a9f8a260ef2023c203008d2a662258460942b17bc1374a11942a28444994a15863e2852548c93713f20c6c4f8493f863a0c8c49f4a15862e24c2508c32513d9283e50a8a0f0652284250ac325064e2852546c31b06420c7c50949478b8622b24a1c947062e250a497c4f304d5248e4978922951712dc25a844b08cd12362f4826e8913123428384888f67048c3d94a1988160ef250bc5230aed273631f89cb8bd209a246ec8dd0a791ece02287b30169196e294865a85e7006401b82f30bfe16a24b2c52d050625924d7c4d70ae9208616d8820932b26540ef89ae925b074c0ea892c8bdb17b413449c9942e272c4e4846d1399285e5458a1708de2862545c47108ea2872497c1d3125d21861518860950f07640ea899a94ef112c2454a7183b2275a532c2db062e)))) (q (q (ReplayFast.packedGroup 6 0x545674a1787f22ca2215c3f10855276e28a850704fd13ee12e84fa9293246c23a8932928b135c54f84669283006c546461d80aa1872041c4d915e501ee0b48082803b01ec00e482d80f220b2294c5870a511dce26b877291ef14b42c6828511ed04de0448136849f093c1268072924f0fd42cf445188a20c2a294c52904861612458c0b310491f061e987c0907f0f4c59848358442087c12681f88b4301a42d041e9941e25040f489488f4b034c13f4799889a11823cac53309151dce22781b908c5170608781fd816e07f2045c5c1011616e2147c25d051d1d9e1d183bc8eb30fc41fa86ec8ea3159c0a347378aea2b140a1434380ce0d0a045ca9d011607fc2df4729833607da005c00b10691b7622684668db70f4c1df4159847e0742085c10b0282056405741e9863225120d2c1e903491b3629986bb0a311b1e00a80368cbf197c4878a8713251b160d987f2815309fc05485188d8301a403382bc8d77098c35d46b781a603ea32fc6b70cbd1aee1328010872b0dd41ca46b783be074c48d4661927627740ec89be828b051c0a281750231197e4d68a87124d193605180a50a3118a60be87a48afb15f44d681dd124d1876207881a834b06943f945ed919a22b20bcc17900e6012452845a58a7222b459f457d83b6079448d457b8cc2285a27cc3590ae9136e291878c892b14241db4447892a1e821f5c533090d0ee61fa873e873b0fcc3b94105871e0e1c0394085810a1e04130810484db10341de422787ea1b6a0f3c5ed08b504160f384c9088e04142918226820b041415a8796840b11441ce41e78d76041608283f103ce104c29184c90b49079e08281e707920fc41dc840d040a235435b420589920f040db859f14f209bc05883be83cf04140f384c907e22b720f3c10507e2079c15a86d883cf132436041a9878a1b1a082c3f10352103413684c9053a167c326861d07d6104c2be81e7040a041436b8a31036e0e7c27c42058bf6197c14e857b040a1b5a1f5c26d056a1e3a1dcc1a9056a0ee426486c487730fc436684a1167106a613680850f3a09b43ca826d0dae098413682b509921b741fc864d0c3a17ec32f829d0f4609ac31487290eb20ee41f5857d167214cc26d81050342124424381a914d91ca613686dd09920ad43d183f90c9a1874394810507d51ca613682b50dba1e8c26483f9053a29a40f3840f08261694102c4f304091b7613687728d8b0f141fc85ef0bf62cec22b8b068d8306dc2f746bb84da1e5220ec375083909b6136877a8c6f0fcc3b6405180a22ad2310cafd0f2d09b6042826d056a1b043a286290f1915f620983f114d204142d284f1146109b6042834904d90ee620983f10bf6197c2be4349899a132436e426d84da041420783b908260fc451e83f107d628c43b2839f06910ee615a878c840b06dc1024349817e0f641dc426d853a146c130852d04da0d2230fc2850a9513161bd841c87d30e1458a43498aa629b4534800b06910f0e16883128693003c1d381a6868701bc1ca42a986e20d220cec6b90c090216042834312ca02141a1877b033a163c1738739095a129c15486bd0bf6197c1f48b59078618a439b43c3878617ec310842b098a0bb459d44c588261dd21f4c75d16821d5a1dac3c30e450d0e15a84c50c6e1dec04286c50d7a067439c86530c3e17ec32f829d076a041435d83e908260fac1a185270e791b1658e84d5098a2cd235dc749169e1da231bc08508962904295883f0ac618ae14285488c27112c2bbc4d508c1150e142854c898b06742628739010a129c3bd86370d7a194c30f85430aee2d3c3ae45778d8a1b322a1c6530c3e1d9c362862b06861aea262c08505ce150c2a084a7095a1dec0ce829d098a04143948612898b13142aa8b43091a13341f584130dc2187c2bb44c58ea20fe4329861f098a1b943b3c3f907d5131612987670e2e131439b476787f2194c30f83ea8ea30fc436586c58eea22c43b84637820a0a743948085033a184e14e826114da29042bcc00b001e0e9a262c2490786276a1dac2610a5a29b40078578810b18dc04282b5033a1ce41da83a1098a1b14329861f0e8e0d0c57c878e898b1d443cc8b3d147d0ed60ce8766810b18dc5a98085033a1ce415a83b487db112c23243b5878a131435e82610742194c309861f076a02c452e810507d9131635e8261078a0e8432986130c3e0ed40588a5d020a131252ec29d16a113161f58748810b09840ce87391696194c30f83a1053a1d041a183ed020a29a40f384c509de13dc14e8a6d000e167c320853914ba1244058808516992d4e15a8b5716aa06745a98b5986860fa43b44b57833a1cfa5aac19d0ed91ce61f9873896a7132c26686ba96a31ca45378a6d08ce001c042c56f02820514042805a969f0e841f6473987e20fd439c484189e221025a6c72914de118a43ac51d089621d22f7c5570bde09a4279883887d70e841f54b4b8996133435f4b43899a1b2a59ac46108d2113c0de4b1d881e135400480510fcd1ca628a844f14d91c9612482c08e371ca4392871b0ecd15e600583a70af11ca63af87290ef918de15a863695ff05ac0a34aa1889e06aa0cec2b503391f9e3f38360925f0d8447dc089073502d605a8aa102e11b6e326861d07d918a61a183e88af314742a98267089e1462246c4cd0dc906760ce878c84db) (ReplayFast.packedGroup 6 0xff43a74a9d80ce01bc1cd472788261c9a466c8cd0a6d1f5e28f87d692df053c0aa896e8d0b100c1ff8684941b283454e89be972b0db44104b9394c619a25c8c095073513de27b87a2971f015426c87e6971b2d8c2474b8b8bce144c5a24b8987ae2cd25c3c4cb0e7d2e1622588989707132c3774b81801a00240624b7f8dde133c37f4b7b96f6176a5bec23f15a12dee2cc86688ddb1bb41fe867496f30fec20186a4834714540d14b778de62dd6059867a858704741614a958a16140c2888517152909de28a850b04ee121a5b9c0b90182004254fc14b153d2dc6049872c85d70064175430186d60c025abc4a116ad22760ec889c96db14045b64b49812a081a41fc591107d2afe2c88b4894ab0a1452a47f7812a1fda045cabf01152bf603b8afc909b0dc442644e38b12138a24cc12709312a3e0af8a8e8db7101436d4ae995d212da054c265015120d614f8834967f148c59f4b2d88022cb2540c03115012a7e03c8a9e960f07fc5834b6f82c2221a11ec23d03e52b462848ad096db141c28a850d088d2dae5b480848c3f0f6430f4b6989b2198a5b0c2850c4d06ae0e681aa908f16441508846969310245b04a3589b206124d7c51d135d1cb61bb872c907f101441f462789562d2227bc4dd0f41081e1bb839a808301042018a35040d116e00589d0834709fc11f81a2836f13440db86270bd213dc22d4a93829a05c2271c52f082e138c2c24493892614945494b6385a20c2a14cc59105312b0e1b5842905f62d8c1e54ab38c0a16a417d8061006d0bae19282eb15862be2167c09b059d228603788a08f37028408944998142055c0894059805a0162223c2d1061d08261048447093e12643cd4447888e1e72543c83d08c929561ef852d0a99253e151814081ff00c401580fe898b058c262494d89b20e5a47ec0950881226626b8466911f141c2848a728fa702dc43047518aca158c31a836085cb0a742a9851f05c91cb6121889888670284543433581020cd2118c5650ea10826396888f0e69021e043820904610dee219837a83b71f4c47e81da8fa71f4c4a74867872e25341cd84d9148d068e0d181d0866b08a44374311866a120443383108df7025437d410384ea040a4a6c397080e0e6a44fc14f113d1f7604a87dc83b7076c4a6437b86f629524a8c375156511de23b83128fa71f4c4a84b5f865e032a3eec2370fb92d7603f803695f301f401b40018002034254ac1a703f126462e7860b0601255601581c308962be24a9c32d0bad252e54a860892330b4452442e185c2292247ec27112a1076e0ed81d303b2254c4a5824b11f9245e14e8ab491c30a8c02481468e0f255447046818e0e02cc340490d829a033a3f1c0770fc5200601680c483bb237c1aa88008003000417d41d783ae269c4df81d51275075e48681dd03ae243a486c99303c6246a330c161052d05ee0bd84428afb15f4330490b922e24644c8890b122e24644c8890c9233245c0f081e303ae2462485c1db121518ae296862a844f132c1134b5b89d21cc22cac4090b292bce20283d1077d2bbe2438b1494871364521499183ba07940f18990953f047c0b849998ac608723bec40b153e2d123bbc5550ebf12844cc45958aa2165233bc3fb080619da3a3c4d715e51d0622781b916891a1e1fe85fa8c1f08243db435596d20d5428d878a86ab0d541e28b5c875b1bec24340cd813203321aacb6901662d6c1aa8aef16be0f1c1e281b50d0e1d7c1c5877686ab2da428d8355078a1e2a1aac0b116d20eb41d78b5b0a3a0d5422ec1b50f010d562b6856b028e00fc28e851b0e820d541c584b711b50d5628e87810a360d543bb874686ab133c1aa860f08b91dde0f384cf0e891d0628e851b0eee1df40f384d1099e1b3c430874089ef13dc1344b698a3e1d925b3c51d0a3612da336c1230cd92d9628e802b0386066c0df856d0ad2009c21d821c96c7180c30b47ad8f5a228a5b0c18708852d7e28e8b5e88b3132422c4aef8a36147c5774b5f81661a6a5aec77b030202cc34f4b5b8a361e2c28e8b5989421e02528c02314a11d7e28f869901661d7a5abc1b50bd92d560508ad696a7147c15182e494ff02c441283c114fd26660da81e69247135c23149179332248c48b4999933207640ea89a0933326640ef89b296a30664418414982921b2205ac099029a02d25a6c56f0ae608724bbc02f108925565a6897712a92d3e26a8468969b048c4aa4b4b86a21b0a59dc37306212ce659c89a713ba074c4df4b39967207840eb89ac9673266c0ed8992966b102c1df4b31880217ea4abc0cb001200f24aac957023a2552594c317075e1a124bbc12112ed2c5658a849b09421e6a58ac79d092e1e82251c4a30f392c1e00980428b3b2adc2ce4b03902a040257ec013006d2be601581c3037a2b3e26b846094a7023c19d839b004e0e4c1b88360939723cc10481aa916b0cc401e44ef94a622d423341e7939613bc0f349cb939614e229dc0b3080214ea562c563160521361ad884c953b11d423789fc951b055c049841e950f04ac089454f8a9e0e6a536c155019129761b58a6491470d9416f82fa90270c941a8881285d710a40a788a2814f029c56b42cf802a0baa163c2cf058e15d2528c2db062e0ebc1784a3f8672023c2188394868f02241b8835b00b200241a34a3d89ae18b2518c07d0c4a)) (q (ReplayFast.packedGroup 6 0xce01c80328ec70f243bc47618a6a12d238fc935127a1304492419f833e1c7a133c0bf0536099c5b9474d8e822ef2133c26703de29a4330879a8e8713545458b4e8e7b092436a473b896a2812061c21f157a088205dc0c3017620f2399c31b12751b3e03b86ce8e2301dc58346e7895a29ca370c44d0aed0a4614888508d9f007c409446389aa118a354c3f107ee1aa2349c3f70d251a560258ab48d1f158c2b3821884b3083412c42c587ee0b12346c4cb0e8912565758495090d1a0e3b483c50efd17ae1f983f50e75089e2f582268c972cbc3b0462988261de2113c2270d2917ae20083ff0d19160e1fb83f50d1d0df6044821c858b0fd4346419f878e1d82020c19f16b20df41eb8041178a0b142b786e70162235426a84c7035a05ec1fe8a1486fb2d64248873308962b3c2488b59033e1ccc2258577058a06b402085310d7a002c54b837d039a199c0de8461005e15bc2b883bf056a05141e083d307fa17ba162c19f058a2d62244c2a3135d0fe645b877084ef14943a1419f833e010415d82b907f228b4399419f96b21474020848904ee160c0cf449b96ee09ba0cfc5310aa2067a1fcc79309222d6424d83f88b07124424dc4d715310fe65108277091206b45ac8491001620f424d83f90d9d126e2448277037a06645ac800b107a2a5c02081ad0a6212441be82e90d7a18a213bc04105760ae424481ad16b2124400481bb005609dc399849b0c960f042f78a2d07f109de5ac8491091201040d6851d089611842bb84c70ade18a413b83c10bd509de15c82bb09c601cc00480050a6215442488b970b060e9c13b45eb8dc2010424481ad16b21244225857708c2131c31484e30ae215bc018802f057205ec2f584a50d051b8624481ad16b2124422586cf978611820cfc00b152e06f41d3819e8937126c37046b787e62e72314ca210e7217ba309c02f0062051a2f5c629028d12260208b5909222d6c3998b4f055e17ac24482bb057228b2244c4890ec61cf42f785570bf2078416045eb89361c42244c49b07d7132c3ab43d18176030c54342c5892211942348513089a113c2b78b7307790696204859114e9040e26b8a4680832d642488103008206943998af307a2186c342888f0a2e0e8c325894b01ae03ac13f41a596b2010408183d30896101424881a5058a1b9c30d80c107d60e92162c4d7089610142488b470912199c1df41a5880a124431687990e9a1f0436783a50ed501063c98b590c26135c26a85710ade156c26384a502062d6c0d6800b152e1c8c1ed884900821b2c0d286f304c2239a020c4a50e460f6c5ac8bc712ee06b4225851d0e8a1c3436a83ff049201042f582c50d3e00c457f45eb8bd62de437c869f0aa6060436686b7074d21262b8856f0ac60a040c5884891cf0e9c43a43eb839a0fac12188e6979715bc373468588ca11a428986848207040c3c9c49b0f0d1dc60e8823304310fe624d877107f21e4a21ac23308691b8626686e0979301a403883988e67129424d8732978f124422584650a66252c270ca77090e0c1c2704bc3898e17ba5adcb4716b12a060e784e88f83112c299837d0616073c5ad46cf889614cc36783eb070229da309c7c116b1040e5ac844b09222b3c2488b591502112c30982e9073201a42d08093011e239c398832d08ca199c08180fa95030dcc1bb87308f83112c24884608c27124430983928ed72dcc3e0474d800a2f0c24887990a3a1184289850d0a0e2a0239ec74d09361cf23a6c76b07fe126c3a647638ec60f1424d87788ed7126c3b5476389361d8a35bc0b70d6d2f16248879908c2144c2278b9e97871244234406f80d601bc0c74b7196e203ea39ec3f907f61cf2113c4030e75041e083822697830ae40394bbf85620acc0394bbd88160edc2058bbb87462dcc1df44898a660df41d1885288a31224243837f08a12ee610c81c304392a0654083bc8f4b0dcc5b1417b85720f6c2c4817a84cb09943d24b978b122e5a55fc28107b607da0bdc17b1459239e29984870f2a0c1c2744719855a01ca13bc2770a311a162b783b68d071a0c34287188e3b104c38e484780aa103c0a144198b22239a0fbc187108e2afa0d3c1a703ed05ee20c817a976f13243af4b97972e1612297c52f040a14625d6cbb50109091605882448d771aec13f4aa5817e2eb2122c861048a2a92117c22f04312e36289851717192ed605f83d317591a0e20083ff0d052ece26c8b1a97630a7c16b43eb839a0faa5d7c2db05e12d4e26b8b52954b0a8c02a84d904412a8e5518668952b077c490485184762a522a3c4d508162a921eac4ad07aa151c2b1856510a1187e296861e975b10341df4a738a0e14241ea8a728d9f113c0cc8462835306a43674bab805200f24aac4c113b11cd625188ce8e5f258409189868947128c25084a50e5d128e2518734929700ac4aa808f00790c060aa894b06011c5e0b0879a8dcb1b941248716975309243714b9d973a1a5a5d3c405077d2e961d283bc97471a9420986b092ab06640ac833b12a92e861d78ac2973f2dcc1dd42f5875e008c17a4955833225525cec3f308061cfa4c8c4cb0d1d033e1b68991019d2e6e38784a10e292e663f5807117212e5e2c48b710885070e01781c2916322c43b747a394421e2a3cbc7970f462cb43ba44238afe108a5bcc401016628521fecb790d1e) (q (ReplayFast.packedGroup 6 0x18d21dfc5d706c10eee31a89148773098436642658ec61c82131c2bb1361014605e8050801f003c57a425787e20fdc35242278d2617ea083c10700661e02083c1070e8906ae22981aa83fb0e8c2f341c58dce0f520d3c55b0aba0d82027c2af009d042e1e38a0a809f0104085804f0ebe133c3ae410b809e00cc3cf404f809e22b43cc85c2809f042c5da804f00660712027c0330eaa013a085c10b0066069c0e2c7550ebd069e29180330d46289c0198754821700cc153810b107e10444a3410b8216041c5ab86ee821722b431f85e9044e2bb45bf88b10d55041e267875e809f17ac576403380662e14019804f07da042c2a8844b0a3a041c1e082b5034e06ac30a84668217013c02086bd020e042c1e08aa50b05042e2cf8a2715da29e427984c30db1041e35e804f008214f431f86410bd2071455683ef02160f4c5da83bf020e19d20e2c041009e1af455681c5039702141fe41c587de0f4c1df80bf0b05041e05888dc81730ffc1e382ed04c5013e01983ed0775012603585a1171900ce08381c50546135c0e5804f01720ee41e8810f1132113c26b82a30a62154401981fd107a122405b8265057217942c082190092095a1e8c3b9020e07140e5804f017214d42c988990a1a12240fec899089e145428982a309ae00cc41e81fd0262030a1dcc1c5020e072c44c851304c200cc2e0883c838b072c08388d50772013c02086bd03890ee60278a208397109429a84b503960f4408341cb809e1af429a80410e36071639c8aac82172ab43ac86c50d7d013e0838bb5020e102402785510b12122402086bd0772293451340af8b1220742c2404f820e2ed4083810b08d2102405c80af009d042e0208b3f0a7218fc35e83b90bf5013e44c844f0a2a144c15184d7006620f405b810b038900ce02780bd0065043e0e583f8815f10240c080af113220f405e8418815f0a74130810f016e034c51780ae88d30eec212c4d70a6a2c621ddc0410dea0eea20cc29d129e051c087804f10790eee35e83b9155909de1fa86ee820f0eec15a868d0082041c3458277144d041e4cc853909e2149434e81070ded0eee0208b3f0d1a09b62c18a2684c717ec31f88410a6d08960d48224838b1794563821883531554131418b932a247c48940b983160fb40c581a911aa02e205dc513017609b20d4c0b903520a9c0e284d7050211a423384ef0a0e099450741c5854e07140d4c0b9055e062c55f8041010a2cfc1dd86830de228440d443bb8d7a1ce441d40b983160fb40c58419055e0a9c21280410172135c2d240b9877602e423341c589ae0a7c0e282188347144c28681a28b4b199431f85a48ccb1a14348867714221992342c6bd0bf5109615782ad084a106615780410d6e1a34576878c84c72e1c13181f5816626420e2c899089e17920c5c2af0a6a29a440b853514d207d41e0818b0a6a0a9c0e28419089606ac58c8615924215bc5dd44198a6a0f0425a8684831714d40fa871b03ea0f042c88419031615cc3b0844285930b2411541f58a6a29a40fa42638c2a2e1a0fac81703e9089635b8aac83eb07d4150853505022c642b1822483eb1cec2258899008207d435e89e083eb14d45238b188357098c0d541a78a6606840fa8a39034e01c45c6473b8a6a1cec2b18b188e771cec232c2a1050208921e8c4650a260f44136473b8a6a29a4157873b138e2cfc35e80411091271e202818b07a620fc3b0c375138d1096212883e8e770a0429a876107c2010439d4a6989ae2c623b0ca470ec211a2523c57108330a0420c4a11836617b235fc3f1124e1afa1d9c3b30ee9283e26b844f107a013c41a4a0b8166185630a8adf0a6d27861fe8aac87db12a41f649cf87ae2e7a4e3c5911592110a4ccc641124d1bb62b98220839722dc0e5822e88cb12d423246778cee1bb2269c4d30d650126533804911c2161416989988f6f1edc4a149c585762f024d8c2b9020924ae5e487ea923f265448f81d3125514be2a8852e935f2ea438a4259805e0962269c4d30ddd26a60588740933f103c5c7499789921e72294c52909cd1bd658787648d270fcc34946f18de20f1437a49558dde0ffc379463787e218da268c4d10dc5251641e8466928715cc2b88361153a023c20f406f80de2c2249fcb2106c124b657d87748b1b16342a5478989ee282a314c6290f111346268879c8f1f2cf43c7471f8e3e278a492c607172121261fe883a83d307a4507893f109124861db856f08cd162e1b9839a87030e042c5491d889621d42ad8460922b102c1b04907880a291a473ca11152111be48f8317123911b6236846f08e227fa236c9b708da2702447c88f125a24540ec899e911f26c454a899688ff2cec23f8b5e8403264c4ac820113551c7e43d81d90e3d21ee4e7895513bd214649089c50636271a395c37317211c9e168801088ff11fc168471d8e3a1c9c3954849941e250a40fc3c1064a0c7c40f81df1351205e04a88168f331e643bd48138f7a225436447c1894e27823ccc4130f191d9e4848b01120d0ee61f983b88d170fdc34547418efa102c26a87670fce00bc5d287410c6919961fa83f70cc919d61fa83f70ce91b3643d8205840a1b32161c28f058620923c9c77d168a02e605c80c110791dc63b889448eff009c11043bb87ae119c28983ba8ee306ec5d2476b888a119a01cc0271235) (ReplayFast.packedGroup 6 0x26d414a80ed1236006408d81f0860b26d414a80ed1236006408d812b03e3256418280450b6a16ac0f88afc860b010c1a783510686199420f89b883e3010c0f84295937602fc38d863308360a544de42d39756246a14ac6330a6a26ec4da82d3052a2602169c0e512360b2e1928722852b26d42148721136e178448d83250e3907e6573897882eb035c48d40bf808605d44da80bf0cb207e4076821f93ca1c8a0fcc9b7038e26ea05fc9b503f226e416e81750752010c18a80bf00b2256400f835105e217f430086030b5e2bf448d8331114626da0fcc17503e7010c1b8839882eb05d40f989b706e607f420580431112222c2f385090a26145c3d2831316be07e424a41f382ea07f44dd83a9043e26044da831705b62b0c0f989bd070a193a144c31f047909163348978843f05d410f423d8f5a2bf210fc9bb136a0d8c24c80d5137a25e44b88b9314b905d61a780e902ea26020fcc4ed15a107ce06589b7038f0c5c39141758752010c076891b136a01f40ba81c703e3162c4f241c780fa05d400c80370b5217fc5d782f1136e0b64065417580320c541968037136e16a42ff8bae821303944c0409d813a035c4b8409181c225c2021c0750112023c4ac891b0026010c01b89e50122270404a89ad011e246c0448959008622740098075006e0c54351406786a226d2021c5a90b66169c182808f1236024c4c0808912b202544d680690086259c0918941105a1c444c981fb135607c40cd828910c604244bc40438b5216cc04889c1011e246c04489590026024c4c08095135a01d403381c700860b2c0ba41c78236047c3cd897882fb2b5c4bc41758e22264c0fd823d1355043600080d912e1024608689bb012226f403389508123024c4c0814f01122564047891b06de02544d68229021a26ec4da8a590b5607944df833702ea279432f8b5f0bae26e404881fb152d05d657e891a821b26d404a89ad0452023c48d808912b2004c049898100ea0c9457c85a7021a26f41b7814f0b8d043603a8095011e02244ac8093130226d448d8013064a2be432f85a90b6626b4034810d12f2047c3888043135607ec0f9410d8b5216cc2d38095135a08a4047891b01122564049898100ea04342e3814d12e2029c547811b0e220a4c4d5410d80ce01a41b68369136e26e41a2810514cd02ae40488070ae9022e54b800b074d0196032864680db097429e88dd139a091432340658bf21c9202ec50d09ae11842a9805d00ca06e42f240658a221434282850f0e75017628680830abe014426b806500ba087a032c55f0aba135c032806d043a137c40d406580ca01b6440824b0ba216fc3f881c680cb01b42af855d00a20d3c26b821d10361b4c1a0824b0ba616e403285cb0b3a16fc1b6801f045a18c42de82d30455014628e82a300aa0144045884701562da45218425154e01b40fc85468157022c43082a3108e028402880ab14762a6c3f582b1023102ae0868559011621841518847014214740ba86bb0c3a295c14a8b17015505d604588610546211c0508b1d107a2262086c507113205d404588610546211c050861d021a2c5c08c410d81162184151884701421aec370853f02ea141c041850b0a12014428e81ed021a1b9c1f485930a5e12d20bac0511476051611a87ea8117267c0be81750302014402a840f0546147400686e1089a187444c841f06e2092c0a283e70116060415c8592828b154c0a280e70455022e2568b0880a305fc02882a3108e1454125861d06e2015420784d707722c6c39e808a877301440dd81b90a2a18741b8851d07720e343a2824f855a093a3a2c2a3108e2dbc51d43b98c3a0a8c4238b2510c202841b884b50e7a28ec3a2886707722bc23a2c553162e2a2239ec161049d014615184d702fe218442380a100a2251228ac17f0a2909160d685f904891cee28e84670ab61462120c47d048222a239cc4b70e691c8618b8a5d0c1218641e7470d907a15da0c1c18300e51bde0df86df10f9184e30981bc8dbf06d40d986de8de32d1401946e783da04122abc557143e289a36cc3c116691b360d687428aab14ac2aa446388c600ca35fc4e313891aee0dd81b900210ade1b2886e831b0adc0c646b5836a06cc35a46af8e1e1aac0b687908773154c1dc46a5926a24e41f288fe8d0b1a1418c8327120916462c886358a3a18d210ac02f114a25dc10a842e8d4711ec44a40018be2180c1b5800089f30d5c27c42498d960924382420f841e094a0f4c7a503d11a4639e870c8d0b262419089028c37207c30d831712511a0e03888108ccb01a43ed463589aa28ca30dc91f13391636296858c8c2b0dbc1b689fa82932d240a445eb8f7a22542c244eb86ee13aa2e0c56511751696272841b0f1e1e222d0c9b706d626f22c0c0411451155625385488a8f1fac51d44f189e20e9430d41ab83de06aa29bc4f1081a02fc3b845158dc21f4c28a45298a521b22292c5730426206a28ac773002206ec5a7405389ae001c0dd8053106913c626b844f0372119a1d2c5130e8e0e92277c51b0aa2161c52144cf880a0f4c1d283b68987130c227857689871b845b9854688d32db423044538056038435d4425881e135439b43e7881e0f9a20cc253094612dc4d04411836a2c9a1ffc93f07250fe623c89da87e3158c2b882d687ab0fdc3574051854205fc02843d1805e))))) (q (q (q (ReplayFast.packedGroup 6 0x16c4b8809f136a01144dd80d712360c9404e4059800226dc1b98059061600044db8045003e0074171885317010166021801f003a0e2c02c89590b5a177402d8971084e03544c08a9f161a25e202dc001136e007c444888b0102003405180a5014225e402d80bd017e2a8c1a140bf86e611da05ec081001a000452489b680b70294051800d000226dc4da80451376222444583150646016a040c9b5008a26ec0218081062a0c941694081818e00044db8045003e0074444888b010202f448d8029018a10141db85090a2e246205ec045006a0402040c08112f201144dd801d084e19a42e78a610bea16b41e583a9052a027600f8afd10022562040c499008a031c00089b70086040401488b480c3006457c4001936a01144dd801f003a109c18b8061075210141db80a5010225c41e586170be20004334817d1379020600e8061008a0ea44da89bb062e007c213804301aa2c344c0897901ae246c00c807d006e16a42d685ff0bba2ebc54f834f03e101860308045137626d418b801d07161c8a030c043003e01644ac82f9003a109c040897100c2168421b8981043e2dec54f4081808a26ec4da8317003e035c48d8afd0b4e180c52e89bd014e02fa030c01f008a26ec4da8317003a109c3e4860914c2186433483cf12f2041c05089d080b726fc1b98a5e808b007421889bd008a26e41f28979003e1c5a022c05b008a175a02dc9b5003a10fc4c08431137a03b448d807d136e0c6c00c8037021a169a022c3db003900b653589b6803f26d400f8959026626040958979029604e400e811b084e010c444888b005a246c00c807d02e2176c2d58037062a0c944f289bb06e60e5c1af8438805b007c4ac812b12f204e400e8043005a0dcc19883971112222c022402d803e2564095897902720074444888b136e00b4022c35b06be26e421783e5137900b64da82db01da26ec00f8959026626040958979029604e4016811b003a010c444888b00b60114108820d113610bc4c989ab137a00940c98a5d0c0a02742cb4045884e010c444888b135a02040b885db10ba29744de821506ea0e5c19d8b38803f26d400f807700f2042448d401f803a01844dd80bd12e203b400f811b084e010c48d843f13022a4c2ed85d90b5616cc57e8ae1008a27944df834f06e6190a05ec13b00c301844b880bd02ea02fe4bc801d084e0c9457e85ad0bba2a7c06a8980817b01844b8811b017a26dc18b80bf069e0d4415489b8817f007c0728174817b049c4c0806112e2027c00f811b003a109c0218889111602fc1a780450b6e17740b8814f137a0dfc13c827d177e02f41e182d11556081205fc1271302007c08d801d084e010c07480450b6e17740b8814f137a0dfc1a28b6f0f9a278a030c01d078207dc00f811b017e18242db8061008a26dc1a780e986a20d144dc40bf823600742138a610bba19a45498979024e2602030c2db062e007c2138a5d05fe0bec45189bd08d6018c1b689b9086e27044c087c503f61fdc4d681ff159626aa00ec889111603a418a89b5023e007408d80bf069e0d6c4ac801f01ca246c19d833101ae26fc4db897105b6018402285b50b6221742cc800110e619a44de89c112f204b4210857f09f101860748315003a046c05f834f023e0d6c4ac89b5003e039448d8331136e03b44dd80d712e2018403c8a65130218240938a610489039657e8077101d02fe0f9811e803b047c021801d06b6016200ec01d1236010c05f80e5130203a407689bb067626fc08f8371073228843c586270bc61534283857702ae075c3bc816d0d39075e24b86ae82af1c2c24b8708803b03a44ac811f06e200740748315023e0dc405f804307320d3c3f181fb08b5007618a895915fa16a42d9804313260e641a787e3003a07ec10089ad0fde1f6208fc157023e04ee06c89ba823f26d40ab80d712360064074831503ae047c4ac813b15f20d0c09989808277055c4dc813b02ce057c4de81c187ca25e209dc5a7023e256405f81570382075c021815701ae0f04074833f06e601cc111811f12b2220c09d891b137226d4444888b023604cc09c812b130215d44bc807d05d6052c41b89bd084627020e0c09f1001047e0eb89bf02ae035c1e080e9067e246c4da89b905ba0c54367807706a21f8c17981fb08aa115c4c9803101aa07044c089ab023e07fc2608979135a27040af823702a1075e0ab80d7123626e40748315065e26dc0eb823d12b1075e4dc80e9065e26dc1b289b50086055c06b891b00320c540eb811b026604ac4c0897900fa2be4175814b0b4e26f42e3837502ce088c03941d7805a02fc4058157937226d4074831512e2075c197833b136e246c00c823d11462564304860b14c216bc3348af912f226040ab843283af25c44dc8305137607e4014803103ad0c16074831501da0cb448d89b7047a228c4ac86090afa075c530830511e507e64b889b903f203a418a8331136e228c3048a6101ca24344c041f992e226e40748315017e246c18983430b4e17c433481f88687246c57e857d03ae23cc4ac4313936a0064074831502361b3c4ac8133025626044bc8aa315f10c160958244852b039448d421f96aa25e20f8c05912b103a614a81f101d226020f8c1f1052a03b405f8b810196087a0f8c295008603b448d807d060a25e40f88441109a26f41f289b883e3) (ReplayFast.packedGroup 6 0x1ae4178834f06a22564595811b02520114328402d80460cb400d40238e46008c4da8021123600744c08043064a065c4dd402386e6006a010c01d130203cc00e898100c626ec4da801b0662010c0f58993005a00044b38099000626e416e8023003a260401c85970b92008201cc00313720b741a8800112ce0ebc011803903620bda01cc00112ce00744c085fd0be2008653680c8803700744c0801b01b600744c0801b136e246c010831f01ba26ea010c00112ce00540108003137226dc16f801d13022224445823d11462acc4ac860b025216bc4bc86c7013601fc2cb89ad035e04dc4c9802f0421008600e89810036000c4dc89b705be00044b3804301b6246c06e801513760a2418f895911462acc30485ff136a186452883af069e0f3459581068037006c4b889b7004226f400e89810002259c07989bb017e26d2010c9b7000626e416f836512e200e4181846b0f5226dc00189b905be0d944b88039060601642e4844911460c5400d800112ce026402189c113c611cc25c81eb132600842cb819500b607244bc405b800626e4000896701320b7c010859703220a4c2f2405992e200040668966807300044b3860914c2033200dc00112ce25c404c8003137226dc1b2801d130226d44f2801b01a9007e21b8394803b00e40a78003137200044b389b50046007c02c801d062a0ce4196891b136e01f401b85ab056d007600f89b50072000c4dc800112ce00744ac807906a22aa444f85b0803b016400f8039029e000c4dc800112ce017c4db801d056e019c2cc805a80bf017c030805880cf007c01c814f000626e400e82b710ba228a030c0431112222c0658009001a0dcc030889106ba10f42b3812f022e061402b406186be2534422405f800626e40e0803880b7279407080a080b3007c00189b9136a00e41b3814f1376016448d805f0e460c5c4db85e1137626d400189b9000200e41f2897900be0d9c0a7801f00b2246c02d8b0d151e1c8c19189bf053a05ac560882680bf000c4dc89b500720d9c0a7801f00b2246c0008967075e0b7418a8331158626da00fc05f0002259c4da8023000626e40308971003e246c03389b713ca0292033c22300860dcc40a401f800626e44da82dd007200044b3801f062a0cc419c89b7174226ea00fc06112e201dc4d68223136a00044b3801f013625e40af8151136e1c8c18b8090803f01844b88043003e26ac1168066803f01844b88077135a088c4da80390002259c0b28151136e020400f809181c226ea040c00112ce046c091860f12b101de021822900cf13b44e04061800626e44da800112ce00e431280611236019c4ac80270002259c04c800313720d9c18a8331003626da030ca610b5a16642ed805f044600044b389b5004600e40a78043006a00dc4f2831506e60e6c2138173057e091c3f589ac80b700040b580fc80b30c9403e88e500c100e64de804300721f344e04045813625e201cc9bd02d2010c1ba8887000626e426089aa805b009c4ac401d80f201f401c89588007000c4a9802d12b200744c0800112ce048c4da8023000602741a7805b12362794072402d86b600744c0809d000500760018043003a25641b8835b013d007600180f3003a0c542eb89e4803b00040018967003a25e409080f3123626d401180e5069e028a00ec0030002259c06e897101320dec4de8155151a088c01685a1156201dc00e402d92a6000a00dc0d10b9e182c3e44003800622044ac4003937600044b38043007e006c001898100f2048c02289bd005a25e40b1841f136a0ebc02c8971016a109c2624059814e0244547829d104e2f22016c003130201144de89bb00b2059c01685c50101000e0018341017a03561b189bc800729ac4da89b71376000c06d89710002259c05f80c98bbe26f2001c9bb062a0cec4da89bf0006018e06d8970800726dc16d800112ce0ebc0b5801b0086026405f89bd02ba03545328acd00c611b40648003070617242e7825f135617fc2fa819305ea124c1e640d5875e006c30286090bfe186417883cb07f60d4c21640bf94da298c52e4045868202f40008967137601e40a78123085205c42ed89b510ba297402240bd923601dc4dc89bb1236010c1b880bd073200044b3801500862224445834f06b60d5c1ac8959136a0c94072811b024604844c08979058e2b9205ec9bb123602f41c582cb136902f648d89bb0002259c00a89b5064a00dc2d3860314ba0d144db40a58f5a00da051c00112ce25e4090891b00ee010c4da82cf13760dc404fc43f073102465868917151d019e00089670c4a17242d980671551016e1ad805b12b216d42d980790b3202444bc82e1013d02463348090813f027c0b18950814318944b8409f8002259c02189bd0b42053c2dd80c9044625c40af841e813b0dc4021809d12360ce41cb409d8002259c03e809d0b5a177404f811b02460d1c4ac409f86e2010c1cc8427086205c40a789bc813b01f40008967002a0dc40218037062a0e5a040c00112ce047404d89bb0ca226d202dc00112ce0d3c1ad8aa912b100b6021841f005a08d44d6402d8086107c12189c1005a052c1b6833480b305ac00083c101f9011617089b6803f29740ce8650803b03cc48d4001800226dc022801f003a2224445837300b2016c20283b70a12145c1d1891916c62d7c18a834280b7)) (q (ReplayFast.packedGroup 6 0xa840538591050221aa09ac05d01fe014402085570237133435940ff824e18fc2f48033035a1fcc37c405d8096049c31f85e9023600cc0d680fe8087101c02e8042823713542258b0b0096049c31f85e901ff1fcc24d404b8896049c31f85e90de206b402580ff04de02c43a081270c7e17a40d687f30082134c08d40ff824e18fc2f4844b0de206b428e853303720e9407f855d0b9a146207fc44b0de206e402581ad024e18fc2f483a501fe0174093863f0bd21fcc33a8b830205012e29b804a81ff112c28e853301fe1462025c073081a049c31f85e908961bc40d68135152e002c07f8b1d00222b5420684d5152e1f9c025844b0aee147450c850f08fe2ccc1bb86db073504d600e81270c7e17a422586f1035a1fcc26982770bdd03fe28b825b0e9501ce22581270c7e17a402082e901fe18b4263807311aa1bc40d687f3023719d42ab407381fe18b42b8844b147a1bc403984a90a660984138891d14de121c46a818d144503fe51e80ff08961bc4039811b0243154c130808b10e9046e093863f0bd206b414087f30dd103fe254844b159e03fc00e82bf08961bc425482e9024e18fc2f481ad04de010435e82530aae18dc1ed89e914260ec412440ff824e18fc2f4844b0de206b413780b1179618b206dc8d1024d020e0dd80830065011631b87f304de02c40c0804510c22552022c26909e601143f986eb0fe6019435940a7830e0a840d28141154e184a039c44b0a6612a41f6846100e60abc0538a77041e0cc42be40a7889612a423080db00e60abc1f68acf0ac6155402082e9039a26bc10781bd13aa00bc4ad80ff014e276207fc3510eb501ce1f6844b09522b3c07f872908c2158c2aa80db00820ba408d81cf129604d418383450906048413d82ad00e6199c0c480f8826b073c25487e10e6104864d7820f10f5046e254844b0a66138207fc44b095214cc15a80ff04f6138207fc44b095211841f68533159e0a9c06d8571041e098453782b10566158c2aa804105d209fc0e680ff0e2e28b404240ff935e1af44b481bd01fe0f5c1ed8637010a291434040db895204d4090811b06ee112c3ca8acf01b610d432d89dd055e26ba09ac121090612a42258331159e15f43f787dc824312a4174844b0a66121c3988345159e0684446411b8236112c37884a905d21e5456789f5086a25dc0d0896312c22a5c1a58b4b1401046e254832d003a281206dc5330f2a2a0424240bf93ea1ccc4fe409b895e02d4258407980d201ac0bc406780662c7429086f0803f023c0138961007a07ac01489a713ea25b400f8a0912ae27f41b581350b6a176c0338a0501c203cc4ba896f130e1cbc04c8079128220b40b78ab113ba07ec15f822304a1019e16d83af062e02fc561897501b6261a00fc03d0012007c3d889fc803f009c01e80050052019c00f89f5119e071c50280f3147e10c4118813d16d6058c08c406792da258408d872f02420574089897e803f00f40048375003e0c2c4fe401f807a001400f8ad712fd007e0138961007a001c4fa802912da007c4c3837503d6026c0338a0501c228fc4ba834f0c75019e1e083af062e153c3d980670d11007e079801f140a2ef4594413590ba166452e8a0501c229b44ba4133847623ac581412f968a12ba096c52d0a85049e020801d0a79048e1ee8a82823f14d400a411d85561c6208bcad904410436518882882131fac1be40fd8ffa1ffc2ba40e58332070a06bc06915b502ce0da80d6807321442378325063e270a00ec0e5016603f401c80410212042c208819f0aae06b400e817a821302cc01c804102122bb4085c4c90f0104263c28769099211641d78b04816703f437a8109007201043b2869f0166042c582410982121bd407e810b87161a32084c6f5021200e40208a270aae2cfc0d683ec82131bd407e8589071600cc0d685510812122435e8039020701042ab40fd81ca2882016c40b03fa1d0426a80c10059039607280b10072010407e84c9160903f63c080390782010405d81ad0aae1334346874d0da9039601c80410db2041c0d6868d0aad035e0d986d08073039406b803881cb0fd41f9873f0dea0e2c07240398eee039434983f70d360fd401c868a81cb039412b40e9904a1bf2072c63701af0fbc51b40d588f61ec436440d195361f72066c1d3122103263f986fc817b0a0c11540bb971600ca03bc68500ed02d61ef8a82814f0ba415440a18a0e0282052c51f120d007e049801e814713fc55b855b0abe15742ac8aa70c2608340b08736814314040d1409f8fe613ec0d684450de1027631b810b0ed902463ea808191c60c6c46d4077931e262c18d890880cf0d3c083406386fe0e02030c46d1419017e36f886880b710045054059817615da022c0410a71010e28e810280731d0426a840b07a603040fe874d005b1f9c02b8b1f0775008e49e81d913bd00864a4893c803712ec2c040158f02006c00a81b50692079a00ec407020d006e02080158dc626bc0df86df083200542688b9b0c5e0f5446a839c802b1e743718715036e17dc392400380d208dc1d64001936a008c18a80211236006c00e89811112222c1b9832f137e078c4c980010b522bf41a189590afa04d409b8259027e220a000c00112ce00b44dd83af0042246c00189b905ba006c0118015062a0cbc4df81e3132600744c080430bfe) (q (ReplayFast.packedGroup 6 0x2b4c001856b0a0213f42b685610a3e15a4031809196a220c44e880e7091e045c0cd8a3b06ee02241cc87cd10b5018e00680630fda000c3fd8275010307643fc4063801a00d419b827306aa208a02fc035062a003428e851b0f961f1c3ea82db066e12bc3e8846b00be09cc3d5405f8a3a2b4c0df80030ada147c2b4835505fe1e9c304883113a2298408b866902561eba01ac72316ce024428e8373001e0c2a006c8c10006147428d88ab0f86003446784b7095e0cbc23588c3006a07640004035800622ac03f8241172a234a006c00303ca22aa001c09b00c6147428d84b70006043406840038006018c391851d0a36003425982090faa023401e88db00120c3c471831711de03dc467400d819e000c031851d0a362cdc00684a30fa900360468956800700d4031809506e60e5c031803516ce0dcc59d80950a0213f400682550fde000a006c51d006a018c065800f16ce146c2eb851f0e4604e409b83e1094621f42b58569077e021c4538193087e216403e843111ea053c4748367002e0b64004800d06e602542b685610c3a0314055808100be1f3a040c8a70a3e01b446780e3105202642cd8ab90fbe088c27488f8806b018c3918b67006a0404040413986520c9446d413791b20c9c47740178032005c43640918122040608088d70f95040618c83210f8d033e0318b668137018c28e851b0945018e16681370502213c080827b1032053403183150a3a026c235847d0902234c06788c28203018c19d82cd0272018c28e850109fa146c04a833715d213b40804139850204de09b82330fd504de3f5823709fa1404031851d0a362ba2096c51d0a36147c0da811f8c961e0a031c09500c502fe2458b1480c71f3c08680630a3a146c58a8b3706ee1f3c02f83150ad615b42b085690082233c09680f701ea02fa02fc281049e017a086c281119d018e18a856b0ada15842b48063003a010446788ef01ea0ccc05fc0ef01c621643ea810d0155018e0a2811f0a3a13f428d830700c602fa08fc145012a047c1268718823f147428084fd0a361fbc3038255023e000c58a40bf962a02fa096c01d008223ba090c3e9009d017e28e851b037e017a08fc51d0a361bda05fc51b09ca13dc47c40af8a362c52056c3d9025901e6209842a80b312d402c406d808201b409c81270c8e17e403c82af0e0a01b453e876c80db1a7c03680ad00a200cc0d681270c7e17a403c8637056a0272036c2af00f202b415a80af017e01043b7870f0dfe01b43c840bf89920172036c3c500d90176093805d0c7d02be093863f0c6e1d542fd40ad80f218dc093863f0bf61b54093863f0bd201e404286c50235027609885fa80f3048403c840902f501e6090809d0546007415d80410aa210242c484890a6a14c43918181015a12dc05f859500f20ae427186bf02f2238413080ef01d607a203cc2bb056a01e44a68071082e02ba05fc40903021624391853111de03bc07b88e10faa236c35f831b0bd6238a056c3150a62047c15a85890812060415d8315054601e405686bf0bd6009c05f411f8aa210242c48489096d027615a82af013a047c09383f3025f0194382411f87e61b2a04ec11f025e049c31f85e9008200cc0d6809c825f049c31f812f0d6613342fd412f823e135452681270c7e17a43f981ad0bf618f45a183a10ed613ea08fc2af023d04860908589055e04bc2a881370c6a0ad4152413b808204e600e805a826f04bc08381ad0d6e1af4081409d813a155a09ac63f024d04be00e812e82631fcc5c1412f856a14c409386410c7e0aec02085350242135c025812f071612d43b982270b12179429a84b5070e2c44098895113a612f450d41318b0a0ae4273412f8d6e06a42cf4121824e18fc13187550d6e17ea084c8c50cf9041629a8033025e248a07fc3e3078a2d0a056c143149e051a04ec7f309a5022e07b845280bb18dc2fd4049808212743d04045863e1c8a017c5330a3a112c022855304c2146401781fb0092022c26a844b08ce011401781fb0242012602282a70a3a14d402e84d5013a0ad4024409d824e18fc2f4844b0de206b413780b10e820176022844b0de206b401781fb00822eb402e80738b06155a02ec1fb0d7900be02285530a3a112c29982610a3201740178057815a0e92017c44b00ba1bc40d681270c7e17a4017826f01621b6a017c02f008a112c37881ad0082072c04e402f808a0ad403980450aa61474225853304c2146402e86f109aa00ba024c663176a164a017c40b0746154c29987e7005e06f40e68049175a015a045c08b0065027635e855680bb1b54025c045009601cc02e809d05660ac408240ad837206aa04ec051024e010415a87230106027420985c2813b027434c40838d4214ec3b4405d80ba00cc105804500e60a6c0258041044a0a4c45f839280bb14cc225804504c214742a98083006606e403984d70a320a6c02581270c7e184429a82a7056a0a5c33080ad14461c9c02e806b0d0607ac10e81310cae164c39180ff04e228ac3ae83b305da1dd207fc43911cd017614d82b1054e04245df404b8782112c03981270c7e17a402586f1035a09bc39180b107922e9c3bd404b80e61bd2022c0ff09aa112c093863f0bd2011458587f2808b03fc02e80510d6606cc02e80ff009604d4093863f0bd209bc0588637081e014426a851d008a) (ReplayFast.packedGroup 6 0xfe0018518805b19fc2938678802b0f5c5c480c111aa00b401f838d070a2c8c3a8861f023a005201fc09100fa0f5c0fe840b09b21f9c026803f177a23545c483b704ce00b406080b1070a0e2c1ad809701020a0415785a4812f0f5c05a861f015a159c32e809701ca043a04bc2850c66139428b8513139604cc38f409180fa0f5c0fe840b09b21f9c026803f1712099c46a802d01620e141c5811d16c202064cb86a70212167c329871514f2175409280e880fb0f5c0fe8b8904ce235401680b1024e18fc32085e9071603a4085880c805b1d34016407b877e0dcc47d4063968617ea01dc0850eb100d61778722804b010405d8a7f0ef9005e00183ef146a0ff2006c793020d000e006803501d60094001803b001a15ac28e856d0ac2146c2b4833b06622cdc58a8016804b147428d8b6709460094031800c802f0d5405540038a3a146c00184b70006005c006833d01be2322001c017000601f445c88ef00f6005c03e88ef0076003428e850109fa146c4a58aee80fb038400640178a3a146c00b807d0102128c477408196ce01f6006833b002e146c477851d162a00ec00188b911de003428084fd090e252c03dc1e110ed005e040801700762cdc006851d0a3603dc58a88ce8053023c218821a802f005c00684fd0a060ccc3de80f701da00a4188827e8053005c01d800d09fa11444a58027012d005e00b803b0006003407b80f1012223c445c882311da215404c822906de2aba00bc03b0052003428e851b002e0ce4198807b11dd005e00b8029801a023c19d824b001a000c2b5851d0ada15a4013803d044200a404b80f701e2024443b87e900fa215204bc569000615b4110800d0ad614742b088c910d203f43f280f3109e01f60a3866c80f72cdc58a403b801a01f419d803b001a00d4031c5690ada03ac07b856b0ac2018c055403b801a00d404d807d00f603c407b85610ad6110c4a5803b0a36147c24883310f46025a03dc00d0ad215b404d851d037e00ac415800300f6045a04dc035001a03dc04d8355015e01f4006833b11dd02be01d8035092202bc05f8271012d02fe1aa809a815f01f4198800c812f224c477850109fa146c46f848b012d024600680f70121026e03e800d067600d400680030ad615b42b0856901d61fd43fd81e1015501f600680030ada15a404d877f00f9026e5b2800c80fb0034013800d006a03ac07b803b00fa026c057835510ed02be01d851d0a361b7a04dc0030fea1fec10181da80fb146c36b403b806a0034078807d0136003401d87cc81371c8c252809b06aa00d400680030a3a146c07b88b911de12cc5b2847d10ee074c449409b806a00342b5851d0ada158428d856901361c8c07b80eb10060f1c05784b7015502be28e851f093e1dba04dc041006a026c006856b0ada15842b4833b01550246075880280fb024401a800d00fa026c19d8339015e010403140af8ad614742b685610a36147c2b488030156128408f409b81d6003203ec07d012300d4006856b0ac203dc221407d801a017e0478206806b003428e850109fa146c012833b0662233c05f800d004a0cec46780031156252c0f08868804b147428d8738802f146c28e8734801b000c0068017004a1efc0f087b4804b005c0068003004a078c432402583ca005e0488017066e1f5400680030135005e048800d09fa158428d801706ee0dd41c48585004a00743c7812d10f100960068024802f003400b8025806a21da00bc0af001a000c00b8025000621940ec885e804b077c0ea8884802f003404880af004a031c00b831500be09c406880e30b4e180c427807d118623044108a5d06da232c06788d281c7000c57c884b03be210a068c09311d5017e11f8315000615b42b4821901a2169c02f831515f2000c28e851b03be212c0ad86df02420052068c60301a20c54438886d05b6297417e887906da033c43f40d18c060c5400181df11662b3445740c7815e02440068003018d00960578091001a000c01280c7865e026a012c091067e11ac01240af801a1ed400187bf015e074c3dc40af84e21f0a048c00d0006147428d8091096e026e45e81df10f9024628e851b096e1f52040c33716cd017e0018b5d10c900d600187d103be22e2012c51d0a3612ba00bc0170f8e00943da400d801a09c40068273010202c402f8491006a140427e80910916121c1968b708103017c28e851b162a017c2488035001a000c2b5850109fa158428d851f01360cb405784870102039c06380d11171031e006803500be026c19680af0102039c28084fd0922121c2b585610a36147c06387d101a3033c22187a2819f090c0b48a2d0c91031e0f2805e8103000c3d380810ff502be001851d16a21e9c0f287fa8137124428084fd04e2122a048c09100bd025e23887a081231474057405f806a15ac2b685610ad2017c19787d5012202ac00188bd0a3a2d440ec8896812300d402f832f065a018e1aa88ee80bf00d418a800d0ad615b42b0856900be018c19f80ef015602440718828812328c407a885880c700d418a851d0a360cdc2578063018e11ac28e81bf001a000c2b68569012203ec0678199177208e404b81dd0602026a067c0c701f6024c28084fd0e5a123a04dc8ed06aa2012048c51d15a606fc001856b0a0213f42b685610a3e15a404840638a36147400684af037e)))) (q (q (ReplayFast.packedGroup 6 0x32200bc523024e18f4512800b0752000c055806d00822edc006801d174606b446680390059002e01d8017003a002a00bc011024e18fc001863700c602ac2fd8b8700a617a437987f3035a00bc008801b0155002e05580030022049c31f800b0082016c2f48637002e19ec3f986c5035a19c4029802f0037041441e828101a6028200bc9910bf5002e00e803b004a000c093863f0bd218dc055801700da000c09386450c4618fc31b80ab00c6006c00583a10a461bc422280790b46097437e402580da000c0558041007600940d680330de22c7441e403b854e0042012c1270c7e17a406487f315ee1c0200dc48d0bf5005e0288033035a027200ac6730cd62d0433740118a6a01b400180ab0b26004400b801b004a005406d402589ae00cc0d681270c7e231c2fd83ef00fa19da00dc4d70a6a164c093863f0bd219040288033035a0174172880d0191005e00881270c7e17a40368003015600ec00b84cb0dd61c0c012805100361c1201dc011024e18fc2f48003015601b400b803b00a2010e01981ad026100ee03680ab0006004400b81270c8e17e431f85f30bd2006c05c82c300da02ac0018011002e030200dc06d0156000c00880170a6a0ea4021801b16ea285c37e40178a6a164c093863d144a2edc02580390752005c01d80438f2e1ac201dc1270c7a2894020803b0c421e642bd403b965a2d0435640178996026c1f5875d16821d3a008c0030022005c01d80ff168614ec00d811b010a1334338403b802e02b435e401781560104008800315da005c093863d0c7e17a429180430c6e0fbc1de839f07fa027c01d4043815601040088aed002e00cc0d681270c7e17a456a4017800602b431b40118006049c31f806d0156123400885fb002b023431b4011891a049c31f87530bf5000e021838b008602ac00a8b1d0006013c055804309aa14d401784b500da139400e801500b2005c24680410016118c28680a9155a094c37289eb07e624b2001c535008201b40558017009e00bc0938043096a1b8432385f90c7e17a426a84071676139400a8b4f002206b40cc826f0162000c12986e513ce26cc4f5847505821c4a00ac04f008602ac29a8057001a00543a0802f0062002c25a870c80af01b400b804f026a12343588b310ee9013e0218017015601b4028808d003a020a021c0ab006606b400b806d0eba132c1fa8102802f0104291804f002e010c35e826c8087010c20380ab09aa005c0278a9707a21f9a021c0ab0a6a1d0c1c58106802f013c02088ad0c7e17a405584d7002e010c01981ad00ca154c04c80a507de01cc02b8aec80e701045c38aec80cb02ac00b8043006606b40278041115a18fc2f48131006606b40394017802e019437c801b808222b431f85f304ba006a060c0c317050196055804f002e010445686470bf218fc2f985e90a46289c03280b90806030437780c3811a1bca060c02505861c1205cc67b004a1a5a032c5230082289c456863f0be62cc433d8b13051e160453d83ab097e0a2a00bc0ab002e013c09d869e80af07d4137404f8156013c03280c10e46015c00b804b0d1a0104456863d144a02e4135875680af02ac01981ad008217b4456863f0bd2148c0988277144d012e02b804a8183013c34680ab009e00cc0d6804100ca17b41c8838909e200745df895515b90196032804f871602ac028805909aa102402088ad0186030404c80c7025e133402740c780a21b52061c041015614d436685ec8183046c02786f280cb02ac02088ad0c8200cc35e81ad0bda019449386c280cb1af402088ad0c82148c513892700ca09dc1538702815b023405540a3915a1a1c31f401b80360a32036c06d0182028c0568bb5176e1e42060c0a3015a2edc3c880a3055e049c31f858905760ad406080c300e20ddc20b82d481870e3c4e240c1976e1d5416285fa814701b4060800d035a028c093863f0bd20ad409887f30cea17ea060c0ad00da0ad403381ad00da049c31f85e9176a0322056c1270c7e17a403680ab011a00cc0d682b50262049c320880c81572edc3c040a3811a01b2012c7f3035a009202cc535002a0162046c0150a6a00bc25a84c2804b00940194055804e15cc05d80c3011a0de2027c3f301b501262ac84650542013c0bf80a300aa14342ad82c9004e02d42338281009221aa051c55d0ab6154c0618aa70285013e2ae82a102fe013c2ac8464809f08340518142809306b402781b50f3900e63c080178eca00e405582a70376015c06084cf056a015c0608159074a005c520845f0159005e3cc841b09ca1c8c26b829b0aa612d4024859308d228745a987d7002e272427b826507d6136c41c40ab80ae030401c81ad074a154c00a81c509e20a9c15a859316a6005c4e783d714b602c43468a1480730a9c26b86dd00ae03041d2829b02b2031c11080390156273c01340ab9216273c25a403984c2154c29681c50e4602ac013865f1216151401c40c789ae031c0f687ea818f0a6c158822e8183135c14d8261037207bc55082a7021d015e130855300ae21d205fc9f313de0f944bd40398072223c0c5861b103e0c5c06640bb8ade1bb202cc02f00b1029e00a80588007000c05340af8006295a055c003088d02a600181a48137000c5b5409980060a6204bc0031485024600180a88103000c326407d80060612026c0030ae9) (q (ReplayFast.packedGroup 6 0x1c03c800180020764053865f001e032c01040198012001c03c800300aa0e4c06b8a9d013601a2004c0070012006400f4009800e01e40044027875200d431b803e80130014047806f000e03b40288781008203843b2802703d600d400481b31345002e0058048804b01c4542829104fd00264b9896b12ba20bc4c14005800a0024012800700f2035c0018393016e029c32f81d1089e119a012c009000e01e4014400d8076077c4eb400b9262077c4ea4009800e010403880e101420024130808504fe15e40ac4005800e01e40388005001a038401e80a1004a002c046400d800e01e459d800700f2000c006845f00aa08ac0388393153a035c52588a90122002413082e7005a08ac03880af022600ba004c00700f22a7406b8068800b00340038079001200ac06b8a9d0006117c0028069005b001c02083a7010900360038079001e01c400680298962000a012cb7d11522b4200dc0290036022a00fc0d7072603cc01380ed003d00864eb803b13a9007e4a18ab4803301e4003401380ee001e00380b900ba004c0df805f016600444cd4013812a001c01984e5003e001c1c2801f016202940108001004a006400989de804b0dcc00fc01f046a01f200fc021000e00cc038805b005a0cbc012801f0f0d00b600380710676016a012c0070066025432a4007814a029c003402381020312010c023004202a405887ba8043008c012807100b2159c2b1805b014a0084021402580e2016c05288b7010e018c003402380e2029402c805b0ac6159c01288b700c6008c0034025843a008e05480b10df5008602e8006803f0004011802108ea29c2009c3930066027c00984750f0d0066003803300261e1c0088033012a2f2427580190002018423a833b0045006645b88a900e21a3c02c4013800e00cc04a89d7008e2f2445089fb09d627fc30a8229003227dc426841f12be01d4047809312662614009814f003d006604c8095008e27ec019802d179213ac4ff82290c2a0cec012893313da01fc00c84150e9100ce031807a805b2f2404a84eb0c4227fa012c36711420cec49989ed00fe0d444af80890032053c0a9898512fa04a403340198032007e2e385a7006d001e1c98039009617840038027038e00cc4fa89d5011e092c1cd801106e202ec40d40078072012c4f68025003e19740038bbd005900e601c804b16760112016c02d0ec900e6025806d00b2158c2b280390089012e05e806d00f6016403185630aca294c01c804a817b025405e841b140502f604a8629017a025427240bd940e137404a878c808b011449982cb13d901160e38045126102e6038805a816f1354258402d876a1dea001c02d00050046008869080df004403740b580221aba058c0110d0502b62778002815714a400140a980222a6a053c011173102962c6800281471554001409f802224aa04ec8130005026652a8002812f004435a40958c66000a046c0110d81022e3648002810b290400140838cb6000a03ec0110fd501ee31c800280f30f7c001407787ba000a039c587000501c6296800280db14ac001406980220af2033c011031d0196253800280c712ac001405f8022094a02ec4ad0005016e2a6800280b3152c00140558a82000a029c285000500760408800802f000c2c3852b0d4600742c283090c9d005600183c1002a12442a280170ece00ec4c1404187b2000a008c003050e000c05a82a700062a0c00880f300062a0c008843f012601042ef839b153a0dcc1b880588023000c0918003072601042c78011011e0e6c038805505ae014c4b24055853e1eda029c0030876023c1cd837107262b040d389251766136402a401180060e4c00889250e560a7c26c805d017a215a008c00300221f042c78bb1037e014c22e804880a70fc42e08038802300441b9872b061a17041f880528023000c296800300ba016c1c9858f0a9212c426a836107fe0dc404a8bb100220d3202eca9d072601041ab85c1022a23f4017405b953a0e4c020835d06be2134044805308820dcc02cc115005d01264d289a30076243a020c17f008201641c9812300050106001858f05420b5c11a80490246026c30382550fde20cc02080b702310126001858f0092025a02cc0b5000500fe01f84f50c19015e0a4800280a724bc1c9402f805e02fa028c003158a1552017c6a5007600ba027c8f70005012e49b89f1007627e2020c06b00d20a84020869480872ee40cc868e805f27ec4be83e513ed00b6142802d127600bc4fe803b13e900be31585650ac623dc01c402d8c5615942b188f7050a00bc01c8933005a27b201cc07b072500be142802f007224c2008ca97002101060bb8182806f0c5401b403f86561c8a01dc31b0e4500e6190872280670c74391402f86321c8a016c3270e4500961918722803b12ac06a401b8676017a00bc9850a8a263200ac0770e45000e001878a8023135436e400d9296022a005c55304c200fa001c0ab005e02ac005800d00ce06b400180110a6a029c093863f0bd20324320813110190046005800d0752000c5db803901090036008803b00da000c35481270c7e17a400580ab0082003400e8aad035a005a008c011054e0054093863f0bd2002c00180ab008200340d680c90146005e02189a904dd0056093863d144a000c0368017002a00ec093863f0bd21904266880d0366) (ReplayFast.packedGroup 3 0x1bc01280f9003a085a007c00300e6028c2a881bf0a4a1364026802506ba2d32006c00301060fe403980a3009e0e4c00380410aa201c41b88b0901f2020400681bf015a2742006c04f109a01240038041000601cc05182b5009e18dc012821700170d2404b80111489002600180070106013c00d400586ee022a001c013000e01e400c806f000a001c03c8009000601940058901001e120400a400b8016001400380790012000c0328041003224c43b280350169002e002800700f200240018065008200641158071001e11e4240801f004600c40538049001a002a00fc00700f20024001800500ca003c13d80f8801f))) (q (ReplayFast.packedGroup 2 0x28c00580d901ba09ec00681bf157602b4088800f04261c1c0018ae3009e001c020808309220f0400086ab004e1d92007c4d900e6154410e835d009900360018009009e015c005827b0cbd002e00180730146013c1c982b5000e010431b800d001e0124005800301060fe40278393000e01042a88071015a) (q (ReplayFast.packedGroup 1 0x1e40018001013a020c02780168003000c15d804f00020014035841d01550016001804f138a110400240018006013c004805707260ae415a800700e6) (ReplayFast.packedGroup 0 0x53000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19753 : (runProg 6 (evenMask 217) (s19753,get4 s19753 0) p19753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h84 h90 h91 h95 h98 h104 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4609 u43 43) u56 56) u107 107) u120 120)
  have u67 := (R (R (R (R Z4610 u43 43) u56 56) u107 107) u120 120)
  have u5 := (R (R (R (R Z4611 u43 43) u56 56) u107 107) u120 120)
  have u69 := (R (R (R (R Z4612 u43 43) u56 56) u107 107) u120 120)
  have u20 := (R (R (R (R (R Z5162 u43 43) u56 56) u84 84) u107 107) u120 120)
  have u26 := (R (R (R (R (R Z5387 u43 43) u56 56) u90 90) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z5793 u43 43) u56 56) u107 107) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z5811 u43 43) u56 56) u107 107) u117 117) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s19753 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z6142,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,(R Z7757 u28 28),Z1082,Z1082⟩,(R u62 Z2367 62),Z3641⟩,⟨⟨(R u7 Z342 7),Z6400,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u91 (R u76 Z1426 76) 91),Z2649,Z4989⟩,⟨⟨(R u76 Z597 76),(R Z6783 u28 28),(R u76 Z597 76),(R u76 Z597 76)⟩,(R (R Z1790 u3 3) u43 43),(R u121 Z2951 121),(R (R Z5585 u56 56) u120 120)⟩,⟨⟨(R u76 Z797 76),(R Z7413 u28 28),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u71 Z2022 71),(R u95 Z3246 95),(R (R (R (R Z5804 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6212,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,(R Z2451 u109 109),Z3759⟩,⟨⟨(R u65 Z418 65),Z6468,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u126 Z1542 126),(R u20 Z2681 20),(R (R Z5028 u43 43) u107 107)⟩,⟨⟨Z657,Z6814,Z657,Z657⟩,Z1828,Z3018,(R (R Z5675 u43 43) u107 107)⟩,⟨⟨(R u65 Z849 65),Z7520,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 (R u45 Z2089 45) 57),Z3324,(R (R Z5866 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,Z6292,Z267,Z267⟩,(R u71 Z1174 71),(R u104 Z2500 104),Z3860⟩,⟨⟨(R u76 Z481 76),(R (R Z6538 u28 28) u98 98),(R u76 Z481 76),(R u76 Z481 76)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u53 Z2735 53),Z5262⟩,⟨⟨Z701,(R Z6859 u98 98),Z701,Z701⟩,Z1871,Z3114,(R (R Z5718 u43 43) u107 107)⟩,⟨⟨(R Z913 u84 84),(R Z7596 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2242,Z3388,Z5988⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6352,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2607 u98 98),Z3883⟩,⟨⟨(R u76 Z581 76),Z6644,(R u76 Z581 76),(R u76 Z581 76)⟩,(R u65 Z1698 65),Z2842,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z6999 u28 28),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,(R Z1975 u98 98),(R u126 Z3200 126),(R (R Z5755 u43 43) u107 107)⟩,⟨⟨(R u20 Z983 20),(R Z7705 u98 98),(R u20 Z983 20),(R u20 Z983 20)⟩,(R Z2289 u107 107),Z3503,Z6056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6164,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z7766 u28 28),Z1105,Z1105⟩,(R u126 Z2390 126),Z3647⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z6410 u28 28),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,Z1447,Z2662,Z5000⟩,⟨⟨(R Z620 u5 5),Z6791,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1803,(R u121 Z2956 121),(R (R Z5619 u43 43) u107 107)⟩,⟨⟨(R u76 Z801 76),(R Z7461 u98 98),(R u76 Z801 76),(R u76 Z801 76)⟩,(R u104 Z2061 104),(R u126 Z3293 126),(R (R Z5810 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6226,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1139 7),Z2461,Z3778⟩,⟨⟨(R u65 Z428 65),Z6492,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u95 Z1583 95),Z2695,Z5041⟩,⟨⟨Z680,(R Z6831 u98 98),Z680,Z680⟩,Z1838,(R u121 Z3045 121),(R (R Z5690 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z7539 u98 98),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2136,Z3352,Z5960⟩⟩,⟨⟨⟨Z287,Z6304,Z287,Z287⟩,(R u20 Z1193 20),(R u57 (R u53 Z2518 53) 57),Z3866⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z6554 u28 28),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,(R u95 Z1637 95),(R u62 (R u53 Z2777 53) 62),Z5272⟩,⟨⟨Z705,Z6879,Z705,Z705⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),Z3119,(R (R Z5724 u43 43) u107 107)⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z7615,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,Z2259,Z3424,(R Z6000 u98 98)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6362 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z2612 u98 98),(R (R Z4928 u43 43) u107 107)⟩,⟨⟨(R u76 Z585 76),Z6666,(R u76 Z585 76),(R u76 Z585 76)⟩,(R u65 Z1704 65),(R (R Z2875 u117 117) u120 120),(R (R Z5512 u43 43) u107 107)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z7118 u28 28),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,(R u7 Z1993 7),(R u126 Z3204 126),(R (R Z5760 u43 43) u107 107)⟩,⟨⟨(R u53 Z1032 53),Z7728,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R u45 Z2316 45) u61 61),Z3564,Z6086⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6180,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1118,(R Z7801 u98 98),Z1118,Z1118⟩,Z2401,Z3708⟩,⟨⟨(R u71 Z368 71),Z6428,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u95 Z1484 95),Z2666,Z5011⟩,⟨⟨(R Z646 u69 69),(R Z6798 u98 98),(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1816 u67 67) u107 107),(R u121 Z2960 121),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨Z811,Z7490,Z811,Z811⟩,(R u104 Z2074 104),(R u126 Z3306 126),(R (R Z5840 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6244,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1158 71),(R u104 Z2485 104),Z3806⟩,⟨⟨Z440,(R Z6504 u98 98),Z440,Z440⟩,(R u95 (R u91 Z1590 91) 95),(R (R Z2715 u84 84) u120 120),(R (R Z5055 u56 56) u120 120)⟩,⟨⟨Z687,(R (R Z6840 u28 28) u98 98),Z687,Z687⟩,(R u104 Z1851 104),(R u121 (R u91 Z3057 91) 121),Z5696⟩,⟨⟨(R u26 Z873 26),Z7584,(R u26 Z873 26),(R u26 Z873 26)⟩,Z2154,Z3372,Z5968⟩⟩,⟨⟨⟨Z291,(R Z6312 u28 28),Z291,Z291⟩,(R Z1229 u84 84),(R u121 Z2547 121),Z3875⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R Z6564 u28 28),(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,Z1646,(R u62 Z2790 62),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z6891 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1931,(R u126 (R u121 Z3151 121) 126),Z5736⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7650 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2279,Z3441,Z6014⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6374,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u95 (R u91 Z1372 91) 95),Z2623,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u76 Z589 76),Z6698,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1734,(R u57 Z2940 57),(R (R Z5542 u43 43) u107 107)⟩,⟨⟨(R Z780 u12 12),(R Z7217 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u104 (R u71 Z2007 71) 104),(R u126 Z3208 126),(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R Z1070 u69 69),(R (R Z7744 u28 28) u98 98),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u62 (R u45 Z2351 45) 62),Z3589,Z6108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6194 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1124,Z7831,Z1124,Z1124⟩,Z2437,Z3729⟩,⟨⟨(R u1 Z389 1),Z6448,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u126 Z1530 126),Z2674,(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z6807,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,Z1821,(R u121 Z2964 121),Z5653⟩,⟨⟨(R u65 Z840 65),Z7499,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R u104 Z2080 104) u120 120),Z3320,Z5852⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6264 u98 98),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u71 Z1167 71),(R u104 Z2491 104),Z3835⟩,⟨⟨(R u76 Z470 76),Z6518,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u95 (R u91 Z1597 91) 95),(R u53 Z2722 53),(R (R Z5255 u56 56) u120 120)⟩,⟨⟨Z695,(R Z6845 u28 28),Z695,Z695⟩,(R u104 Z1862 104),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5710⟩,⟨⟨Z897,(R Z7591 u28 28),Z897,Z897⟩,Z2185,Z3382,Z5978⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6342,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1234 u84 84) u120 120),(R Z2581 u58 58),Z3879⟩,⟨⟨(R u76 Z576 76),(R Z6614 u98 98),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1659,(R u126 Z2818 126),(R (R Z5284 u43 43) u107 107)⟩,⟨⟨(R u71 Z736 71),(R Z6961 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u104 Z1953 104),(R u126 Z3195 126),Z5745⟩,⟨⟨(R u20 Z976 20),(R Z7691 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u76 Z2284 76),Z3470,Z6036⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6390,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u95 (R u91 Z1379 91) 95),Z2643,Z4974⟩,⟨⟨(R u76 Z593 76),Z6710,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1765,(R u57 Z2947 57),(R (R (R (R Z5556 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z788,(R Z7322 u28 28),Z788,Z788⟩,(R u71 Z2016 71),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z5797 u43 43) u107 107)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z7750 u28 28),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u62 Z2360 62),Z3619,Z6118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6154,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1088,(R Z7763 u28 28),Z1088,Z1088⟩,(R u62 Z2368 62),Z3642⟩,⟨⟨(R u71 Z361 71),Z6404,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u91 Z1427 91),Z2658,Z4991⟩,⟨⟨(R u76 Z598 76),(R Z6785 u98 98),(R u76 Z598 76),(R u76 Z598 76)⟩,(R (R Z1791 u3 3) u43 43),(R u121 Z2953 121),(R (R Z5605 u56 56) u120 120)⟩,⟨⟨Z798,(R (R Z7445 u28 28) u98 98),Z798,Z798⟩,(R u71 Z2023 71),(R u95 Z3257 95),(R (R Z5805 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6218,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R Z2452 u107 107),Z3762⟩,⟨⟨(R u65 Z421 65),Z6472,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u126 Z1546 126),(R u20 Z2682 20),Z5036⟩,⟨⟨Z663,Z6816,Z663,Z663⟩,Z1832,(R u57 Z3019 57),(R (R (R (R Z5677 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R Z7523 u28 28) u98 98),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2117 121),Z3326,(R (R Z5872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6294,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u95 (R u71 Z1175 71) 95),Z2503,Z3861⟩,⟨⟨Z484,(R Z6542 u28 28),Z484,Z484⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R u53 Z2740 53) u61 61),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨Z702,(R Z6861 u98 98),Z702,Z702⟩,(R u53 (R u45 Z1879 45) 53),Z3115,(R (R Z5720 u43 43) u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7605 u98 98),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2253,Z3413,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6356,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 (R u91 Z1276 91) 121),Z2608,Z3885⟩,⟨⟨(R u76 Z582 76),Z6646,(R u76 Z582 76),(R u76 Z582 76)⟩,(R u65 Z1700 65),Z2868,(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z7058 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1977,(R u126 Z3201 126),(R (R Z5756 u43 43) u107 107)⟩,⟨⟨(R u20 Z986 20),(R Z7708 u98 98),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u45 Z2304 45),Z3531,Z6060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6168,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z7767 u28 28),Z1108,Z1108⟩,(R u126 Z2391 126),Z3651⟩,⟨⟨(R u71 Z365 71),(R Z6412 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1464,Z2663,(R (R Z5003 u43 43) u107 107)⟩,⟨⟨Z626,Z6793,Z626,Z626⟩,(R (R Z1813 u67 67) u107 107),(R u121 Z2957 121),(R (R Z5620 u43 43) u107 107)⟩,⟨⟨(R u76 Z803 76),(R Z7466 u98 98),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u104 Z2067 104),(R u126 Z3294 126),(R (R (R (R Z5814 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6232,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1141 7),(R (R Z2475 u40 40) u64 64),Z3780⟩,⟨⟨(R u65 Z430 65),(R Z6494 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u95 (R u91 Z1584 91) 95),Z2700,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨Z683,Z6832,Z683,Z683⟩,(R Z1844 u40 40),(R u121 Z3046 121),Z5692⟩,⟨⟨Z859,(R Z7568 u28 28),Z859,Z859⟩,Z2143,Z3353,Z5962⟩⟩,⟨⟨⟨Z288,Z6306,Z288,Z288⟩,(R Z1206 u56 56),(R u121 Z2535 121),Z3868⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R Z6558 u28 28),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,(R u95 Z1638 95),(R u62 (R u53 Z2780 53) 62),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u7 Z707 7),Z6887,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),Z3120,Z5732⟩,⟨⟨(R u91 Z954 91),Z7630,(R u91 Z954 91),(R u91 Z954 91)⟩,(R (R Z2264 u12 12) u43 43),Z3425,Z6002⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6364 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2613,Z4930⟩,⟨⟨(R u76 Z586 76),Z6672,(R u76 Z586 76),(R u76 Z586 76)⟩,(R Z1706 u98 98),(R Z2876 u120 120),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨Z758,(R (R Z7129 u28 28) u98 98),Z758,Z758⟩,(R u7 Z1995 7),(R u126 Z3205 126),Z5769⟩,⟨⟨(R u53 Z1038 53),Z7732,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R u45 Z2318 45) u61 61),Z3566,Z6100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6184,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R Z7813 u98 98),Z1119,Z1119⟩,(R u45 Z2404 45),Z3713⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z6434,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,(R u95 Z1487 95),Z2668,(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z6799,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z2961 121),Z5646⟩,⟨⟨(R u1 Z817 1),(R Z7491 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R u104 Z2077 104) u120 120),(R Z3315 u120 120),(R (R Z5844 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z6248,(R Z87 u98 98),(R Z87 u98 98)⟩,(R u71 Z1161 71),Z2487,Z3823⟩,⟨⟨(R u26 Z459 26),Z6506,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u95 (R u91 Z1591 91) 95),(R Z2716 u84 84),(R (R Z5232 u56 56) u120 120)⟩,⟨⟨Z689,(R Z6841 u28 28),Z689,Z689⟩,Z1853,(R u121 (R u91 Z3059 91) 121),(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z7586,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R Z2157 u58 58),Z3373,Z5972⟩⟩,⟨⟨⟨Z292,Z6328,Z292,Z292⟩,(R (R Z1230 u84 84) u120 120),(R u121 Z2548 121),Z3876⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z6566 u28 28),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,Z1649,(R u62 Z2792 62),(R (R Z5280 u43 43) u107 107)⟩,⟨⟨(R u7 Z720 7),Z6899,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1943,(R u126 (R u121 Z3157 121) 126),Z5737⟩,⟨⟨(R u20 Z971 20),Z7683,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u76 Z2281 76),Z3443,Z6020⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6376,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u95 (R u91 Z1373 91) 95),Z2630,Z4936⟩,⟨⟨(R u76 Z590 76),Z6700,(R u76 Z590 76),(R u76 Z590 76)⟩,Z1735,(R u57 Z2941 57),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R Z783 u12 12),(R (R Z7249 u28 28) u98 98),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u104 (R u71 Z2010 71) 104),(R u126 Z3209 126),(R (R Z5786 u56 56) u120 120)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R (R Z7745 u28 28) u98 98),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u62 (R u45 Z2354 45) 62),Z3591,Z6112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6196 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1125,Z7838,Z1125,Z1125⟩,(R (R Z2448 u107 107) u109 109),Z3732⟩,⟨⟨(R u1 Z392 1),Z6452,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u126 Z1535 126),(R u20 Z2675 20),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨Z652,(R Z6808 u28 28),Z652,Z652⟩,Z1822,(R u126 (R u121 Z2992 121) 126),(R (R Z5663 u43 43) u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z7512 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R u104 Z2081 104) u120 120),Z3321,(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6268,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u95 (R u71 Z1169 71) 95),(R u104 Z2495 104),Z3854⟩,⟨⟨Z473,Z6524,Z473,Z473⟩,(R u95 (R u91 Z1598 91) 95),(R u53 Z2723 53),Z5258⟩,⟨⟨Z696,(R Z6846 u28 28),Z696,Z696⟩,(R u104 Z1863 104),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5711⟩,⟨⟨Z909,(R Z7593 u28 28),Z909,Z909⟩,(R Z2186 u98 98),Z3384,Z5980⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6344,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,(R Z2582 u58 58),Z3880⟩,⟨⟨(R u76 Z577 76),(R Z6622 u98 98),(R u76 Z577 76),(R u76 Z577 76)⟩,(R u1 Z1663 1),Z2825,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z6982 u28 28),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,(R u104 Z1954 104),(R u126 Z3197 126),(R (R Z5750 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),(R Z7693 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u76 Z2286 76),Z3471,Z6044⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6392,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u95 (R u91 Z1384 91) 95),Z2645,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u76 Z594 76),Z6712,(R u76 Z594 76),(R u76 Z594 76)⟩,(R (R Z1787 u3 3) u43 43),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5558 u43 43) u107 107)⟩,⟨⟨(R u76 Z791 76),(R (R Z7354 u28 28) u98 98),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u71 Z2018 71),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R (R Z5799 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z1076,(R Z7751 u28 28),Z1076,Z1076⟩,(R u62 Z2362 62),Z3620,Z6126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),(R Z7764 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u126 Z2386 126),Z3644⟩,⟨⟨(R u71 Z362 71),Z6406,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 (R u76 Z1430 76) 91),Z2660,Z4992⟩,⟨⟨Z599,Z6786,Z599,Z599⟩,Z1794,(R u121 Z2954 121),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨Z799,(R Z7446 u28 28),Z799,Z799⟩,(R u104 Z2057 104),Z3258,(R (R Z5806 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6220,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1132 7),(R (R Z2453 u107 107) u109 109),Z3763⟩,⟨⟨(R u65 Z422 65),Z6484,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1547 u90 90),(R u20 Z2686 20),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R Z678 u30 30),(R Z6819 u28 28),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1833,(R u57 Z3020 57),(R (R Z5678 u43 43) u107 107)⟩,⟨⟨(R u65 Z853 65),(R Z7524 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2119 121),Z3341,Z5956⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6296,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1182,Z2507,Z3863⟩,⟨⟨(R Z491 u90 90),(R Z6544 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u53 Z2744 53) u61 61),Z5266⟩,⟨⟨Z703,Z6865,Z703,Z703⟩,(R (R Z1919 u69 69) u109 109),Z3117,(R (R (R (R Z5722 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7608 u98 98),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2254,Z3415,(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6358,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u121 (R u91 Z1277 91) 121),(R Z2610 u98 98),Z4926⟩,⟨⟨(R u76 Z583 76),Z6652,(R u76 Z583 76),(R u76 Z583 76)⟩,(R u65 Z1701 65),(R (R Z2873 u117 117) u120 120),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z7072 u28 28),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,(R u7 Z1990 7),(R u126 Z3202 126),(R (R (R (R Z5758 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u20 Z989 20),Z7714,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u45 Z2310 45),Z3550,(R Z6062 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z7768 u28 28),Z1114,Z1114⟩,(R u126 Z2393 126),Z3653⟩,⟨⟨(R u71 Z366 71),(R Z6420 u98 98),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2664,Z5006⟩,⟨⟨Z628,Z6795,Z628,Z628⟩,(R Z1814 u67 67),(R u121 Z2958 121),(R (R (R (R Z5622 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z804,Z7470,Z804,Z804⟩,(R u104 Z2069 104),(R u126 Z3302 126),(R (R (R (R Z5815 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6236,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1145 7),(R (R Z2478 u40 40) u64 64),Z3782⟩,⟨⟨(R u65 Z431 65),(R Z6496 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u95 (R u91 Z1585 91) 95),Z2706,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z684,Z6835,Z684,Z684⟩,(R u104 Z1849 104),(R u121 (R u91 Z3048 91) 121),Z5693⟩,⟨⟨Z864,(R Z7578 u28 28),Z864,Z864⟩,Z2149,Z3355,Z5964⟩⟩,⟨⟨⟨Z289,Z6308,Z289,Z289⟩,Z1210,(R u121 Z2541 121),Z3873⟩,⟨⟨(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43),(R Z6560 u28 28),(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43),(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43)⟩,(R u95 Z1640 95),(R u62 (R u53 Z2781 53) 62),Z5276⟩,⟨⟨(R u7 Z710 7),Z6888,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),Z3121,Z5733⟩,⟨⟨(R u91 Z958 91),Z7631,(R u91 Z958 91),(R u91 Z958 91)⟩,(R (R Z2266 u12 12) u43 43),Z3427,Z6004⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6370 u98 98),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2619,Z4931⟩,⟨⟨(R u76 Z587 76),Z6690,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1723,(R Z2877 u117 117),Z5535⟩,⟨⟨Z774,(R Z7135 u28 28),Z774,Z774⟩,(R u7 Z1996 7),(R u126 Z3206 126),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨Z1051,(R (R Z7741 u28 28) u98 98),Z1051,Z1051⟩,(R (R u45 Z2320 45) u61 61),Z3568,Z6102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6188,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,Z7828,Z1121,Z1121⟩,Z2411,Z3715⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6440,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1490,Z2669,Z5015⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z6802,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,Z1818,(R u121 Z2962 121),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨(R u1 Z819 1),Z7494,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u104 Z2078 104),Z3318,(R (R Z5850 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z6252,Z141,Z141⟩,(R u95 (R u71 Z1163 71) 95),(R u104 Z2488 104),Z3830⟩,⟨⟨(R Z462 u12 12),Z6508,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u95 (R u91 Z1592 91) 95),(R (R Z2717 u84 84) u120 120),Z5241⟩,⟨⟨Z692,(R Z6842 u28 28),Z692,Z692⟩,Z1854,Z3071,(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z7589 u28 28) u98 98),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R Z2159 u58 58),Z3375,Z5974⟩⟩,⟨⟨⟨Z293,Z6334,Z293,Z293⟩,(R (R Z1231 u84 84) u120 120),Z2560,Z3877⟩,⟨⟨(R u76 Z573 76),(R Z6568 u28 28),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1652,(R u126 Z2815 126),(R (R (R (R Z5282 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z6922 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1950 u40 40),(R u62 Z3191 62),(R (R Z5740 u56 56) u120 120)⟩,⟨⟨(R u20 Z973 20),(R (R Z7689 u28 28) u98 98),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2282,Z3456,Z6022⟩⟩,⟨⟨⟨Z334,Z6380,Z334,Z334⟩,(R u91 Z1375 91),Z2632,Z4968⟩,⟨⟨(R u76 Z591 76),Z6702,(R u76 Z591 76),(R u76 Z591 76)⟩,Z1736,(R u57 Z2945 57),(R (R Z5552 u43 43) u107 107)⟩,⟨⟨(R u76 Z785 76),(R Z7255 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u104 (R u71 Z2012 71) 104),(R u126 Z3210 126),(R (R Z5787 u56 56) u120 120)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R (R Z7746 u28 28) u98 98),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u62 (R u45 Z2356 45) 62),Z3613,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6204 u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1126,Z7852,Z1126,Z1126⟩,(R (R Z2449 u107 107) u109 109),Z3733⟩,⟨⟨(R u1 Z398 1),(R Z6456 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u126 Z1536 126),(R u20 Z2676 20),(R (R Z5024 u43 43) u107 107)⟩,⟨⟨Z653,(R Z6810 u98 98),Z653,Z653⟩,Z1826,(R u126 (R u121 Z2996 121) 126),(R (R Z5673 u43 43) u107 107)⟩,⟨⟨(R u65 Z845 65),Z7515,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R u104 Z2082 104) u120 120),Z3322,(R (R Z5860 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6272,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u71 Z1171 71),(R u104 Z2497 104),Z3858⟩,⟨⟨(R u76 Z477 76),Z6526,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u95 Z1603 95),(R u53 Z2729 53),(R (R Z5259 u43 43) u107 107)⟩,⟨⟨Z699,(R Z6847 u28 28),Z699,Z699⟩,Z1864,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5712⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7594 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2187 u98 98),Z3385,Z5984⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6348,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 (R u26 Z1242 26) 57),(R Z2586 u58 58),Z3881⟩,⟨⟨(R u76 Z579 76),(R Z6628 u98 98),(R u76 Z579 76),(R u76 Z579 76)⟩,(R u1 Z1666 1),(R u53 Z2836 53),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u71 Z740 71),(R (R Z6993 u28 28) u98 98),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u104 Z1965 104),(R u126 Z3198 126),(R (R Z5751 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),(R Z7695 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u76 Z2287 76),Z3472,Z6048⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6394,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u95 (R u91 Z1386 91) 95),Z2646,Z4977⟩,⟨⟨(R u76 Z595 76),Z6713,(R u76 Z595 76),(R u76 Z595 76)⟩,(R Z1788 u3 3),(R u121 Z2949 121),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R u76 Z795 76),(R Z7355 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u71 Z2019 71),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z5800 u43 43) u107 107)⟩,⟨⟨Z1077,(R Z7752 u28 28),Z1077,Z1077⟩,(R u62 Z2364 62),Z3632,(R Z6130 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6162,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u30 30),(R Z7765 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u126 Z2388 126),Z3645⟩,⟨⟨(R u71 Z363 71),Z6408,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u76 Z1439 76),Z2661,(R (R Z4993 u43 43) u107 107)⟩,⟨⟨(R u45 Z609 45),Z6789,(R u45 Z609 45),(R u45 Z609 45)⟩,Z1797,(R u121 Z2955 121),Z5615⟩,⟨⟨Z800,(R Z7451 u28 28),Z800,Z800⟩,(R u104 Z2058 104),(R u126 Z3291 126),(R (R (R (R Z5808 u43 43) u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6224,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1135 7),Z2454,Z3776⟩,⟨⟨(R u65 Z424 65),Z6486,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u95 (R u91 Z1580 91) 95),Z2694,Z5040⟩,⟨⟨Z679,(R Z6829 u28 28),Z679,Z679⟩,Z1834,(R u57 Z3029 57),(R (R Z5679 u43 43) u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z7529 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2131 u107 107) u109 109),Z3351,Z5958⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6300,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u20 Z1187 20),(R u57 (R u53 Z2512 53) 57),Z3864⟩,⟨⟨Z493,(R Z6548 u28 28),Z493,Z493⟩,(R u95 Z1635 95),Z2772,(R (R Z5268 u43 43) u107 107)⟩,⟨⟨Z704,Z6867,Z704,Z704⟩,(R (R Z1920 u69 69) u117 117),Z3118,(R (R Z5723 u43 43) u107 107)⟩,⟨⟨Z917,Z7614,Z917,Z917⟩,Z2256,Z3422,(R Z5998 u98 98)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6360,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1279 121),(R Z2611 u98 98),Z4927⟩,⟨⟨(R u76 Z584 76),Z6664,(R u76 Z584 76),(R u76 Z584 76)⟩,(R u65 Z1703 65),(R (R Z2874 u117 117) u120 120),Z5312⟩,⟨⟨(R u71 Z749 71),(R Z7097 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1992 7),(R u126 Z3203 126),(R (R Z5759 u43 43) u107 107)⟩,⟨⟨Z1023,Z7716,Z1023,Z1023⟩,(R u45 Z2313 45),Z3563,(R Z6064 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6176,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R Z7799 u98 98),Z1115,Z1115⟩,(R u126 Z2394 126),Z3677⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z6424,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2665,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z631,(R Z6796 u28 28),Z631,Z631⟩,(R (R Z1815 u67 67) u107 107),(R u121 Z2959 121),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨Z808,Z7472,Z808,Z808⟩,(R u104 Z2071 104),(R u126 Z3303 126),(R (R Z5816 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6240,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1148 7),(R u104 Z2482 104),Z3803⟩,⟨⟨Z436,(R Z6502 u98 98),Z436,Z436⟩,(R u95 (R u91 Z1586 91) 95),(R (R Z2714 u84 84) u120 120),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨Z686,Z6837,Z686,Z686⟩,(R u104 Z1850 104),(R u121 Z3055 121),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z7581,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,Z2151,Z3359,Z5966⟩⟩,⟨⟨⟨Z290,(R Z6310 u28 28),Z290,Z290⟩,Z1222,(R u121 Z2542 121),Z3874⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43),(R Z6562 u28 28),(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43),(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43)⟩,(R u95 Z1642 95),(R u62 Z2789 62),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R u7 Z714 7),Z6890,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1924,Z3123,(R (R Z5735 u56 56) u120 120)⟩,⟨⟨(R u91 Z961 91),(R Z7633 u28 28),(R u91 Z961 91),(R u91 Z961 91)⟩,(R (R Z2267 u12 12) u43 43),Z3430,Z6008⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6372 u98 98),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2620,Z4932⟩,⟨⟨(R u76 Z588 76),Z6694,(R u76 Z588 76),(R u76 Z588 76)⟩,Z1726,(R u57 Z2939 57),(R (R Z5539 u56 56) u120 120)⟩,⟨⟨(R Z779 u12 12),Z7200,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u7 Z1997 7),(R u126 Z3207 126),(R (R Z5776 u56 56) u120 120)⟩,⟨⟨Z1054,(R (R Z7742 u28 28) u98 98),Z1054,Z1054⟩,Z2348,Z3570,Z6104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6192,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1123,Z7830,Z1123,Z1123⟩,Z2435,Z3725⟩,⟨⟨Z387,Z6442,Z387,Z387⟩,Z1498,(R u20 Z2670 20),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6804,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z1820,(R u121 Z2963 121),(R (R Z5651 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),Z7497,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R u104 Z2079 104) u120 120),Z3319,(R (R Z5851 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z6256 u28 28),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R u71 Z1165 71),(R u104 Z2489 104),Z3833⟩,⟨⟨(R u76 Z467 76),Z6512,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u95 Z1595 95),(R (R Z2718 u84 84) u120 120),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨Z693,(R Z6844 u28 28),Z693,Z693⟩,(R u104 Z1861 104),(R (R Z3092 u58 58) u64 64),(R (R Z5706 u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),(R Z7590 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R Z2183 u98 98),Z3376,Z5976⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6340,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R Z1233 u84 84) u120 120),Z2576,Z3878⟩,⟨⟨(R u76 Z574 76),(R Z6602 u98 98),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1658,(R u126 Z2816 126),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z6936 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u104 Z1952 104),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5744 u56 56) u120 120)⟩,⟨⟨(R u20 Z974 20),(R Z7690 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u76 Z2283 76),Z3469,Z6028⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6386,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u95 (R u91 Z1378 91) 95),Z2642,Z4972⟩,⟨⟨(R u76 Z592 76),Z6708,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1737,(R u57 Z2946 57),(R (R Z5554 u43 43) u107 107)⟩,⟨⟨Z787,(R Z7297 u28 28),Z787,Z787⟩,(R u104 (R u71 Z2013 71) 104),(R (R Z3232 u61 61) u64 64),(R (R Z5796 u43 43) u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7748 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u62 (R u45 Z2358 45) 62),Z3615,Z6116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6208,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1127,(R (R Z2450 u107 107) u109 109),Z3739⟩,⟨⟨(R u65 Z415 65),(R Z6464 u98 98),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u126 Z1541 126),Z2680,(R (R (R (R Z5026 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z654,Z6811,Z654,Z654⟩,Z1827,(R u126 (R u121 Z2997 121) 126),(R (R Z5674 u43 43) u107 107)⟩,⟨⟨(R u65 Z847 65),Z7518,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2083,Z3323,(R (R Z5861 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z6284,Z247,Z247⟩,(R u95 (R u71 Z1172 71) 95),(R u104 Z2498 104),Z3859⟩,⟨⟨(R u76 Z479 76),Z6532,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1606,(R u53 Z2732 53),Z5261⟩,⟨⟨Z700,(R Z6856 u98 98),Z700,Z700⟩,(R Z1868 u98 98),Z3102,(R (R Z5714 u56 56) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7595 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2188 u98 98),Z3386,Z5986⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6350,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2590,Z3882⟩,⟨⟨(R u76 Z580 76),Z6638,(R u76 Z580 76),(R u76 Z580 76)⟩,(R u1 Z1672 1),(R u53 Z2840 53),Z5301⟩,⟨⟨(R u71 Z742 71),(R Z6994 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u104 Z1966 104),(R u126 Z3199 126),(R (R Z5754 u43 43) u107 107)⟩,⟨⟨(R u20 Z982 20),(R Z7696 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u76 Z2288 76),Z3501,Z6052⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6398,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u91 Z1391 91),Z2647,Z4978⟩,⟨⟨(R u76 Z596 76),(R Z6769 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,(R (R Z1789 u3 3) u43 43),(R u121 Z2950 121),(R (R Z5574 u56 56) u120 120)⟩,⟨⟨(R u76 Z796 76),(R Z7360 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u71 Z2021 71),Z3245,(R (R Z5801 u43 43) u107 107)⟩,⟨⟨Z1079,(R Z7753 u28 28),Z1079,Z1079⟩,(R u62 Z2365 62),Z3633,(R Z6132 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19753 ok19753)
