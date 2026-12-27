import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33061 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105563317338136) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 1130494775867523092) (lf 127005338427555) (lf 127005338427555)) (node (lf 119860593516738) (lf 6051198665889813790732) (lf 119860593516738) (lf 119860593516738)) (node (lf 16040902830) (lf 999900283486847014) (lf 16040902830) (lf 16040902830))) (node (node (lf 385055) (lf 1409068) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 1130496976098770982) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 76971720097804) (lf 6107603027) (lf 6107603027)) (node (lf 17248821441) (lf 1044939574134636606) (lf 17248821441) (lf 17248821441))) (node (node (lf 954848892909928580) (lf 1867876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864795044787617948) (lf 1130531064717836382) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6241869909) (lf 693636810684973078) (lf 6241869909) (lf 6241869909)) (lf 3522871)) (node (node (lf 846763051944411276) (lf 8265123246295321624660) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907840344261) (lf 7453223270889304653832) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1044926379994693664) (lf 1892455) (lf 1892455)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (node (lf 1333122667527831560) (lf 1130500273559961622) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 130306155323589) (lf 675616915825278988) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023603) (lf 7010555475006696325162) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 8486484153190006341676) (lf 2214731785) (lf 2214731785)) (node (lf 4362477613) (lf 138000118366250) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632900) (lf 855765297221861396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3211529) (lf 127550328864838) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 8486421110491804434490) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935485086) (lf 6124985639985762959368) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195679) (lf 8560081966206000955414) (lf 123710025195679) (lf 123710025195679)) (lf 3162439)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (node (lf 1468216364308684866) (lf 828755799051681800) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1108016365720846502) (lf 5906153504) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1130511268944838682) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 76971719786508) (lf 7449731147) (lf 7449731147)) (node (lf 2023655) (lf 882802289893998640) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (node (lf 4228276263) (lf 16845832262) (lf 4228276263) (lf 4228276263)) (node (lf 135254830104726) (lf 6272640663966070390804) (lf 135254830104726) (lf 135254830104726)) (lf 3178773)) (node (node (lf 50029725442067) (lf 116561118134336) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027620231151800) (lf 6493929528659879837704) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944727638820388896) (lf 6125057707475405668378) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375445)) (node (node (lf 87046201075363972919787536) (lf 1130507969201946632) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852101) (lf 101164197281800) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 765702102512386084) (lf 128108541542600) (lf 128108541542600)) (lf 7526974227183351070744))) (node (node (node (lf 42334217805837) (lf 8486484144393913319452) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 16844898336) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 828759097855049740) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105595) (lf 130854232637510) (lf 2105595) (lf 2105595))) (node (node (lf 46731190509587) (lf 1671244) (lf 46731190509587) (lf 46731190509587)) (node (lf 105016045559979) (lf 138001863344196) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 8560081965106489327636) (lf 1794139) (lf 1794139)) (lf 3522845)) (node (node (lf 981886983952629915) (lf 136352864600136) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 42336097181763) (lf 8559982879317617229832) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731139018789) (lf 1044919782925189146) (lf 57731139018789) (lf 57731139018789)) (lf 3244383)) (node (node (lf 1351717) (lf 1130494775330652172) (lf 1351717) (lf 1351717)) (node (lf 127557309112456) (lf 999873890375745544) (lf 127557309112456) (lf 127557309112456)) (node (lf 893005) (lf 1044925280483328036) (lf 893005) (lf 893005)) (lf 109961363914776)))) (node (node (node (node (lf 548883) (lf 8486421091800106762264) (lf 548883) (lf 548883)) (node (lf 15436464295) (lf 1130511268542185492) (lf 15436464295) (lf 15436464295)) (node (lf 44535388921869) (lf 828743704692031500) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 8560145025396877279270) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 7822320301741961707564) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 1130507971215212582) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 6051207677487115059220) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 7674755369545411149892) (lf 3195139) (lf 3195139))) (node (node (lf 10268893331) (lf 7379562422871689527354) (lf 10268893331) (lf 10268893331)) (node (lf 4362592303) (lf 5682227753418909384712) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 6493992586751244533782) (lf 6510321741) (lf 6510321741)) (lf 3506491)) (node (node (lf 2214846487) (lf 125358553464916) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 8781388844198808289288) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 96761721258016) (lf 61029808136231) (lf 61029808136231)) (lf 3359091))) (node (node (node (lf 2483134469) (lf 123155772080156) (lf 2483134469) (lf 2483134469)) (node (lf 10994520702001000833058) (lf 1130517865746268182) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1062963875027697860) (lf 7231817308207136849932) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859795) (lf 855777393594843178) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 9150593961442522431532) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 1130525563669954602) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 81369766297620) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 1071971067906162768) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 8486484160886587736122) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028272) (lf 7010429355525432049672) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 7674728322658879438870) (lf 14967070879) (lf 14967070879)) (lf 3342663)) (node (node (lf 18144022470681) (lf 138000118751274) (lf 18144022470681) (lf 18144022470681)) (node (lf 1468229558850871362) (lf 828759097586614280) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 66527500755017) (lf 1044949469739221024) (lf 66527500755017) (lf 66527500755017)) (lf 3441021))) (node (node (node (lf 1677795333) (lf 109961632350236) (lf 1677795333) (lf 1677795333)) (node (lf 97318390292621) (lf 84670247796762) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 7453223273088327909388) (lf 14027448523) (lf 14027448523)) (node (lf 206716307144792) (lf 936845485422542896) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (node (lf 170428463366166) (lf 138003608961118) (lf 170428463366166) (lf 170428463366166)) (node (lf 66526426865737) (lf 7231871355800711905300) (lf 66526426865737) (lf 66526426865737)) (lf 3162391)) (node (node (lf 10404368998033204142098) (lf 125357211287616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1597507) (lf 675614716802023432) (lf 1597507) (lf 1597507)) (node (lf 140752589668560) (lf 747682205236772890) (lf 140752589668560) (lf 140752589668560)) (lf 3490133)) (node (node (lf 2885984291) (lf 1130517864806744072) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 855758700689211400) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976875) (lf 792723699068698660) (lf 7449976875) (lf 7449976875)) (lf 85772107743256))) (node (node (node (lf 9887797121271134814221) (lf 8486511165991677591580) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 8707709976289488486540) (lf 138003608223776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 792710506137124876) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105581) (lf 1071971072872398928) (lf 2105581) (lf 2105581))) (node (node (lf 10182981044251920580612) (lf 125358553464916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 102816351084699) (lf 138002668585030) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287955625001034) (lf 7453367392674450538516) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3277089)) (node (node (lf 18143888236565) (lf 116561923440716) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 792708304429383688) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304034852) (lf 1044919782925336602) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440993)) (node (node (lf 125905692565637) (lf 1130507969470382092) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167996995) (lf 8560199052099731406856) (lf 5167996995) (lf 5167996995)) (node (lf 7315497005) (lf 8560054953404329705510) (lf 7315497005) (lf 7315497005)) (lf 123155503644696)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (node (lf 7046750245) (lf 137998642118676) (lf 7046750245) (lf 7046750245)) (node (lf 100344827939109294114947140) (lf 7453151215494289850380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023669) (lf 91265371258918) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 7822338316140471222316) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1130517866820010022) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 6125012668180596998164) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 999906875724726340) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 8265006138411358617658) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228341791) (lf 6272523563778688778248) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 7010510428015306260502) (lf 6241755165) (lf 6241755165)) (lf 3408193)) (node (node (lf 4228112411) (lf 9150593986731289870426) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 7010510420318724866056) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726957799) (lf 12348751904) (lf 135805726957799) (lf 135805726957799)) (lf 3375481))) (node (node (node (lf 4630814725) (lf 136349911810076) (lf 4630814725) (lf 4630814725)) (node (lf 837765199746654370) (lf 1130534358420930582) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1062963875027648652) (lf 738667307118886924) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 991349) (lf 936849889374634032) (lf 991349) (lf 991349))) (node (node (lf 14026940557) (lf 109963645616186) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 1130507971886301232) (lf 97318457409680) (lf 97318457409680)) (node (lf 134154714382484) (lf 6493992585651732906004) (lf 134154714382484) (lf 134154714382484)) (lf 3293453)) (node (node (lf 101165338640532) (lf 125356808634426) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115691421873) (lf 666607517547266056) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690051105) (lf 1044917583902081046) (lf 53332690051105) (lf 53332690051105)) (lf 3342667)) (node (node (lf 53328528777241) (lf 1130484879457419272) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259987013) (lf 7453277314084833198088) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032805) (lf 828753601907441700) (lf 8121032805) (lf 8121032805)) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 8486421093999130017820) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 1130534358689366042) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 7674593209172499939340) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185273) (lf 104465953390654) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 123158724870216) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261784) (lf 138001460543550) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287234073) (lf 8191102047635353419796) (lf 53332287234073) (lf 53332287234073)) (lf 3326231)) (node (node (lf 120407194837147) (lf 112163608428616) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570617411) (lf 6493947543058389352456) (lf 5570617411) (lf 5570617411)) (node (lf 843875) (lf 792718202718519322) (lf 843875) (lf 843875)) (lf 3342681)) (node (node (lf 12013838499) (lf 1130531058946473992) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 882780298453483528) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449698347) (lf 855785095276511268) (lf 7449698347) (lf 7449698347)) (lf 7822194189957278826520))) (node (node (node (lf 112710479093893) (lf 136349911810076) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 1130500274499485732) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 101164465717260) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058959936815292) (lf 1071984267011932264) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 86321931657349) (lf 125358956118106) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224218816401005428890) (lf 1130517869235929162) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 81369766608916) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 18143888187405) (lf 119860458373196) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115943860034904068) (lf 1044909887320227848) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307766132933) (lf 936838887815544864) (lf 130307766132933) (lf 130307766132933)) (lf 3391845)) (node (node (lf 125355399856260) (lf 1130517865075179532) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175256455500821782594) (lf 999873890375893000) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 130307430383788) (lf 792724799788285990) (lf 130307430383788) (lf 130307430383788)) (lf 7084387477402337886232)))) (node (node (node (node (lf 1597603) (lf 8486276978811053899804) (lf 1597603) (lf 1597603)) (node (lf 3288637449) (lf 137998775877654) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323595) (lf 8559955859918876213260) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007219) (lf 1044926379995103270) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 8412670155297269645356) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 1130500274902138922) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995625029) (lf 7674539170375017906196) (lf 51132995625029) (lf 51132995625029)) (node (lf 3514795) (lf 999913472794427462) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233367) (lf 8486403096093294919738) (lf 48930482233367) (lf 48930482233367)) (node (lf 864796144299262110) (lf 5534689829625983565832) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087631) (lf 7231916392896497319958) (lf 6376087631) (lf 6376087631)) (lf 3178821)) (node (node (lf 6375858207) (lf 136354072559706) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 747672310840082440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394278) (lf 936856480001851424) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473785))) (node (node (node (lf 13221568645) (lf 8043618171436002656284) (lf 13221568645) (lf 13221568645)) (node (lf 102266259726498) (lf 1130496975293464602) (lf 102266259726498) (lf 102266259726498)) (node (lf 6376005711) (lf 855760899175350284) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 855780692129726512) (lf 2007269) (lf 2007269))) (node (node (lf 936845489248239752) (lf 126456320278586) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 483379) (lf 138000521166896) (lf 483379) (lf 483379)) (node (lf 14899888278) (lf 738671707447132180) (lf 14899888278) (lf 14899888278)) (lf 3244303)) (node (node (lf 1269787) (lf 7822338327135587500096) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 675614713043927048) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332555800609) (lf 882790193923620890) (lf 53332555800609) (lf 53332555800609)) (lf 3211601)) (node (node (lf 53330676293657) (lf 1130493675550572552) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453641) (lf 855785093397463048) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608659657) (lf 828755800930730020) (lf 128108608659657) (lf 128108608659657)) (lf 3473791))) (node (node (node (lf 109960827576452) (lf 8265096193911231774748) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577765) (lf 138000520839200) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 7010528436916257636364) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410180968632) (lf 107764488273988) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7748434236364146507923) (lf 116561923440716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 1130525565012131902) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691900407449987481624) (lf 8781415872393642328084) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3244315)) (node (node (lf 120409073901723) (lf 9150539933640156676168) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 693629114103578632) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 855768597501820954) (lf 15504007363) (lf 15504007363)) (lf 3490139)) (node (node (lf 15235080355) (lf 1130485979237498892) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035209) (lf 8191237149027105013768) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630362445313294378) (lf 999900283352629284) (lf 1630362445313294378) (lf 1630362445313294378)) (lf 94568200896536))) (node (node (node (lf 918820095555379332) (lf 116559775957036) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3154468903) (lf 1130514568150859812) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 855760900920426508) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25636356158) (lf 936853181466984510) (lf 25636356158) (lf 25636356158))) (node (node (lf 702645114753925252) (lf 126458870415456) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685107357) (lf 1130534361910591562) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868874) (lf 8191291198819703324692) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3309867)) (node (node (lf 103914386137229) (lf 9150593979034708475980) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289283) (lf 828752500516749320) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074085041039229124) (lf 101166210138144) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424615)) (node (node (lf 319523) (lf 1130485979774369812) (lf 319523) (lf 319523)) (node (lf 981897982156300482) (lf 8781695088973470040072) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 909391) (lf 101166210400294) (lf 909391) (lf 909391)) (lf 102264782405656))))) (node (node (node (node (node (lf 286725) (lf 7527172385566955733016) (lf 286725) (lf 286725)) (node (lf 11678310562) (lf 1130496974890811412) (lf 11678310562) (lf 11678310562)) (node (lf 1679437) (lf 6124985642184786214924) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 1044936279760633894) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 7084387488397454164012) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 1130500274633703462) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 936825694213242892) (lf 5704933395) (lf 5704933395)) (node (lf 141303889002688) (lf 936856480001867844) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 954848893111279748) (lf 136354743648356) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1564735) (lf 1130534363252768862) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 693636811892932630) (lf 6241869901) (lf 6241869901)) (lf 3359035)) (node (node (lf 103364630315148) (lf 119860995244116) (lf 103364630315148) (lf 103364630315148)) (node (lf 112713432342661) (lf 7674584199774221926408) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029942616135) (lf 1071947978161569824) (lf 61029942616135) (lf 61029942616135)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 112160655638556) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1130507970141470742) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 6051225687487578062860) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056419) (lf 792726997603581994) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 119858310889516) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605713) (lf 1130514568553513002) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632852) (lf 882786895388737556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227913) (lf 8560226109981379395658) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 8265096210403906191418) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015844126878) (lf 6272559592575707807752) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101321423) (lf 101165136805910) (lf 15101321423) (lf 15101321423)) (lf 3211591)) (node (node (lf 14966579351) (lf 136354743648356) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347394) (lf 765686708141637640) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1908841) (lf 127550328717344) (lf 1908841) (lf 1908841)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 7527172387765978988572) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 137999044624410) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 828752500785184780) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 96762929397808) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 119859653066816) (lf 3422773267) (lf 3422773267)) (node (lf 4228177943) (lf 138002266783818) (lf 4228177943) (lf 4228177943)) (node (lf 53332287332425) (lf 6494001592850987663380) (lf 53332287332425) (lf 53332287332425)) (lf 3195157)) (node (node (lf 50031738724379) (lf 8265123235300205346880) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231151792) (lf 828744803935240200) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490641) (lf 738675005982015514) (lf 141302345490641) (lf 141302345490641)) (lf 3391829)) (node (node (lf 87046201075363972785569808) (lf 1130511267736879112) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57729796874309) (lf 1044936277747367944) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 828759099465662500) (lf 136355080093896) (lf 136355080093896)) (lf 8043483061248158040088))) (node (node (node (lf 9887652997286160605188) (lf 119857237147676) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 6936768500368374268044) (lf 138002265882656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502259728) (lf 7010555458514021908492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056429) (lf 111063023157322) (lf 2056429) (lf 2056429))) (node (node (lf 46731190542357) (lf 136353133035596) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 1130525565414785092) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398212635) (lf 8781442893991406600212) (lf 51133398212635) (lf 51133398212635)) (lf 3178785)) (node (node (lf 981886983818403986) (lf 8043735291414593568844) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 46734412161093) (lf 8781343808202534502408) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 909811793030365210) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277151)) (node (node (lf 6778298403) (lf 1130496974353940492) (lf 6778298403) (lf 6778298403)) (node (lf 1663051) (lf 1044909887320539144) (lf 1663051) (lf 1663051)) (node (lf 892973) (lf 936838888352776228) (lf 892973) (lf 892973)) (lf 112160387203096)))) (node (node (node (node (lf 548899) (lf 8412670144302153367576) (lf 548899) (lf 548899)) (node (lf 126455515504802) (lf 137998641971220) (lf 126455515504802) (lf 126455515504802)) (node (lf 42336231399437) (lf 7010429357724455305228) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 882796791127900198) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 8043681230626878980140) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1130511269750145062) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 675621313871790100) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 8560199085085080240196) (lf 3219847) (lf 3219847))) (node (node (lf 10671562903) (lf 7527136375461634375738) (lf 10671562903) (lf 10671562903)) (node (lf 532543) (lf 630578716770140168) (lf 532543) (lf 532543)) (node (lf 6510321693) (lf 738672806958759958) (lf 6510321693) (lf 6510321693)) (lf 3522875)) (node (node (lf 4228128799) (lf 126458065109076) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 6272640657369000624136) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208364209916567371814) (lf 936845484885409824) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3391859))) (node (node (node (lf 4630618117) (lf 125354795368476) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 137998776336406) (lf 102816082665643) (lf 102816082665643)) (node (lf 936861435992506508) (lf 693631313126834188) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 936842186887659562) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 125355869110316) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 1130531061228175402) (lf 106114751766673) (lf 106114751766673)) (node (lf 134154714497220) (lf 999880487445200916) (lf 134154714497220) (lf 134154714497220)) (node (lf 3195149) (lf 8560289163674697580624) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 119859250413626) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028256) (lf 7231790284410349322248) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708908190) (lf 936831191234428950) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162443)) (node (node (lf 35736342749213) (lf 16845283398) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646665) (lf 7010555456314998652936) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 127550328864800) (lf 8121032807) (lf 8121032807)) (lf 3473789))) (node (node (node (lf 4899020805) (lf 8043699236229295472668) (lf 4899020805) (lf 4899020805)) (node (lf 130304007577771) (lf 137999044771866) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 738667310608580620) (lf 14966989007) (lf 14966989007)) (node (lf 141303956300009) (lf 1044931877553242160) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013707411) (lf 112163608428616) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184537) (lf 134705745166440) (lf 136902151184537) (lf 136902151184537)) (node (lf 48933972287513) (lf 747678906701889556) (lf 48933972287513) (lf 48933972287513)) (lf 3211543)) (node (node (lf 10404369013426501156891) (lf 126456722931776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4765294659) (lf 8559964864919107715080) (lf 4765294659) (lf 4765294659)) (node (lf 17181712592) (lf 747682206444732442) (lf 17181712592) (lf 17181712592)) (lf 3178841)) (node (node (lf 2886000675) (lf 134699301928968) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 7674701293364533772296) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315677227) (lf 7453277329477995986980) (lf 7315677227) (lf 7315677227)) (lf 94568200896536))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 138004682096672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 8560081960708442816524) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 127555697705048) (lf 2105533) (lf 2105533))) (node (node (lf 86321931657363) (lf 1736788) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029098) (lf 16845045830) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765570287955625000986) (lf 7674728321559367811092) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293473)) (node (node (lf 18143888236557) (lf 9150539935839179931724) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 74771488571400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132963) (lf 747687700647411744) (lf 130307766132963) (lf 130307766132963)) (lf 3490145)) (node (node (lf 94569074278532) (lf 1130511268005314572) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107537483) (lf 936823495189987336) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 828759099599880230) (lf 15906676941) (lf 15906676941)) (lf 125354526933016)))) (node (node (node (node (lf 1597573) (lf 94568469331996) (lf 1597573) (lf 1597573)) (node (lf 3288653833) (lf 1130525562193559572) (lf 3288653833) (lf 3288653833)) (node (lf 100344827939109294114947084) (lf 7674512144379207122956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056437) (lf 936839987864404006) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 8265060173910305767468) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 137999850078246) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 7010456383720266088468) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 1044942872669519940) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 8486367067296275890234) (lf 13745439023113) (lf 13745439023113)) (node (lf 516143) (lf 6493884492663606050824) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 7674593214670058078230) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 6375596059) (lf 125358956118106) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 7231871349203642138632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407277777063) (lf 127555697704992) (lf 131407277777063) (lf 131407277777063)) (lf 3408249))) (node (node (node (lf 9463472261) (lf 7084387479601361141788) (lf 9463472261) (lf 9463472261)) (node (lf 95669055742114) (lf 137999044313114) (lf 95669055742114) (lf 95669055742114)) (node (lf 1695823) (lf 747674506507845644) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 101166881636400) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 116560715481146) (lf 11879456905) (lf 11879456905)) (node (lf 105564995960976) (lf 138000521019440) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967005335) (lf 828752501322055700) (lf 14967005335) (lf 14967005335)) (lf 3326221)) (node (node (lf 828746454143238280) (lf 9150611983537613340730) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691389105) (lf 8191020976244990836744) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018385) (lf 738675003700281370) (lf 53332690018385) (lf 53332690018385)) (lf 3457357)) (node (node (lf 53330676293661) (lf 1130485978969063432) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 7674638242969750470664) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258185) (lf 747687702794911780) (lf 7047258185) (lf 7047258185)) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 112160655638556) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460059277) (lf 137999715434528) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845519) (lf 747674509863337996) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284712) (lf 1044939579503476798) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161207443) (lf 125357748158536) (lf 14161207443) (lf 14161207443)) (node (lf 16644513944) (lf 1130514569895690302) (lf 16644513944) (lf 16644513944)) (node (lf 66526963769369) (lf 8560036929110215540756) (lf 66526963769369) (lf 66526963769369)) (lf 3490073)) (node (node (lf 102814874558611) (lf 9150503904843137646664) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 828747002958528520) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 101165405093914) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 15235063971) (lf 1130534357481406472) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035269) (lf 7453367386077380771848) (lf 128107132035269) (lf 128107132035269)) (node (lf 6644391979) (lf 101166076182564) (lf 6644391979) (lf 6644391979)) (lf 8264916047727113371672))) (node (node (node (lf 112711552835717) (lf 105564659515436) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 138001058660388) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 1044936278015803404) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7449862207) (lf 882809985267433534) (lf 7449862207) (lf 7449862207))) (node (node (lf 117108525703317) (lf 1785946) (lf 117108525703317) (lf 117108525703317)) (node (lf 9224227823600260169882) (lf 138002265997386) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 7674755343157132083220) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 51129505521677) (lf 9150566957436944203852) (lf 51129505521677) (lf 51129505521677)) (node (lf 112713432342723) (lf 6125057697579801018376) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307766132901) (lf 90165859352608) (lf 130307766132901) (lf 130307766132901)) (lf 3424613)) (node (node (lf 1026915284114751620) (lf 134699570364428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 1044909887320686600) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 8560081975002093977638) (lf 1957999) (lf 1957999)) (lf 7822257240352062128152)))) (node (node (node (node (lf 106663500726404) (lf 94568469331996) (lf 106663500726404) (lf 106663500726404)) (node (lf 7046832165) (lf 1130493676490096662) (lf 7046832165) (lf 7046832165)) (node (lf 114912724082829) (lf 8781316788803793485836) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 1071947978161979430) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 8486457131592242069548) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 138001058709546) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 693635712381304852) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 1044949469739221062) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 109963645616186) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935583406) (lf 5682263782215928414216) (lf 105565935583406) (lf 105565935583406)) (node (lf 12913153249393756454942) (lf 792716002487304214) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195205)) (node (node (lf 10671579287) (lf 9150612004428334268512) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 8560036922513145774088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071984270166999206) (lf 107758045659168) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3506553))) (node (node (node (lf 10000375941) (lf 102265050841116) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1130500273828397082) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 882782497342226444) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 8560145030894435418160) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 1523770) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1130525564072607792) (lf 12550824099) (lf 12550824099)) (node (lf 135254830104726) (lf 7674584206371291693076) (lf 135254830104726) (lf 135254830104726)) (lf 3260687)) (node (node (lf 32437673631771) (lf 8265060184905422045248) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197695665) (lf 6051207670890045292552) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332287299617) (lf 84667093221402) (lf 53332287299617) (lf 53332287299617)) (lf 3244369)) (node (node (lf 87045020344130017658339344) (lf 1130494775062216712) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745223) (lf 882806691161735176) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915977) (lf 7010528450110397169700) (lf 136904835915977) (lf 136904835915977)) (lf 3539327))) (node (node (node (lf 109961364447364) (lf 116558702215196) (lf 109961364447364) (lf 109961364447364)) (node (lf 103915728511117) (lf 16845832224) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395921) (lf 765688907164893196) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056411) (lf 114361557975110) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 119860458373196) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 1130531062570352702) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900403601361141784) (lf 828759098391920660) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3277083)) (node (node (lf 120409073868947) (lf 123158724870216) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 7453178234893030866952) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7674728324857902694426) (lf 15504007331) (lf 15504007331)) (lf 3539291)) (node (node (lf 12013887651) (lf 1130488178260787212) (lf 12013887651) (lf 12013887651)) (node (lf 127557309112516) (lf 8560172030501967134728) (lf 127557309112516) (lf 127557309112516)) (node (lf 1630363544824922154) (lf 1044936279626416164) (lf 1630363544824922154) (lf 1630363544824922154)) (lf 9150359763266782461976))) (node (node (node (lf 918828891648401540) (lf 119858310889516) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228243499) (lf 1130517866685792292) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 7674728317161321299980) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 210014103650366) (lf 104459510792254) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7822122132367603810436) (lf 1835104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953559213) (lf 1130525566220091472) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331868826) (lf 8560226080294565445652) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309873)) (node (node (lf 86321998758028) (lf 125358016593996) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311491) (lf 7010501413119470108680) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 91264163037216) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457383)) (node (node (lf 385063) (lf 1130488178797658132) (lf 385063) (lf 385063)) (node (lf 113263389532354) (lf 5534689831825006821388) (lf 113263389532354) (lf 113263389532354)) (node (lf 909359) (lf 909828290939273254) (lf 909359) (lf 909359)) (lf 7822284261949826400280))))) (node (node (node (node (node (lf 548869) (lf 8265042148516679974936) (lf 548869) (lf 548869)) (node (lf 126455515504802) (lf 1130500273425743892) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388921925) (lf 6272559594774731063308) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040706222) (lf 1071957877524906022) (lf 16040706222) (lf 16040706222))) (node (node (lf 647215) (lf 8043618180232095678508) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 134702523793446) (lf 11879702699) (lf 11879702699)) (node (lf 6107586579) (lf 1044912086343942156) (lf 6107586579) (lf 6107586579)) (node (lf 3162371) (lf 107758045675588) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1884262) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 1130534363923857512) (lf 4362592315) (lf 4362592315)) (node (lf 6241869853) (lf 82469277925398) (lf 6241869853) (lf 6241869853)) (lf 3391803)) (node (node (lf 1302559) (lf 9150566961834990714964) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 738665111585325064) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 93464394285088) (lf 61029942616103) (lf 61029942616103)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (node (lf 3959791659) (lf 137998776188950) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323533) (lf 6125012663782550487052) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056403) (lf 792726998811541546) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 8412724198492798189612) (lf 5435957257) (lf 5435957257)) (node (lf 4362477585) (lf 1130517867088445482) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726246480931749908) (lf 81368558338068) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260681) (lf 1044946171204403274) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421438472) (lf 116560715481146) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1581121) (lf 6493920521460625080328) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 855766398478565398) (lf 15101321375) (lf 15101321375)) (lf 3227975)) (node (node (lf 14966841503) (lf 136354877866086) (lf 14966841503) (lf 14966841503)) (node (lf 1468229558448218178) (lf 765686709349597192) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 66527500755045) (lf 111056580591648) (lf 66527500755045) (lf 66527500755045)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 8043681221830785957916) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1130514567479771162) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 7010501415318493364236) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988130267224) (lf 1044931877553094704) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5570256915) (lf 125357211287616) (lf 5570256915) (lf 5570256915)) (node (lf 170428463464486) (lf 138002669437008) (lf 170428463464486) (lf 170428463464486)) (node (lf 66526963769429) (lf 828753600833699860) (lf 66526963769429) (lf 66526963769429)) (lf 3227925)) (node (node (lf 50031738740763) (lf 119859653066816) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231119024) (lf 7010438362724686807048) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101313232) (lf 738675007189975066) (lf 15101313232) (lf 15101313232)) (lf 3424597)) (node (node (lf 1335331) (lf 137997836664840) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1071957875511640072) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080077512) (lf 7010555471708161441828) (lf 136355080077512) (lf 136355080077512)) (lf 8264843990133075312664))) (node (node (node (lf 9887797112474236461060) (lf 9150566931048665137180) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8707709976289488486564) (lf 138002668584992) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858317001) (lf 792710504929165324) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056381) (lf 114361558040656) (lf 2056381) (lf 2056381))) (node (node (lf 10182728842672787832836) (lf 119860995244116) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015911276699) (lf 1130534361507938372) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 101165002588180) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 981886983952621714) (lf 8265096220299510841420) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55530505183301) (lf 738665108095631368) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 936833390794637338) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3318163)) (node (node (lf 6778363941) (lf 1130500272888872972) (lf 6778363941) (lf 6778363941)) (node (lf 5302231115) (lf 7674755336560062316552) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 1071946878650351652) (lf 7315693645) (lf 7315693645)) (lf 116558433779736)))) (node (node (node (node (lf 1161964990027153412) (lf 116558433779736) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3288653861) (lf 1130514567077117972) (lf 3288653861) (lf 3288653861)) (node (lf 59928551710733) (lf 7231790286609372577804) (lf 59928551710733) (lf 59928551710733)) (node (lf 811059) (lf 882796792335859750) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 8486403088396713525292) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 137999849930790) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 693635708623208468) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 936856480538820676) (lf 3227907) (lf 3227907))) (node (node (lf 86871620378770) (lf 7822284280641524072506) (lf 86871620378770) (lf 86871620378770)) (node (lf 516155) (lf 6051162634893771505672) (lf 516155) (lf 516155)) (node (lf 6241820749) (lf 738672808166719510) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 6375612447) (lf 136353669906516) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 6494001586253917896712) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777123) (lf 96762929217568) (lf 131407277777123) (lf 131407277777123)) (lf 3424627))) (node (node (node (lf 2483200005) (lf 126454307012636) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431523) (lf 1130525562327777302) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697804) (lf 7674539165976971395084) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1728691) (lf 1044928579018358826) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 126455380754476) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 1130534359763107882) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134154714497172) (lf 6125057704176870785044) (lf 134154714497172) (lf 134154714497172)) (node (lf 3244301) (lf 8781695128555888640080) (lf 3244301) (lf 3244301))) (node (node (lf 101715094446217) (lf 8412724206189379584058) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047604256) (lf 666607516339306504) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 82469278236694) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 35736342749209) (lf 138002266234954) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535120453701) (lf 7231916385199915925512) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274569) (lf 6272640672762163413028) (lf 7047274569) (lf 7047274569)) (lf 3506557))) (node (node (node (lf 4899151881) (lf 8265060165114212745244) (lf 4899151881) (lf 4899151881)) (node (lf 103915460059301) (lf 1130525562596212762) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 6494001588452941152268) (lf 16040730831) (lf 16040730831)) (node (lf 141303956299961) (lf 1071953475720118320) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161191059) (lf 116561655005256) (lf 14161191059) (lf 14161191059)) (node (lf 12886417560) (lf 138004682702958) (lf 12886417560) (lf 12886417560)) (node (lf 66526426865689) (lf 7674593213570546450452) (lf 66526426865689) (lf 66526426865689)) (lf 3227927)) (node (node (lf 10404369013426501148690) (lf 136352327729216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 5033730115) (lf 693629111553441800) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 765696604954247194) (lf 6913040483) (lf 6913040483)) (lf 3227993)) (node (node (lf 11208532131) (lf 137997836812296) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 855758701897170952) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315480619) (lf 792723700276658212) (lf 7315480619) (lf 7315480619)) (lf 7084324427007554584600))) (node (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 1130494776941264932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724066449) (lf 882806691430170636) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007229) (lf 130854232637528) (lf 2007229) (lf 2007229))) (node (node (lf 117108257235091) (lf 136353669906516) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150620029082) (lf 138003608223814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765570287955624935450) (lf 882786896731209748) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326241)) (node (node (lf 51129505521691) (lf 8265123241897275113548) (lf 51129505521691) (lf 51129505521691)) (node (lf 97926681079912863791333380) (lf 936823494652723208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425509) (lf 792723697592205344) (lf 128108474425509) (lf 128108474425509)) (lf 3514795)) (node (node (lf 125355869642914) (lf 137998105100300) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107553867) (lf 8191291192222633558024) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 7010555472807673069606) (lf 15906676909) (lf 15906676909)) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 7379472334386467536924) (lf 1335443) (lf 1335443)) (node (lf 7046832167) (lf 1130534358286712852) (lf 7046832167) (lf 7046832167)) (node (lf 100344827939107644646129676) (lf 666609716570521612) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007267) (lf 8560226090190170095654) (lf 2007267) (lf 2007267))) (node (node (lf 113261375897744) (lf 112161729380396) (lf 113261375897744) (lf 113261375897744)) (node (lf 16040452263) (lf 1130525563401519142) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 7231817312605183361044) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 8560289157077627813956) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 105565599039546) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405487) (lf 630578720528236552) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338139) (lf 747680007421476886) (lf 6510338139) (lf 6510338139)) (lf 3522881)) (node (node (lf 4228112407) (lf 9150612001129799385178) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 747672309632122888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805324288167) (lf 104459510726688) (lf 135805324288167) (lf 135805324288167)) (lf 3424633))) (node (node (node (lf 10000343173) (lf 7379535384781250838556) (lf 10000343173) (lf 10000343173)) (node (lf 102266259734699) (lf 1130493676758532122) (lf 102266259734699) (lf 102266259734699)) (node (lf 5436465227) (lf 792710503452639244) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 999900284157935664) (lf 958549) (lf 958549))) (node (node (lf 14026940553) (lf 123157785346106) (lf 14026940553) (lf 14026940553)) (node (lf 105564995944592) (lf 1130514568956166192) (lf 105564995944592) (lf 105564995944592)) (node (lf 16577716375) (lf 7010501419716539875348) (lf 16577716375) (lf 16577716375)) (lf 3162383)) (node (node (lf 101165338640520) (lf 126456320278586) (lf 101165338640520) (lf 101165338640520)) (node (lf 141300197744825) (lf 8559955857719852957704) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018337) (lf 747682203089240090) (lf 53332690018337) (lf 53332690018337)) (lf 3490125)) (node (node (lf 35736342700049) (lf 1130488177992351752) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933703852103) (lf 792708307113869320) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032777) (lf 747687704002871332) (lf 8121032777) (lf 8121032777)) (lf 3408255))) (node (node (node (lf 83572548509828) (lf 9150503880653881835548) (lf 83572548509828) (lf 83572548509828)) (node (lf 103915728511141) (lf 137999849668640) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978771065200842) (lf 8560036924712169029644) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1153058410315284664) (lf 107764488126532) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013756563) (lf 1638472) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 1130517868430622782) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526426767385) (lf 8781397857995132813332) (lf 66526426767385) (lf 66526426767385)) (lf 3162395)) (node (node (lf 120407060603027) (lf 8265096218100487585864) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 7010456377123196321800) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 101165405241370) (lf 15369789635) (lf 15369789635)) (lf 3391835)) (node (node (lf 11476983971) (lf 1103463281961631756) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 7674728314962298044424) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545496207434) (lf 936849888569327652) (lf 1630363545496207434) (lf 1630363545496207434)) (lf 8412490000317058220056))) (node (node (node (lf 112711552966797) (lf 109962706092076) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 1130507971080994852) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 1071957875780075532) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 25636487262) (lf 7674728344649111994430) (lf 25636487262) (lf 25636487262))) (node (node (lf 117108257235077) (lf 136354072559706) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559227) (lf 1130525565817438282) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 909808494495481876) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 10478164982626875818004) (lf 8412724216084984234060) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 117111478853827) (lf 6272631650169745866760) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108474179749) (lf 1044925280483049504) (lf 128108474179749) (lf 128108474179749)) (lf 3457381)) (node (node (lf 125355869642884) (lf 1130525561656688652) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410282221763) (lf 8560289124092278980616) (lf 120410282221763) (lf 120410282221763)) (node (lf 909415) (lf 855785095410728998) (lf 909415) (lf 909415)) (lf 8264979098121896673304)))) (node (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (node (lf 7046733833) (lf 1130494776001740822) (lf 7046733833) (lf 7046733833)) (node (lf 130305886871749) (lf 6493929530858903093260) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 8781695105466144456742) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 116559775957036) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 1130507971483648042) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133264076869) (lf 738671705165398036) (lf 51133264076869) (lf 51133264076869)) (node (lf 3383707) (lf 1071971067906097222) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 7822338323837052616762) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935583390) (lf 666607513789169672) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101321435) (lf 7674638250666331865110) (lf 15101321435) (lf 15101321435)) (lf 3227973)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 8781397851398063046664) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108013067185963174) (lf 999906875724562464) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3539321))) (node (node (node (lf 11074117765) (lf 7379562406379015110684) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 138001058578458) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 76970511826956) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 882802288686039088) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 136351925076026) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 1130531061630828592) (lf 12550824083) (lf 12550824083)) (node (lf 16510501014) (lf 738671708655091732) (lf 16510501014) (lf 16510501014)) (lf 3293455)) (node (node (lf 50029859676187) (lf 112163071557696) (lf 50029859676187) (lf 50029859676187)) (node (lf 869299194305118384) (lf 6124994647185017716744) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517712) (lf 936833390257373210) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260753)) (node (node (lf 87046200935750735069642768) (lf 1130496974085505032) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166964745) (lf 101164197134344) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835899593) (lf 765702101304426532) (lf 136904835899593) (lf 136904835899593)) (lf 6346382606463792283672))) (node (node (node (lf 109961364504713) (lf 8265123215508996046876) (lf 109961364504713) (lf 109961364504713)) (node (lf 130304007577741) (lf 138001460477984) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 7453250294686092181516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056379) (lf 12348751942) (lf 2056379) (lf 2056379))) (node (node (lf 15944596496403) (lf 123158993305676) (lf 15944596496403) (lf 15944596496403)) (node (lf 1414164371814629418) (lf 1130534361105285182) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691900407449987383320) (lf 7674638249566820237332) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326235)) (node (node (lf 837756402579759250) (lf 125357748158536) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1017928978064244931) (lf 7674539163777948139528) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1035953273856082082) (lf 8560172040397571784730) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162463)) (node (node (lf 15235113123) (lf 137998104789004) (lf 15235113123) (lf 15235113123)) (node (lf 114362699776136) (lf 936823494653034504) (lf 114362699776136) (lf 114362699776136)) (node (lf 1941613) (lf 855774095059959844) (lf 1941613) (lf 1941613)) (lf 102264782405656))) (node (node (node (lf 385041) (lf 123156845821996) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 1130525563267301412) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229187940496) (lf 882782498684698636) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018081) (lf 909831584239665214) (lf 17249018081) (lf 17249018081))) (node (node (lf 954848893111279762) (lf 136354475212896) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12953559197) (lf 1130534362313244752) (lf 12953559197) (lf 12953559197)) (node (lf 1126020317460381850) (lf 999880487445659668) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359031)) (node (node (lf 103364630364308) (lf 9150611993433217990732) (lf 103364630364308) (lf 103364630364308)) (node (lf 125908377182403) (lf 7231862342004387381256) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 936839987327189024) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539303)) (node (node (lf 843815) (lf 137998641659924) (lf 843815) (lf 843815)) (node (lf 119860593524939) (lf 5682263784414951669772) (lf 119860593524939) (lf 119860593524939)) (node (lf 7449927727) (lf 936849888703545382) (lf 7449927727) (lf 7449927727)) (lf 8043645190834743672856))))) (node (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (node (lf 15436406946) (lf 1130507970007253012) (lf 15436406946) (lf 15436406946)) (node (lf 51132727140427) (lf 6493920523659648335884) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407076245678) (lf 855775194571587622) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1216014783430770704) (lf 102266124582956) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 11879702695) (lf 138001058676774) (lf 11879702695) (lf 11879702695)) (node (lf 1745107) (lf 675621310113693716) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 1044942872669372484) (lf 3187075) (lf 3187075))) (node (node (lf 1252017190694215698) (lf 2031736) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 4362592315) (lf 5460866824533992112136) (lf 4362592315) (lf 4362592315)) (node (lf 6510321749) (lf 6272631657866327261206) (lf 6510321749) (lf 6510321749)) (lf 3440955)) (node (node (lf 2214846491) (lf 123159530176596) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 8560027915313891016712) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 882802288551657504) (lf 57731273252903) (lf 57731273252903)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 119857237147676) (lf 1409392645) (lf 1409392645)) (node (lf 3959808043) (lf 1130514567211335702) (lf 3959808043) (lf 3959808043)) (node (lf 130305886822541) (lf 7010456379322219577356) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056371) (lf 101166478983210) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 123156845821996) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 138000118513706) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400518164) (lf 936830091722489876) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3326217) (lf 999913472794493008) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 8265123232001670463546) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356162593) (lf 828743704423596040) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070927) (lf 8560145016600784257046) (lf 14967070927) (lf 14967070927)) (lf 3260743)) (node (node (lf 999903581552459926) (lf 137999045009434) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1468229558850879559) (lf 8560054936911655288840) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 7047274597) (lf 114355115524128) (lf 7047274597) (lf 7047274597)) (lf 3416479))) (node (node (node (lf 1122313) (lf 8265042150715703230492) (lf 1122313) (lf 1122313)) (node (lf 103915728511147) (lf 1130517866014703642) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449862223) (lf 738667309400621068) (lf 7449862223) (lf 7449862223)) (node (lf 206716307144808) (lf 909823887658270768) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10134659219) (lf 1572928) (lf 10134659219) (lf 10134659219)) (node (lf 170428463464470) (lf 16845832280) (lf 170428463464470) (lf 170428463464470)) (node (lf 53332287332377) (lf 7010510426915794632724) (lf 53332287332377) (lf 53332287332377)) (lf 3326229)) (node (node (lf 10404224882845128286226) (lf 123158187999296) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1153027620096901296) (lf 675614715594063880) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17181712606) (lf 828753601236353050) (lf 17181712606) (lf 17181712606)) (lf 3473749)) (node (node (lf 2617548835) (lf 1130514566271811592) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 7231979435594699227144) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976907) (lf 7231916400593078714404) (lf 7449976907) (lf 7449976907)) (lf 8486204919017992585240))) (node (node (node (lf 9887797121270329483268) (lf 8412724189696705167388) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707655931444491223180) (lf 16845045792) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 7453277316283856453644) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105589) (lf 1044949475108126800) (lf 2105589) (lf 2105589))) (node (node (lf 83418980732527781374738436) (lf 123159530176596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911211163) (lf 138002265882694) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 882786895523250196) (lf 50033349713947) (lf 50033349713947)) (lf 3244321)) (node (node (lf 1286173) (lf 8412670172889455689804) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 747672307484590088) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 8560226083593100328986) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342687)) (node (node (lf 125905692565667) (lf 138001058463756) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 909801897425715208) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693613) (lf 828755801064947750) (lf 7315693613) (lf 7315693613)) (lf 119856968712216)))) (node (node (node (node (lf 1204357) (lf 8412697165899917639704) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 1130517865612050452) (lf 2617548809) (lf 2617548809)) (node (lf 44535388872717) (lf 666609715362562060) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666395640378834994) (lf 936839987327451174) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1433759) (lf 9150485875051465343020) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1130514568285077542) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 6051225691885624573972) (lf 1794259) (lf 1794259)) (node (lf 3252619) (lf 8191291225207982391364) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 8043645209526441345082) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 6124949611188743929864) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 828753600967917590) (lf 6241820701) (lf 6241820701)) (lf 3375425)) (node (node (lf 2080595991) (lf 123159932829786) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 828753600028393480) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608643239) (lf 1044931877552914464) (lf 128108608643239) (lf 128108608643239)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 1277980) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649251) (lf 1130531059885998102) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062962225558880396) (lf 693631314334793740) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056518695862450) (lf 855785096081817648) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 136350985551916) (lf 11879456909) (lf 11879456909)) (node (lf 105564995961004) (lf 138001058758704) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098995421161226388) (lf 6272631656766815633428) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260685) (lf 1071984262045827160) (lf 3260685) (lf 3260685))) (node (node (lf 84122707067016) (lf 123157785346106) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115691421881) (lf 7674512142180183867400) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690051161) (lf 936831191771381782) (lf 53332690051161) (lf 53332690051161)) (lf 3244363)) (node (node (lf 35736342732825) (lf 1130480481410842632) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964805) (lf 792708305905909768) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738633) (lf 6494001601647080685604) (lf 66527500738633) (lf 66527500738633)) (lf 3539325))) (node (node (node (lf 9740205143287027277828) (lf 8412634117704157593628) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 95119232770189) (lf 1130531060154433562) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 828753600296828940) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456441) (lf 8781695110963702595632) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403111059) (lf 119860189937736) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 1130511271360757822) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769417) (lf 747678907909849108) (lf 66526963769417) (lf 66526963769417)) (lf 3277079)) (node (node (lf 102815008792731) (lf 8043699260418551283784) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 6051225685288554807304) (lf 5033746499) (lf 5033746499)) (node (lf 827491) (lf 792718201510559770) (lf 827491) (lf 827491)) (lf 3277145)) (node (node (lf 11476967587) (lf 1130525561388253192) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 8560145008904202862600) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449894987) (lf 8560081973902582349860) (lf 7449894987) (lf 7449894987)) (lf 7379472332187444281368))) (node (node (node (lf 112711552868493) (lf 126454307012636) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1130496975964553252) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 936849886958714892) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941693) (lf 1044957171689521246) (lf 1941693) (lf 1941693))) (node (node (lf 117108525670547) (lf 123159932829786) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150619963546) (lf 138004682096710) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765561280206010400794) (lf 936830091722801172) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3457321)) (node (node (lf 15944730714125) (lf 8412697194487219961932) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 74772696530952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 125909316706469) (lf 90164651393056) (lf 125909316706469) (lf 125909316706469)) (lf 3375461)) (node (node (lf 1026915284114751620) (lf 1130514566540247052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107521091) (lf 8560226073697495678984) (lf 6107521091) (lf 6107521091)) (node (lf 15906480301) (lf 792724798580326438) (lf 15906480301) (lf 15906480301)) (lf 1245208)))) (node (node (node (node (lf 1597587) (lf 8043555121041219354652) (lf 1597587) (lf 1597587)) (node (lf 7046750217) (lf 1130488178931875862) (lf 7046750217) (lf 7046750217)) (node (lf 114912724082885) (lf 8191020978444014092300) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 8781587019075087368230) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 8265096202707324796972) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1130534359494672422) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 693635711173345300) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 114355115524166) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 8043681238323460374586) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691405471) (lf 8559919828922833928200) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034719) (lf 765694405930991638) (lf 53332690034719) (lf 53332690034719)) (lf 3547567)) (node (node (lf 6375596055) (lf 126458467762266) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 7674593206973476683784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365787996386) (lf 107756837699616) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 7527109337371195686940) (lf 11074084997) (lf 11074084997)) (node (lf 102266125508770) (lf 1130494776270176282) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465223) (lf 101164465258508) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 1044936280431722544) (lf 2040053) (lf 2040053))) (node (node (lf 14027202705) (lf 125356808634426) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1130517867491098672) (lf 1466419) (lf 1466419)) (node (lf 16510599378) (lf 7231862348601457147924) (lf 16510599378) (lf 16510599378)) (lf 3211535)) (node (node (lf 101165338624136) (lf 109964048269376) (lf 101165338624136) (lf 101165338624136)) (node (lf 141300197744817) (lf 5682272789415183171592) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332689952801) (lf 855768595756744730) (lf 53332689952801) (lf 53332689952801)) (lf 3178833)) (node (node (lf 53328528744465) (lf 137997836353544) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729796874311) (lf 8560081958509419560968) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835916005) (lf 8560036937906308562980) (lf 136904835916005) (lf 136904835916005)) (lf 3441023))) (node (node (node (lf 900803498022609028) (lf 8043735265026314502172) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390243469) (lf 138000118136864) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 828755799320117260) (lf 1712209) (lf 1712209)) (node (lf 1121531563521933496) (lf 936856486981271620) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161240211) (lf 136352864600136) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 138001460691006) (lf 1531963) (lf 1531963)) (node (lf 12691792317210304249880) (lf 765693306419363860) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3195163)) (node (node (lf 120409073885339) (lf 116561655005256) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 7231817306008113594376) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 855768596293861402) (lf 15369789603) (lf 15369789603)) (lf 3440987)) (node (node (lf 12013854883) (lf 1130484879725854732) (lf 12013854883) (lf 12013854883)) (node (lf 128106595131529) (lf 882780299661443080) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630363545496207402) (lf 101166076330020) (lf 1630363545496207402) (lf 1630363545496207402)) (lf 8486276976612030644248))) (node (node (node (lf 774704907479523460) (lf 112161729380396) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449485359) (lf 137999715713060) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 7674701295563557027852) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 25636487230) (lf 882809986475393086) (lf 25636487230) (lf 25636487230))) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107373) (lf 1130531063375659082) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 936830092259754004) (lf 120410684874907) (lf 120410684874907)) (lf 3260715)) (node (node (lf 86322065875085) (lf 123158993305676) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571876035) (lf 6493992579054663139336) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 792724797103849504) (lf 130307497435301) (lf 130307497435301)) (lf 3506533)) (node (node (lf 1368103) (lf 1130534357749841932) (lf 1368103) (lf 1368103)) (node (lf 981897982156300482) (lf 8781650052977196253192) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7449927727) (lf 882806693175001126) (lf 7449927727) (lf 7449927727)) (lf 8412553050711841521688)))) (node (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 7046832137) (lf 1130496975025029142) (lf 7046832137) (lf 7046832137)) (node (lf 112713566560397) (lf 7674521151578461880332) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 828759099868315690) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 9150539918246993887276) (lf 5435957261) (lf 5435957261)) (node (lf 4362477615) (lf 1130511270018580522) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 747678904554356756) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 122052099637318) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 8265060181606887161914) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144299262110) (lf 6051198663690790535176) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195727) (lf 792716003695263766) (lf 123710025195727) (lf 123710025195727)) (lf 3342661)) (node (node (lf 14966579355) (lf 136354475212896) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 6494019600652427411464) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365787996326) (lf 114354578571296) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 8043645193033766928412) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1130507970409906202) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 936825693675978764) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 7674728336952530599984) (lf 2040055) (lf 2040055))) (node (node (lf 1812111379) (lf 112163071557696) (lf 1812111379) (lf 1812111379)) (node (lf 102266595197074) (lf 1130534360165761072) (lf 102266595197074) (lf 102266595197074)) (node (lf 16510599318) (lf 8191093040436098662420) (lf 16510599318) (lf 16510599318)) (lf 3326223)) (node (node (lf 32437539397651) (lf 8265096213702441074752) (lf 32437539397651) (lf 32437539397651)) (node (lf 9445602264933595545776) (lf 6272568599774962565128) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600517664) (lf 84668301180954) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342673)) (node (node (lf 87046201075363972919820304) (lf 1130500272620437512) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729259986953) (lf 936849886690279432) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 7453250307880231714852) (lf 136355080093924) (lf 136355080093924)) (lf 85772107743256))) (node (node (node (lf 1155085) (lf 8412697168098940895260) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 138001863180320) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396576851988690042896) (lf 765688908372852748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 208914994790492) (lf 127555697705030) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 46730922074131) (lf 125358016593996) (lf 46730922074131) (lf 46730922074131)) (node (lf 1414164371814629402) (lf 138001863196740) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103972048137830297449857048) (lf 792714904183635988) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3391773)) (node (node (lf 981871590655615122) (lf 126457259802696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1613893) (lf 693629115311538184) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 84668301492250) (lf 1876069) (lf 1876069)) (lf 3211615)) (node (node (lf 8338730055520019054755) (lf 1130493675819008012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127556839309448) (lf 74772696842248) (lf 127556839309448) (lf 127556839309448)) (node (lf 893029) (lf 90165859631140) (lf 893029) (lf 893029)) (lf 105563317338136))) (node (node (node (lf 647185) (lf 125355869110316) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 1130534359360454692) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 936825693676290060) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 936853182003937342) (lf 17249018049) (lf 17249018049))) (node (node (lf 954846693886673028) (lf 126459138850916) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12684992669) (lf 138004682096728) (lf 12684992669) (lf 12684992669)) (node (lf 6510321755) (lf 7010456384819777716246) (lf 6510321755) (lf 6510321755)) (lf 3424567)) (node (node (lf 103364630364300) (lf 136353133035596) (lf 103364630364300) (lf 103364630364300)) (node (lf 117111747322053) (lf 738665110377365512) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 91265370996768) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391851)) (node (node (lf 6912598055) (lf 1130493676355878932) (lf 6912598055) (lf 6912598055)) (node (lf 119860459299010) (lf 666609712812425228) (lf 119860459299010) (lf 119860459299010)) (node (lf 16040902862) (lf 101166210547750) (lf 16040902862) (lf 16040902862)) (lf 8265006119719660945432))))))
set_option maxRecDepth 524288 in
private def p33061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a6455d8ab502d6139412088169f6b3eec2e8827714f2298c5228af5014e111c7da8f79022228327ddc66502fe196c4f18a6f1472295c5518aa9048605ac27288169f5f06840fa8faf143d1a2e1498f470d153ee633286610cba0d1c18d4fb78f1e1b324a5c5f512951bee04386bd054e1a4e34986fa9f63073401e81ea9ecb1e7c3644f5b810e3d3e7ad869e8d171a2c14982028d17199433182931e9e099479d865b0022005400c8f6f1f6602240488185034a01dc200817d02ce1a2c0d08f648d1700547b7801104fa3ec43458fb50ba22ad236dc7850db53ed610c85d115863dac4e3468b94e228d45298a7d14f20304053868a9f670a4c7b84fb1852619741918faf8032196c04881a1080217445134f65943e295c54c8a3915522a8c053827701821a2e223868a9e9f19747d74f3b8cca198c32e8f4f1e763e741498f6504ca3ebe0ea82389f5b16041d44fab9f261b8a7d4c65d06660c6a7cecf3b14fe3e747a686250c362a5c10789d3159a3e960198055025612f27d0c28f06453d9632e8f6506353cee7ce8f4d1e9e093c12b803d155a2afc1388f3b030a06940d0819d160628c45288a6b1eaa029c0438f49152e084c4e98055021e3e127bdc29306453cee79d81671efa29447ce8f4f04ae2afc01e8f4d1e922a5c10989d3159a01540968a6b02d2285279dcf3b14d53d7e2dc81f09e773e944e98fa1021e3e747a78257157e029c7af865d06363dec192812b037628c43718f3b1f4f1a1c36481069f4b3e747a78f7105262a5c12b8fa384262afa7d0cf9d007a3d3402a4f9d93ee3d3c7cd8a6b01360a2433286631f3a2ab41358fa11f4606940d0819d160628c45288fa7021e045c0888fa49f4f3d547af8f85010e09e41018a969f473d3c7cd82890cba3e8a7d2ca1513a601047894fa19e9e3e6c144865d1f423e8e7b2831e9f4327dc7a78a6b002a3dbc528816b1f3a2ab4332866304d6073454b82790032026c7af865b012206940d08401160628c457c8f5501821a2e272868a9f3f1e8436b4f9d93ee3d3c7cd8a6b01363d7c144823b0cba196c122823914fe005400c80291ede29440b580630d521a1c36a8f9d063e02440d281a108022c0c5188af9018213940a44f9d9e9e3d947cdc6650cc61974134826d051e3e5a7ccc26d1f2f073c11c4f958806196c20f841b15de2b9457e843706960eb47c88b03089e14ac2968ef09f271e7c3904f91886e064c7c7c0870d723e36347872507413e2e3d086b68d17052436b868b1f131adc0434f878dc606f27c2c0c11ee93e0e0dd8f81810e3dfe7ad86e29efb197432d81609ef71994330865d06360c8c14483469ef303047bbc0871eeb1ae47b9c68f0d9a041a7b8c65d06453dbe0ce8f369edb031c0864f6b825a01527b4c6e51ea71e843614f4f9e9e19741918f5305260a2454b8abf041a07b453f4f678f661e227b2c333159907d632e81f49ec7106c1fe4f3b8176030479d477f8f4e1dfa7b0c65d0cb63d720fac28f046907b60f6801103e93d7e0c2865d0cb6061c0c48a5114623d7606781649eb71e7c35a4f5982ce05a40b58a1513ee3d5e01d80769eab110c5774f539e9a3d441498289152e2afc10989d3159a3d0c02a812b06393d4632e83231e9f06940d08eed8c4a3bb27a6c65d1e97022404583229e930a4c7a3c1cd04053d1614981cd04093d0e33186230c2600dc01c857c9e8319dc76086449e7f004c00c81ea9e7b00e47734f3b9e6e294279cc6770d3b1ec434e87a38f46197a79bc65d0cb6059218ec6250c3612f218dc31d011e0c6a380c63b06fe12aa34dc69b0e013cd631d86549e67075c0ec862e9e630bf478e46998c6e16ec329464989461d2432486990f353cbe03684309e5b050c0ba4f239e461c0a795cf0100351c3e34e870f06553ca619582c70e1e1bf63d986fc9e4f18ec24380f309591e363c6860e8e8b1e5c3a246d38d321b4a384c7590eda1c22792c7410ea71ecc3a94f238f661e4234bc6970dfe0b1a790c65d05da0bbc15d82329e3f005400b855c9e3b01b40bf4769851e08c229ec28d046511f629e87950f2e1da2239c473011a11f278dc00f002e0e5278cc1d1039e3c3a78bc2ed1e1e073c78ac28f046509360e7824d04613c4e05980549e2303e400a81f085e3197417b82f09e1f19741784f0d8112023429546578c7e195a785c2fb0ce13c263938f078f0a1b3a782c6330ad23c0e32f87730f2e1ea2780c1d103a618ba77fc44f08013bf631f86529df7114c04a46598cfe196277cc63d0cad118621a84608ebb1e7c3ae4ef787b2016277ac0b300b13bce1eb80589de30e8422e87211ddf1e7c39b4eed8c3612ea25fc4bf0c3e12e2775c6610a95150e2a186709dd3271c27289ce9dc70d4c7714ee7816a0f5402c4ee5816a0f5402b4ee3882e11241fc4ee18cbe0ca43d287a70e213b7e26986489dbb0bfc33846178c4a185c76dc2fd0ce13b6628183eb0bc23b5e2748ed58cbe1d4c769c7b30f453b460ea82309d9f18c432385651d9b1e4c3b8c7a70ee13b2e31286171d9317bc3384ec78a060fac277447189fe13aa234c46908e20252762c6310b3a16842d185f31d87191c33b8ec18f223afe3d987b09d7b035c0af4ebb8c52187c2ce85971d730a541014eb78c62192275ac48b091a006a759c2b9060a0b72758c1d5051a082a322c6310c89) (ReplayFast.packedGroup 6 0x1abc11a823b20ab007c0315039818242d2364d0a7022e02840c282c3147e0304364816720a91b2616181050d913e9e082865d064a0c6c85b82c320d21b263648fa7003e008c4f48a751fc2084c84a4fa7a14e28fc0608117014206140278fa70d3d3ff6047865d038a072c81c46c987563ff456a86c9159e0f2456b4ffd879a2b5a364d0a7147e030408b80a1030a024404481070d921e7c35486e3217a06f429684750806108c7fe89e8a17b02240b4816b140e27a401d90bb884601e2834d0a70cba0c6c1618a3f0182045c050818502ce41a485cd053037941a633290a702fe197418d82c3147e030408b8185020e1b243cf869f20d22b5c1d5852d0122022429d8ad5079211d42118acea0d31994853817f0cba0c6c08281a70a26045c050804f0046084c8349094a16f0c9432e831b06162a2285ac14721673dcc36c50af803e42ba858c5810c1142be0b58062a15b2ab483f8a7ea157182455f5069811e41a453e81a5058629d2854c27b04e22ac2817c01f004227848178a009f5b0a0c556420b9f5a082a853c19f20b942960478f46a1470ecc1d150a18b02081284fc53708c54276048808f0b26182284dc4471ea93dfe0438f7f03814266044808f0565425e21f8086a12b2ac41618a209f173edc36c4765801a021c7c586888df31d9437c4a718cba29c47cb8a98a127424c528507f839e41fa849c2db155942462008ab48e3b1e3c38e508f839e09a2846c0c7201d422e3868728a1130ccc15950878cba092411a5085851618127edcfdb010d420e0e781ea9ddf021c2318eef0d693fb60c28f7d1fd9420654c82db1561279e0b3816b1fc2279a83fc65d048a08da80ac041202941f616d8146a0f3026483c507b803e00844ff89d71fc2281283cc063009e41de35186aca0eb0b6c114507385120c7a827d04f010d191e3188646a0e33cdc0648182a0df0a1411c50638cba418a382c7a70e0941b639f906b8e1a1aca358c6f90eca1ac2834c0af04ae0ab2833c28705653f8605782571fc141963ca8712a0c707541468238a0c30ecc520505f9ec20c7282ecf611dd9416e1438202a0b3191c82bc65f0f261e9c3d250558376414e7b986e68ddf1e1c377504d8c36189425b4f4f810e3d3c0274a2ba09a28aa828cf81037d413e3c286baa09b413450c81231365413608d8119136d28ae5158a67022e2732525c5351495412e14590288c9318c424084cd0a021922824c2871e8d411e1068a74a08b3dcc37a50438a9614aa820c68f150540fe3da87558f4e1d5281ec647058a0854194470f8a2612ea381c70f0e051e563cb87948d7b1af4043503b947e3d8451147438f4e1d0a81cc239153940de2c085fea06b2b4c2208adca067197411b8235002a023c79b4f6183363d82817c65b0cba40ba818c65b0cba007c01089e9140e40be064817702c540b615c830d05bd40ae14b9029889a18123d8c7b30f6219e2361c6c30f421a82813ca390ba22912774cee9136940962298604a013402414d8fb8a047113404a5021a01a0c8a80fc1a1064540760ce8322a03708645365019815a3f6280bc2970c0940460648f6ea013402414d90110d1d40560e681eaa02702247ab49fba02627ec4eb816913b527ee0b8816b13f5404e4fe8a3302de2772804d00920230a5c7a8500f83420432806c0910c09402e2198604a0133cec0fb86230c3617d42d088ac9fdb3fb450b81871431401e0c28a57030e062451c8f61143d40162e88a629fdf021c7c586f28de31e7c3784feb9fde3fac4f15003815a0152800c445087610cc7f88fd29fff196c1fe8ff108063ff600f80649feb083410989b89fdf090c11f8a6e8d0f19740d0831b1e9a0c8c19280930d0e029c04e8fef13ba00cc7c1c12b00a9284637386a38f1e1a8a343cf610d0e3e0c0958a109f073d84086800f00aa284610989b48d0f2844086800f018e01547c186870dc63fd47fe821313613ff67fe811d023e27327fec213136e05a40dd4a11821e04ac0948f830d0e1b8c5088ff5842626da508c65b037607040b4852d142214ac29a8a129f0709dc35a8087088a084c4e2468f9e7609dc345865d1ff23fd434781a11ec228dc18d832314aa0c94049828f030e2a047fe810d021e04a450081691f053ff632d801708023fea347c68b1fea2874347818914a93fd60538a548d1f1a2c50e8f3b1ff209dc04386b90d1e1b3452a8ff502322a4a7facff5020d3fee2e88a8e9ff311145464ff5817603047fa4ff78f661c0a7facf6f146d3fce04883229fe3196c1fe89ed08362ba27f7c0a7014626da7f6c189031e28ca7f5c23d13bd3fa6547858915cd1aae3d086aa9fcf28dc2c48a429da7183c32f8ed30f113f96318869d8d3a19e27b3c5650c1e3d9c3b74fe381623f8601e80769fbf1e843794fdd830e05ac04380651fb71ad43cf86a89fb300cc03b4fd78cca3f5402b812702f93f563328033006a06027e4c4491f913f4e220844515cd1a5639480870d2a1afa7e8c6b9010d3f3e3c787249f9b2acc7e5c5891f8d3f2632d8f629f8f0d3c1d44fc58b120e8a7e1c01504713f0614782389f5f1114559468b9e761a2c7d74fbf806e3bda7dec0ab08761bea7ddc03500a93ed622480949f5f3e6c0fa82930cca197432d8f4d0646080c0488185034a06740088019039a05fc2008faf1f6a296451d89e514e2)) (q (ReplayFast.packedGroup 6 0x429485584ab06f2100400d842d038a404c006823b069e08a455150ab818e0402509ca150ce6284a852c0910112196c1fe807913de13944fa49eb8096418c8608fad1eaa061404780430076432c4f550058096418c8608fad1eaa0614048808f0cb629ac52b90cb200a297c1a98400a13b429402541e38096418c7aa818521823eb404386b50f3e1b8c84e90c5219e2ab45518a57217a078c81cd0392155078e1a786b70f421cb434486b50f3e1c647aa8a050096418c044816702d23f845018a6f0076008c85d8079153e100c1d983f106da05040f1800ca19f430484e90c50096418c7aa81851f5a021c35b87a10de60b6c86882290476433a868c04b011e071410150cf940a4336044808f0561432602590631eaa06148608fad010e1ae43c78725011e4322865c0870d721e3c39283b3069643261d190c78b020822862c04b20c6429c861d02714a142ee04490baa073429c02590631472061481c50bd8096418c52b90a7147206144f1816b0ce62aa481cc1a3143e045c81c8305037542ae3398aa89f5b09ec7d6509d8122196c20080192139428635c878f0e4a0d2400c83b321420e8a84ec04b2123023c1014f55a182012c83190a7030a111422184371fa629445568f3b16062bf47e48add034627dc16d8a6b146205ac08b90389ddf14dc7774abd8d461cea502c04b214e0614048808f1eaa28ec5028ab1034206943458a5914422aec304909d022e03042c08abd15660efc22181071e120e9a502cf550122023c5028faf0c0a2afa41ac16b106928167aa8a0515650fbe16d800907de0532502c04b20c63d5454c827b030a021c35c878f0e4a024432d8a05157a0efc85583a306920d3c84850ab8122023c2c08583215528168538f551476012c8318a9905b606143328663213a2afc52c86731576068c51081172072059c0b4816b140a2794852826520253d56048808f0c0a3d52851c695074d3d567aa8a6b00963d5434590630d92061452b85d10d1e021c35c878f0e4a428a830c34906a641841d050a38d1e024432d85f514c61004530834906a60e8c1d98a5e9eab1984332804b0122023c302868b0686418c32e8f5505422454112830d15393d5602590630122023c302868b0d9219843328343214e06147aa865d0df624542fc909315b93d56193804b04323d527e9cfd315de10f457c506995b2068c5114fa78d6a021a7c8c32705b6220a7aad0a514e91b2685482751539012e048808f0c0a1b240d0804b03f307e41408283151107e654b827f15b9012e7d386c9034207e4047865d00962a5c5358add16063d545568239039e083c53f4f55a14e29440c28f55010e1adc3d086f30dae0244044865b05b6072c114823b1eb2051c0a580090002139457c83fd08022bbc20183531fba2b944fb83b31f923e4457e404b9f4e07e40258a9520d211145765069a0d22aa40c280910cb6021c35c878f0e4a174457a840115da0d241a9858921462b8a834c08f0cba08e40e7820f14f9012e36481a120d2012c85e8673151142f60478213041e29c2025d069214e012c85bca37042628ea834c4471f4e429c0c280910cb641a451b90b7204e021c20086b91fce290c1a483530f1e290439290a2a16f429c857d07f041e28d2834c6c9034241a43398a5ca0d3111c7d38185010e012c35a879f0d521b240d08673011e197454e8235210e08ec85789e8a05719cc54e404b888e3e9c0c280870d721e3c39286b50f3e1aa436481a10122196c81583fd0802100c1a4906906a6115c7e490b7217a012c4f6816b1ffd42f654589e1004a05ac032404b8b120e8c02583b31fba27aa85bca5514c2297c2c490a2a0d3024432d86c90342111c0c28087205610041a486b90f1e1c948348a5514ca29841dc8fc4a0d31b2432d80910342111c0c2808720560ff420186b50f3e1cdc3398ad515a214dc1dc845ca05719cc7dcc5d115a53e9e04780a1014602640528a6b14b2277453290871f92401452b46c99dda07e60fc81a3143a07f40d181f9143a084c51090c1214e285c0d28a23041e286c83f8a1f05b6197449a86230c361682347c44514c107e60fc868f0d92069452e478b8f4e1e2c307468f85861a3a525c1cb05b6279e11d82288d930414776468f83f229520fdc65b0cba0c3448741f99f4e1b240fc81fb1f522a1a0fdc6c91f4e07e4048808f15063ee4302868e83f3069405090a7030a024432d89e714961b9c374878f0f0a1a3436686bb2056084c0fd81f914762aec0608087001a10fc1a49090a057045c0c28001020d292e4f38117014206140e08a4b0d9e1e1435d81a50142061410981fb157614dc0438ab71f5e40ac55f4a4b830a028408b81c1034a429c8348a4b149941a60c290458182041a7c2c23b2025279e0d28fa91592279c1078a7293cf429c51e811701420614048907f13ce2a6c0dd8f8504f21ba40438785087210fc22186af1ffe2b0a364d0a71f4e045c0508185011e1b2451b8a89018241a44f090bd02ce05a45009013047642dc540827b05b6430c7f08a6d0392411411450c395122a0413d823b030a2a0c8608a971ff21bea860c091217f023c30250b7a10e093c85b50bda0d227848538a37022e0614047865d20720b6c5408239210e073c85bd01b150541a68538a371f4e045c0508185011e19740b581bb20721ba416d87851502) (ReplayFast.packedGroup 6 0x1e3c39286b70f421b5c82683ef220a43ea881d04d2206282457c5103951609ec0c880870d721e3c39286b70f421b5c82683ef220a43ec14590f6a1f72b8c1d083a9077a16043048afe95c7112c2298afc95170644826865b0cba2b8c227840100322a2c41e9063202608e414290c7088a3e8a41ec65b089e10041a980030a560ff418181390cca19845508a9f088a10dc1d98aad154a3f2481c846b13c605fc1458a57068605ac54c832710792a2e32d844f08020d4c1a480190606197487d9063202608e40fc8285010e1ae43c787251f46431c1d083a90766162454550fb8cb6113c20083491542441c392878f0d72021c13790391f592b8e8268ae31fa643ec1418191010e1ae43c787252206418c5518aa12213418c1a7910787420ef4553510587720e82881d0fb0506064487e83e7218e0a0c0c890e5a1ca440654782131569439604386b90f1e1c941a789df21ca0e8287fc65d0472073c80d50e5877a2a4a4efc34f010e1ae43c7872521c90f9e043865d050a41fc8438235047208ec0e289df07ce2b9a871c0b70a950f9e35b87a10d121ad43cf86a914ee27b401183e693bf021c35b87a10d121ad43cf86a913be008c1078a8f13c20d3c87149df8d6e1e8434486b50f3e1aa453c89df069e007c871d0e300c543f61418191010e1ae43c7872515462a047e58aa0a1f741345718af91fa62ab4831830303f2064404386b90f1e1c9457790f9869e43de1d090f5877a2bfa879caad20c62a5c10790ac95c7114c57190f1852a1812571ca0921d22b8c8768ae7154210d47c28ae8a1db10f421b8aa31f0a2bc2874c27504fe2a0a571ca090322021c35c878f0e4a2b8c863ca8d1603084c5594ae388a6294c1a783a9074216041de860905222a9a504c4532109002e504819105b6002a504c099014a2822005cb0304fa43a45768445010e1ae43c7872521da431c55d85f5010e1ae43c787250d6e1e8437983a3043e0864005834b160229f41148ae3039a15d4022823b03dd431e8748b0315da111413e80870d6a1e7c35c878f0e4a43b439b8003050e434c57d90f1218e4312878c65b069243be1ff840308bd43b65818aed088a2a54875c589074d43a632d8aed07660ee45718ee315f5421e1429086a1cf1e3c3928fcaa1cb16241d443e7a19e018c1f390e38282003286ec23f21b9438604386b50f3e1cdc35c878f0e4a437e32d83b908be100c1d0834907fd43760f190cea1b7434c5325041a0822a1a86ccad1063e0ccc56050d786a643560578430a1a71124868c0b701292b7679d8adc9f473e8c54b50cf803e019a865c08d0565432621a834f218b0ee41d150b380063dc2853c5810c0142964f78269214308fc7c8509d87720e9a83ec009074141ee14b8322a073114430250138cba0a4411c80190cb611442004fa984de18127c2c44d1eab0a443024a538cba2a8c831829104722a3c0e78a13841e29e2504c9f51f922bea025c9f71f922bf2001c003014202644ee80a514ca3f24531804b20c6295c86089e78ba229aa001d0a70006279c52149f985b605324f3c9f914264304001809113ce28165778a611fa610ec0b58ff093cf2824025800313f206945298a05030a021c35b87a10de6279a776cfa91535279e56882db13cd2b3e5358add1eb20b6c11d814d000e08a235fc6bf010d29be51684e5144d284e0d181a50006012c831818514c2289450980c1022e42ca529ca5304f62b42529d0631541284e5128aa115a2030483e4a0b8f1e1a324fecfad13f9279e0b38a6102d205ac50589ed1fc2404c4f38a769413012c8318003154127e64fc8a05214e069c7d48003158127e600181a121822bb456889eb8ce62bba001c0032182012c83189f9034a27aa4fcc9f91dd927f654e827d15b927e600190c10096418c0d089eb953a2b747dc804b20c63d540c2800321822b7454e827d010e0244047865b080242841a98ace8007012c86090631eaa06147d6808700063d54860804b214e0244047865b218a100485083531481000e02590631eaa06148608fad010e1ad43cf86e3000627ac556903914ad27ae001804b20c63d540c290c11f5a021c35b87a10de61b5c5028089011e0b6c0a38007045208ec15841e388060ff2001d0a70096418c7aa818521823eb404386b70f421bcc36b8089011e059c00181e313f627ac16d90cb029a001c05f8229141208ec01f807693d7295c0b48a0283c7000c0b381e30096418c7aa818521823eb404386b70f421bcc36b808913f20b6c84e814d214a002400389eb045208ec03b90c9077227c24fcc16703c6012c8318f55030a43047d680870d6a1e7c39b869f140a02245528a57077205ac4f18fe1007601e45378403004611740d8804e8007059c02590631eaa06148608fad010e1adc3d086f3140a0a6c0a1909d214a27e4001802320f629bc4ef8f85045127e6025906321823eb47aa8185010e1adc3d086f302861ae43c7909d214a05040b386cd1426068c52989f9143227f485ec113020d27e60b490bb13f1294e0259063030a433c85d89dd14ae42f452950cf943e276450d90bda026279e0e489e6a177045c08350a582d6295c5299005839209041144a13a1823d54853804b20c606147d6808703c6050c0a081670d6e1e84379868906060244309865b0cc618940d3900502d205ac50980c713d6))) (q (q (ReplayFast.packedGroup 6 0x1e3c36b8725074204f60c8804b00120d3c0a682db14a5012e001904d009604f404b80a10146029452e8a59051229940a0c44b012904f6826813d22662b5c14990250d1504f609e814115ae44cc30d8625151a298455984bd030e1a1c560513395ae44c6001865d225f0a2419141418282012c56e901715ad3ea680b8adc9dd7196c775852a95af04f40258ad0827b0504025813d1f5243c456e868b088a2ac456b8a5d04ee0ef40c38123225b021c35a86b90f3e1e3c34f87252257013c892c00507413ea609e814100963ea456e84452242401c392878f0d72021c0c38a5904262952880c58922093ea60a0804b2256050409e91251f52440421e904d0cb6000c295804b027219943318605052e0a4456a8ab115a62a747e483fd13d209a40bf8a5d08d605ac11f8814a2030504025910122570ef480b8ad6a20304f40a0912b010e1ae43c7872507420d241a79127220144ae02581870c0a0a5c52e51258cb6413400181410a5614b40258437077244948788add08c61cec3c78725225317d41d35125877204f432d904d00060504295852d0096448c56e85f52249448e302829721c72a24868c213156104f632d904d0006050429590d10279436e32e818706462972868c0030cc2438c7f849e7815e3fc21fbc581224504f60a0804b0006421456e844507ee434489087250f1e1ae40438187027a298c52e828921b504f60258141210a2b74222800307ee434489087250f1e1ae4043813d030e1c843cf86a907c6279c572801f07d60192890c44522420d241a791271fd22bcc1d351278cb61002868c26f050243445485121888a0e841d483bd0b122a4a1fbc04b0282421456e84450cb64134001852b0a5a0ee489083f722521624893827d010e061c52a51298282413432d80030a5614b4025908515ba0ee489251278cb619747f4858908022a0400c906ea24b1114891d0d9074d0fde222865b0d6a1ae43cf878f0e6e1c9422e83a1074e100c1a483f71fd144861dc804b0282421456e84450cb64134001852b0a5a0d3c1d090d98e421e7c39b84628283012c826845302822b4486c911f95661a2c889c2131519436600180930cba012c86c814180964134229844b02822b548898ab70d1644761098a90a227000c049865d00964134225814115aa0c7c1998ac48283012c826845315ba113c0a09113223a1a2c7dc511da09a114c889804b15ba050422785d12201446e04391198d721e3c3929117877244561a783a0a227012c8268141089e024c001865d22262b4c18f83331585444e8268453009605162e88adc82834134229804b02820514831868b1539051682684530282012c56e844f0866188c30d85a121ca05142fa91058cba24d2872d0e5200f09dc1408a829ddb2a641f3c21315010506025814120c63bb454e4141809641342298add089e112c21986230c3616840a0903715360f9c8438a8105023f2c803869487cf0f9c0c389dc9537198c02f8409085a2a6a81bc65d206d2a6e32e85f51241050602584330126000c32e8145028644140a083e7210e2a7418f833315350f9e025904d08a62b74227843313c60f9c4f05105809641342298add089e10cc5518a8f07cf0a041f34141803e0d3c20480650d5a1e3c392910480970504050804b14c10a662258ae8809705040508099014a27740518a5915ca0b6c04b8003008e196c311861b0cba0a647f8908513ce012c2d08fc907fa2a4420f858915c20f7448c4ff1850e025214cd04d089e0a624f3d08513ce298a7cacaf10ba22bf2572ca57210e2772545c9f1210e2a9241acaad210e27da14cc141014a0264051904d08962b8c5788ab713e2421c2e88aa48283413454582db0532113c0a0883515ca43c42fc8aee960310ec8788aee95cb41342278a8d15ca42145804ae5889e04e4332865d15de10ec7f8805f140a05fc41d48358282413414c844f15160b6c13d8445086e20d4878891b8cb6113c2008353000614ac1fe82db0cba4214572846b15c2246a572ca9104262ada41ac65b209a113c2008353000614ac1fe81390cca19745728f9500962bf41d9846b14d605fc41a41418cb641340018299089e14ac296840106a60d241fe8403151609ec0c880870d6a1ae43cf878f0d521cdc392911315be00940a08a8d1ffe2acc86a8ff1047e019a86ac3c508b93ffe32d840106a60ff4331828721a6435404a41418532196c826844f08020d4c001852b07fa100c1a48a8b04f6064404386b50f3e1cdc35c878f0e4a444c56f80250d6e1e8434486a90a5a072c00681411ffe2bac1e6845ca2270e84570c3bd07662b8214cc29922222b9c1f68298a22310f421b8fd315e240a414582952201443e1098a8ea20f28440e0429995160a64883910d8ba22b9a883c299209a3b5c57790f1220d442e1438604a20f41345468aef16020a2c76b860515dd3b5e2298aee85332a2c13d8191010e1ae43c787250d6e1e8416d904d0a260a642e889ad15e60d441d04af3877a2bca1a8c6d700120d440a385050b923b5a881c08d01260ac281bcfe912690a668268299206e2be487bc45321e140de545827b0322021c35c878f0e4a1adc3d086d707de441c14a90f68533440c8808a8b04f6064404386b90f1e1c9435b87a10dae088c181904d07de441457190fb053240dc1d45107951609ec0c880870d72) (ReplayFast.packedGroup 6 0x2aa4864844f15451a1e04980030cba114c56f809300061974191845100161cbc85480870d721e3c39283b90d0e4454569472f88a2284c83183b90e5d284e02586230c36284c2d08af31ee3064456e89978cb617d44cb4af38126000c32e83230016284c7b88af30446021c30d86230b42012c7ff900704262a545448a97089e0b6c88c9036a00f186c31185a10cb619745419081157e16244944fff80163ffc1098a890ce62a5a7ffcab10ce62afa7b8c1f9200e3e72579c00b012619745098eed0472006404386b50d721e7c3c787370e4a2bcc87290f915f12bce1dc865b21dd284e04980030cba114c5098adf864629da509cadf14252bae34f879f0e420e8256fc00301263dc2509c4510016438c394c3b9001643a4394472f80162a6454e82750e531a1c043400b80061ca4143800b08661cbc509860521362b5e5028aec94271cbc2198287087a27e486990851fa527e67ff8af08e5f10cc21b84351ffe2b9a005c729050e000c5098729050e000c32e832300161cbc39482870532181456b4299853227e4568867315d927e6577844d15d1002e394828700061974191872f0e520a1c831800315d618144fe80870d721e3c392909320d627e40058fff15be2bcc1a785d121f541ae39482870e5e2bac30280030ce6025405b8afc95d71cbc394906320d6436c4fe808715d62b542258ad895d71cbc86d872920c62bac005844b089e2b8c2e88af0a1b7114c2268afaa1272a7456a8add21a63ee2835c51320991cbe394828700061cbc509c19121b51cbe397872900060a1c7b8472f8e5e1ca450990f115af418c0018aef1ffe44345504a138e5e1ca483180030772284c4fe808713f22a7456e85d11ffe2b4a4fcc6b90f1e1c9435b87a10dae1ca402580031ffe0e8456f800913f1002e5818aa90016174457a4a13a2161ca2113c513044e3bba397c729050e000c32e83230e5e2b4439490630e5e012c32d865d13d72a8416d892a8e5f27ac394804b07722b5c0c88a7715ba113c569834f226e284c3974ad78e52418c4f589fd15ad2bae8318aa9089e2b7e35c878f0e4a418c8848aa295af0ee439480870d72284e3c78725050e08242c083a693d71ca4831804b08a6114453b89eb15a226ac5508ae705b609ec04385cd0ba61adc3d086d70e5a052c0a683ef14260fc253bc19103262b62113c4570cc214dc2a4822693d71144229872920c629dc4f5808714ba09ec52b4a7788ae1ca4831804b0cc215244f58087044e14dc56c827b1551089e32d865d124e089c1878a9c93d71ca414390a7027b1ae43c787250d6e1e8436b90c9218a04f45694729800619748978728931f14dc4c7491780060a2432e831f0666296a394c91700961ca48428ad115ba2a2432d86230c3644ca394c729122e2b54544804b0cb6188c30d844d15a216848358adc922f1ca453b843313d6421448b8a058cb610cc001852b009604e43328fd315d20ff47e48ee308d605fc56f8a0515d60f2442249178cb610cc001852b009604e432e84451fa62bf41fe90d31dc611ac1428ae12126245a4f5cad721362c0c22289ea95af10cc8424a7783221ca48269135210a07e404386b90f1e1c9456b9121151a413439491350322000c84281f9010e1ae43c7872515ae448435a879f0dc6196c295852d14c22bac09181bd041e059c0b58a771fc227b256bcaef21ea2b5a89ac04b0cb6188c30d844b08a62b8c14c8a912267168483550d9816e3b5a835c589132d2b3e567814a9427144406280c31da51ca68358a1315121ca4001865b226614ac842852d15a20ee486c8a4aa267012c229844f15a22b745698589069e432489b91178e4643f63d0872c9427284c835c433086e10ec8428aee94271ca422b80030cb6198450990429daf0a1404a4a4b87722b5a509c1910e52114c22781f9010e1ae43c7872514262a3488b8a8e9427064404386b70f421cb437986b50f3e1aa422780930096197450983b91dae2b9c52583f10ba200148994a138322021c35b87a10e5a1bcc36b8453089e012c5098ae7149641ac1f84a138322021c35c878f0e4a1adc3d086d70096284c16d90f3a0fa0532509c191010e1ae43c7872521e643f42c4907f2192284a394c72915a244d4394908513d544d6394913515a1101e2038ed2a26f17441f88a9d0812421c4f451358e52012c89a89eb93d62bb289ac1910866024c32e845115ce2a3413f80870d6a1adc3cf87a10d521b5c379872d14960fc400283ef22672a84843823513da08ec0334a4b84fe0234201840508122b7c4f69087007e2a84525807aa0d706441f78aa1041e41fc53b4729886e0ee4394908503f244cc56c819320d544ce394908503f20ee421b819120d7021c35c878f0e4a2b5a7f4ca81210e278256bc3a1074e0d241a791271fd22be2394c3b9086e1ca456c8a8903262b5c56e81f90b12428a56bc093086e012c2288ad3069e2b5c85390c895af1c8c39287a10f1e1cb435c83f1010e102413c8a5393d2421c54e4729886e115c0c8872903f2115404386b90f1e1c9435b87a10dae1ad43cf87370d3e06441dc84370096196c1d083a70692001400483ff009e05340a4840305b6117487981b10b122952394c4510322024c1dc84370cba1a1c043827b04fe294c540834f210e08d41d089e104761ca4204906b219d1a1e35b86b90f42)) (q (ReplayFast.packedGroup 6 0x28dc48d9027089e245a48dc007215d245e0038a510ce6293209ec0070006199432d865d0516412c502813d147e2b547be81650192246c003903b147e196c32e800302ca03245038113206210cc2288ad315a20d3c48b413d8516181482580070c36189422989e9027a1b3e3678a4693d3001c5218f61144a27c41618a8c827b001c22984510c36189409e8a450d9f3d84260413d93d2418c0038453033210cc8258a050516000c32d865d027a3d840b280150176032410285812192012c393827b0f0a287c50186cf217904f64f49063000e114c0cc8433209628141458a3904f604f24f4c00708a2284c54789e91489284e0038453033210cc14580030cb619745098165002a08e4516827b149709fc5404a2d869e0ee48258a051f1d284e0038453033210cc8258a05051628dc13f813c941f3df40b280c91237246c04a4a058142029453249f9a17a283a4f8c0070006196c32e8a4313d7059400a905a93d33d844d5c2c3144d246e0578182922f0ee4450caeb009d1ca67c9869e880f001c001865b0cba28fc54e8fc302c906660ca8199145a3d84526413da14e012e34a90c8800f000c0258007012e028c052813d0e522adc203883d852e408a394c13d000e028448b413d800e028c050813d14b11a2e7dc8adc827b000c025800701460264052813d0d16025c3948ff108964132394c7290006012c00380a30132029409e868b107a27a456e8fc91f7120f632e865b00961ca416d813d0c46186c2d08929027a17d40fe8a968e53001c05180a114b2001c04c80a115c91a2e32d86230c36197455b8ad515fa2a2c16d867315f617442fa8af11252113c4fc85a0827b04f42269085000e174e05180a114b104f600380a50146025c0018ab70516030e04a800b88a64132003c00b000e030c09e8f3b0d16078c1098ff8827b030c0038433202d030e003800b0096199432d86610cba04f42e981e301860b6c2fc834314d60f9e193890e8187001c2e9909b01862b741f38ad88ba7001c2e982952015174e2e9872915a1174e41e85d3027a001c219804b0272000c332865b087a110c4508ad915a614ac52e8fc91dc60ff4235817f13d22b840b588449143001c221843d0186002c02582db1142246c88848a18446199432d86630cba2bd47e4826913ea08fc442483d827a030c56a8ae9000e10cc87880c3087a110c578891b15f5174e00585d3156107ee18581fa827b001c061800b027a426c0f183f7088a2b5a396c32703f50fde556906304262a5a1f3c4451409078e7d78abe827b001c09e8a9d1542110c876883d155104f62198f54800f002c0f1800707ce1a2c09e43e7800e0a5c85940078e5a001c06183f703c6002c1f390630d92021c35a879f0d52196c4508ad515ba17445698fc9089243744f448a195be1cb2397c5f507511cb61f39063153a1ca600585d38096052e332866106160d0c0fd400781860fdc0f1800b07ce418c36480870d6e1e8437986d7052a174c0038ad5089a18242c9821f15b5001e14a80c300960b6c0a6814b000e02fc0b38229047608fc11e9029141e27c453d90f10082023403b45d3852a418c552844d0c12164c10f8aaa8b9b3fec54b43e787ce173454643e787ce078c2e9872f0c36188c2d0800b0096196c32e89290bea3e8a343c0b100ed174e1f383f703f2021c35c878f0e4a078c2e68a971502448404990fe8b9b084c0f143e787ce0fde0c8818714b90f9e1f383f7001642a40f1804b010e1adc3d086d70de6084c54482db029a052c0038167045208ec11f823d13c23f8c53643e783c60fdc7c283e687ef078c061911c83c7030c005804b156e078c1fb840795661a2c5418abf0cca196c311861b0cc619742c485a11252083c20382230ba2089455a88a11f9209a2203ca99051e29c21fbc1e30606030c0058ab70be611347d441e380162acc0058ab103220fdc55f8283010e1ae43c787250186101c83181e2880f2afc55b8a13089644821fbc00b1566002c558819101862adc7c281e395321ca41de8ab88187002c0618433086e2c045598437222504f61099040818704f400580c3223e04f4025865b0cba0fdc83189eb15a1030e001865d20f604f4005804b03c60fdc83190f10d92114c2288a7713562b9c5688aa1010e0b6c35b87a10b9a174c36b872d07de05341f880c50186101a1fbc13d0016431a0f1c00b156504f6005804b0c46186c09e81e30d163e742d0899683c704f434383b90096000c32d81e3032229dc56e852b132e14b41fb41e3827a292c83189fd0d0e0ee432d80870d6a1e7c39b8af315ba2a742e8845f03c62b4a579c13d1496418c4fe80870d6a1e7c39b86870772000c5798adf85b62b7a579c65b155a118c339852d0a562aa2525c13d0d0e012c311861b03f216845258f71010d292e35c878f0e4a292a509cab1157e19cc55d413d8d0e405c005868721e204f40c89122827b0ee409e872915be1cbe16d821315111ca600590a9010e1ae43c787250d6e1e8436b822300964204879413d80161ca409e90e904e62a2209ec7290d0e021c1f39013052242c409e472980162ac454c90130e511a1e0058a1320c61a1c345872f032229dc56e8a9d089e3ee2397c00b1426418c343868b13fa0ee404386b90f1e1c943978adf05b644a456e4adf8096196c32e892a8e5f2a7455686730bea) (ReplayFast.packedGroup 6 0x168416d8455151e2b9c8808af888ab0b6c30d86230b4202cc32d866106a214ac2a586cd0ba2186c31185a10cb6197454b8aef15fe2c141dd8587125224641f5846b12410d462e8861b0c461684059866115de2c0c27286cf0d9a0c462a4845515f90a6606185cd0d9210cc04683110cb6188c30d865d0532144c22585a113be2b4c4d68a8f15ce120c57c82db0b12021c49486b70d721e843c783510e4a0e8c1d58ac313e304ac02e49df8b9a030c364829908960c440a28433011a0b6c7ca89df0ba229ac05480870d6e1e8436b86f3159d277e16d85d10866023454b8a6b039602a404386b70f421b5c379822904760fac7ac8147000202fc7ee8a1513ee00ec093900288ab196c32e82db0ce6249c29b8a6a85330234311861b0b42115422b86cd05322b4c57a891b8ce62be214cc299122f174458142998c36188c2d084e505320514367c65b0cba0b6c3398929152e161c58246cd87b217047a180588d93000c4e385d113a51736005908489072bc40548a62880f40ac55640c39546030c5568441000626f405983110cca196c52b84070906021c04d80a913c62a9401985cd20562aa4295846b00f205f42e9c12700a917360198ef489072ab422086b90f1e1c94550834f12360ea2203ca5715462ab42208311080e021c0548aa5089640ac5544407955a110435c878f0e4a40ac5548aa108960d3c48d8aa507460ed455340c38516000c4de80b301850c46188827b04f22a22188ca4b153904f62728ac880971394003c5370a35000e003804b00063eca025c04b0006196c32e813d02ca005c20080930621012e00380030cba3dec025800706220a3c14b87211e763bb42e8910e862319740018323000d04f6203804ba262001e00380030cb61974025813d147e40ec7b081650ba6005400b80bb01920c44569840107fe2b44049843308a211242278403047227f456c81970d9a021a188c007027a28fc32d865d0006059400a83111512418c54e85d11d722b721fbc43d15a10c4602590d1027b012c003813d0906418c16085cd0622062c18e8f6114650c4632d80070006186c32e862506220fdc52143118cb6000c30d865d0c4a1b3c18886c88d9b1ad435c879f0f1e1cdc366891713f228a248bc3b908bd1b2600386c88d9f001c7b086c9947629440518445010e1ad435c879f0f1e1cdc39286c920c2449a364c00714a2111451d80a30892437c52345cd88a243c2241c04b027a196c001861b0cba189420383f79ec20c460b280170802113c260413d827a0fdc83186cf1ec2284c09e83f720c61b3c32d865d0006059406480bb0096174c7b08fad0622120c5778a27141a044c7ba85f9010d120e09e83f720c61b3c32d865d0006059406480bb0096174c7b087211f5a011c3328661134e120c043844107da2854089834314d604bc19387fc8907418c4ef43f7862217347b086c900960c441fb910f15650fde09e81f900960c442e684830446245c0f1844107ed245e819823b00063df40b385d31ec2021c35a879f0d52245c109902f00c62784127901a922f28841618a828907120c5774311827a012c18890630d9e3d842e98a131f5a245a4f5c3270375245e367865b0cba000c0b280c901763d847e98917010e277e35c878f0d9a269c4ef85d1217a28524efd0bd1405269e4f88a30922f289c50681131eed1c8655a8a990ba22afa188c04b027a07e482f861b0c4616847e9800714a2291451b85890e420c448824721800e28ec05189de8d9306540c58a18827b417c09e90f10096101e00390b6858342a43648a98827b012c229905d000e114c0cc844d140a10cc51d8a45148e290c13a911a8097001c001865b0cba04f40258a3f20762b740b29031002e03245038113058209f42e88ad308022b442198449089e281456a8ad90772065c7a742c18096101c1428a9c809704f4001865b0cc6012c1609063050e27ac52686cf08ae0ff420090d71fe10b0602580070006196c32e82c10e421004521801702c91c86160813d0096000c2e689eb050a2bbc8868aa309073d842e88916858304f402580070006196c32e8a0f07fa10042018019002e0d241a98f371482294451b8fe7004a0ecc22283a90e421c8c3cf87a10e321a241b6836b20de001c2ef854f134e28e40e5800d042e083c16084831ecd283e09e861b0c4a28947b084bc93d7199432d865d141d1b3e00390c28097012c3678093027a418c526865b0cba000c4f54a4d800e000c5238a5121a6409a367c04b0d9e024c00380030cb619742258ae3089e291c57881650ba2005411c8aa48d9f186c0258093000e000c3128a4d21a61b3a526c13d0126000c32d865d144a3d840b2801504722932512c00714a228dc85790268097000c32d865d009628944f585cc944b012c2e68f61151a0b0c5124a4d922e28b42e889e8945b28c450fc2c3152d245e54082c3143d17360038a428097024c09e80030cb6197448b8f6102ca005406482391f5a17341028581145a113c50983b9014a10cc0258a27141a00840898f4e945b04f482e89168b9b1974049865b0006059400a82391ec2417422785cd142706545188a2713e3174450f45cd9f5a27c448d85cd0b120b0c51849f1814a10cc02589e993562a3a48dcaad0b122a0248bc0a50866001c5288283122e418c813844f0332438248bc00714a2)))) (q (q (q (ReplayFast.packedGroup 6 0x279404d80870d721e3c3928fcc8d931994331865d1f3208d22e6c6610cca002c1a180c30c46186c39085a10b9a0b6c32e85d114d60c9c48a45cd955a295c193894a863b000c4e981f98ba226f2061c0c30cba0a4411c81cf001607e45478ab5041a29e20fcc00b01860a4480686630cca0a4432e82350472073c1368015000607e42298095015a17344df41f98cc219941a1865b029617340568095089a152418e8a9114aa07e454a431d8cc219941a186c9063a07ea364c20d021a04ac53945cd80063fd44dd414b8006196c330865d137e296455d80ad09ca02542268549156e14dc4a18307124d030e860800b01862a8c16d8003138e2ad4332865b0cc20d0c5318327029602b401985cd08a614ac2a5805906a3188c30d83d906a1173632d865d121e198457a85150a8e24420a5caa3156a1994331865d2149030e061844d001643a40c880030cca196c330865d0686052c4dd8a811506295405a82db064e029c48783eb07da13944858087152a1ad4295879f0a5a11ac37181bf038205a40b5810f1402278401d805682971984332800b0686030c22690e90cb6052c295852d0b9a02c436482db106620d401981fb107e299c1f686cf054a19741f5890b084611ac52f8909075e2982367c1cb05b6064404382c30d6e1ae450c87a10f1e1b5c37987250d9e298241fc65d064e0fac485846b00b120d6001865b0cba26dc4e68327121e0fac485842308d6270c48483af138920ce00580c3029643a433086650686113432d852b0a5a173400189bf00662abc16184e714411b3e1f78229074208ec1d58fd71fb11b2632d844d0a5614b43308665068643a432e8a9914ae2a9c19380a703f61b241f5890b084611ac5508a9f075e2422364c19102861b240df45cd83221994331826902fe1b3c16d81cb106a173441989dd047e027411483ed1fdd20ce41f82db0b9a19940bf86630cba0c9c7c88833047e3fac1f589fb006e242c161842f13b2049c772483f800619744db90a1135d20d616d865d14b227940b584548d9f064432d8a9913c6295c0b5809d064e1b360df883f0d931ba41f6904e8d171aec043414b8cc21994005834307ce101c019814b09ca0c742738ac88b9f13940fd44e78256400a203c6650cc61974134817f080e0b6c27385cd09ca29a485089f48b9b196c32e890f110a0c9c11f89dc89cf196c32e8a5913ca2aec0b584e51071101e32d8a9913c6295c554816b064e139441f43e78006196c32e89bd137e26dc77482db07cd0d462ce85fe8187196c33080c320990c461888ab714ca2bec0539096862310d404380ab0152296216cc6610a92196c54c8a5715522a940fcc32709ca14dc4a140c388a6410a005c65d0016023c0c280c3147e291451b827f2182430c528907f210e08d411c8441146a276c11d8011005207e40cc809b146507e600189b5081610245208ee7148d04f627286730621030e0058091210a3f4c0618ad315122b745688ffd069e162409e8a230182174454e8a5320fe29d401486c8827b2a24048908515ba2b442c4861b0c461684332865b020a41a452e84e50ba22a74529908702d605fc43040c38016030c54789ab012242140fc8af88187030c0058091210a186c31185a10112023c32e813d145a0b64111907f046a08e411d81c506a22a3450e8a551fd229b41a780c102d600a404d800d0b9a018a1a8c003058626cc50d86cd042228ba16cc2d90ba22a0209ec00b0122421404786650cc219740d1868b06a2101c11c84e7068204f40fd40c38016024484280c309c72a3c57c89ab03f3068c3398af48187002c0489085018607e402f9087145a0b642e88fe883f3186c31185a1145a20d454886cf13c1030e0058091210a07e47e9808f0cca198432e81a30d160d44203907f0472139c1a081fb09ca29f457d8a69210e030c4fa4407880e2aa2061c409013e00a47ee400b801628dc51f80c30586285a061c00b000626d432e80c3050a08e42738a3c8017030c11184e314a641fc53a80291512002c81a8add15a619741428239038a2b441a785890b9e288c06086c9801a1a243d087231f8d173e544800b15ba2b442c4861b0c46168400189c10186088c5298ad30cba0a1411c8015210e1994331904d028204342168ad5024e10240c089fb10a1139e05984e689c7064400581f901860a1427186c9028227a4843907f050a197411a823b0472186c31185a11fa6071411185cf106a3fa45488a6d0812027c0148fdd14a920d61618a2913b21b3e1868a9a8b9f28c457e8835215a2bbc06085ce8d93064430d86250982138e30d800b0c4616847e9865d01860a1411c8015046a08ec843907f04461994331904d028210b427180b309ce025408681270a4606044fd8acd0d923fa45498a9114aa14ec426840915851b265608a5b158a2b1c2c4853b10d1050605b81408d17000c4e98673139d002e061800b050a18122e7c34f0052102404f8067001a173650586ac89c7000c27189c689cf00447c144e3800626ec4e489b9135e09fc0148409013e06667ed80668187030c0cc90c30322120e5698145153906662418a3f14120662241ca0914ed0c762728a6f05862a52061c0c306391156185883285b30b0c4d3429985b2139c27185cf0b8e3b4a061c0c30b9a430c14c845486232c0c330831088ab1b24345861b0c46) (ReplayFast.packedGroup 6 0x1cfe386873e8e3f1c3438f47638f0a1d8a3a7c7850e9d1ba63c286e88d131e84344471b8f421c6a32fc7af0cbd1cc63d6865e8e5f1e9432f472d8f56197a348c7a90cbd183e3c4860e801b1a44006468d8d1a0032344c68900191a16342800c86a3061c1a84725815a00cc02a47218c7a1a6237dc63f1e691bce31b8ef88cb318dc32c46d7808a3bca2bdc6390af50bb632e82ec8ca718dc32944ad8c7612b227dc65b09f513f632d84fc89f3196c27c45798c7215e22bfc6390afd15f631c857c896318ec25844ab8c7612aa257c63b095d195631b865485e7197417942ef8cba0bba175c65d05d50a661f182988dab04a484646cf806e3bd2366c0b51f7d000e00189d28d77000c4e746b98006273235bc003138d1ad600189c48d1f000c4e14613800626fa2e9c0031379173600189b889cf000c4db44e3800626ca241c0031361101e00189ae87ef000c4da43ef800627421f6c5eb0ce10f9e09181bc86a302fc0b48146868b1a0c338433d8d020bec764431d8116181a16cc275054d0b061a2866b06790a6600382891ea108de3868730844f00dc789420b806a174a0fcc79f0da9021e04e82430052018a025c26b015e0aca003d05f000e418c0258a452186290c21e834f03f2418c51f8a330316290c51c827b1476029c04386b90f1e1c9414a8227039a082a113ca3b052a28d4300821b0b26293a0fdc1cd1d71052e14382b0828b0a1c09ec5930c01012e003906303f204f45698a9d028a0a5481483f714ba061c55880a720c60b0404386bb0f0a1d8c56a90f108a6012c56c413d8cc219940fc8343000e418c32e813d156a298c551832709cd04f600381f90cc219941a18237029604f411382db03f60a6411b82db03f602d483186650c26188c30d86630c4a400c773805907b215e416c82651fb205f4188c12709790b660e681f085331994831866304d202d430986231dce01641ec857905321744332866304d2197455f8a6b1fd63e4214cc1cd03dd089e83182c1155a418c550844103222a6452b80a7010e1ae43c78725069e1cba09ec00703f219843328343046e418c0a5822705b607ec09e82990cb61984044808d20850a6683186610cca0d0c113861b0c4a015425e812b0ba22b32113c65b0cba2a6455689a914ae0c9c4a28299122904f616c813d05b62aec53483270b99052e00382952052052a0fdc65b0cc6197401a80331faa00e44fd842f10720fac41b414b800e0a540fc86610cca0d0c11b819120c60b04878808d0122114c20382d9029600cc18886b70d721e843c786d70e4a0fbc3009063032216040fd83ab00b107ee0fd83a315da2ba453084e50156089a11bd06307ce43dc18e41f983f2000c4e38351000d07e6003823703f20d46059828720c6199430d86610cc6189415982b1068241247d2826a83f3000c4e9800320c607e211bd04d000e0a1c81241fb887a10d4574400b810e1aec3c287630a35001e003800b147e28ec3328661068628cc19381fb147d030e01c8ee4800f030c0058ad3000e0d442418add000627041f685d1046e2a72241cab11512085456d43ed95622a2456e865d07da120c11c81cf208d120e04780931dd50d46569800313822b642728351090608dc56e86230c3616644cb4237816a1994331865d07b23efc02c8011006609b411b43ed8ba22a721a8cad914ba196c3308ad50a92263a003cab11512000c4e0800707da0d4400189c1016a138a304c2910c110d4622983508b9f00dc02c44e3800627041068059006e29d21f6c453217e3baa003cad909ca001c7c28a9d0006270405a8ab10cca196c331865d125608944518265042a3efc56d400794ba061c55880a704e62b6421f80870d761e143b184e5000e2b520fdc65d03c70c3448a40c38186078c27181e3011e1984332800b0686030c32e904d0346173c11a868f047607ec87481910d6a0c9c05383ed0df51ad684a8a828d1f29541618a188b9f269c50f85d105862a022e6c65b0cba243c272891683c7198400580c321d20644001865b03c6271c5478ab515f2298c19380a70b9a246c57a85cf00be1c84295854b0d9e1ba43c286bb2002021a2e7cab514c6029c32d89ef0d9205ac049852b0bf214b482845cd956a298c19386610cca0d0c32e8aa309cf0b6c48a41e38cc219940058343018617340f185cf0d1e1ad452d8003136e00cc30d862509ce12f235ad0e9064e1ad454b86230c3616844a546b5814e0c9c0c8865b0cc21b3422080870d6a1e7c37186f30e4214ac367854a8e431974049844b046a08ec1278fbd041a29ea379c191014e110404386b90f1e1c940018fcb13891b3605383270322000c32d866113a61b34295854b0d9e1ba43c286bb010e10f457746cf8a5a02b401981bf0382059c087807908d6015a366c65d012608d4127820d14fd1a3e87481910cca196c0bf86c9012614ac29686cd14aa29ac34789dd013a021c35c878f0e4a3f2c53046cd83220c9c05386cf13c205ac36646cf83221b340b589f70882021c35c90e713d91b3632d86cc8b9f1984332800b0686030c37986cf0b9e2a52379c6610cca0d0c2e78a688d9f198433283430d9e064405390e90882021c35c878f0e4a198433283430b9e11047e58aec8d9f2c0c272872c83c743a45418a5903c62afc367861b0c4a12f400189bf0066139c55746cf8322)) (q (ReplayFast.packedGroup 6 0x363c1098d80863b023418e4f4f883e3d0e1a983f889e713cc0b24f3b9e66080a79ac2f90ce13c5e272814c8d6309c4358435b89220d6c3174f1380860f841cb43f387e62862788c0ad00b13c2e1c880410af93bf60dc8a430c893bee3c987710ac53be632e82f50ce13bde3408f0a9deb00d402d4ef38b82194a776c3671dd7153c2b14ee98cde19a41a1449b8c16126c2b34ee78cde05fc0be803b00f532862a98ca09dcb13fc28a84e89d930bfc2f7807504d10dde1bb838900353a46185832a9b5b2e3c6fb8d9d876637e269bcde71bf617447024d078aa61672650c5b90af12b0e283863505720c345614c578486315a649c34f0ec9318e15f862e988b11ac2a54c398e921282613d05303812c162f686390ce12c0e32084bc960332740b58c0095ff18c41868ec295fb090411e8c6295f7311411f8dc495f3153c2b24af58a0e2bce3188af1898a28ea577c5ed03e12bb66dd8d07058636b2574c481094516362c6862e95cf1cb43b38562959b1dec2eb4ac9959a2b24650816f18711a5e34b87b6959b2b3469b4ae5877a354a571c51509d52b8624784fc95bf007c0279077219d2b7617e817e95b70bf41a04ad98cde05fa56bc63f0ca92b560b8816918592b4e53184a095a331c40b58d90959f18fc33f8654959b324c0b88c26959305a40b58c0a958f05bc6204ac5807e01ea561c5e3044a1e8c7fb82dc8ccf199c3308ac183b607743174abf8c5e07747874abb84e21af255cca6705fe01e255bc0b708f11a160e38684888311047e54ab5956a14cc29d8d9c956b3a4429b8d9a956702bc124807a95630674173815c883b10743384aaf850a0ac2556c1cf04612aae7668646932f01144cb4aa9881210146064aa78c6228ea552c34f087a0ef44504aa3982a046c5fd4aa18cfa18fc1668654953f007c20480648d6308fc3584a9d808203fa358c0630d6208a254dc18f0182051a3d9c02f0f652a661478094952f127c26b46c38792127c361804e952b0b9418d4a93817a03045fe46c38d86039a548c0d502c92a3e022857503e12a360c790b49517011400d4a89888a160c1d14a8385ce1da2540c5d70606088c17542b5815e01ea157c2b501160aba28cc5190bf219d253fc075030529f64838a7b8b62240253cc3471362152a53bc67f0ce1040e064815c81fb040c00780fc94eb16f43c14a73895618a42bc4a7189121c02537c28f064129b628f83fa94d712242554a698a96151c1a389b106810e762b1876d0f010e4e1c980130739299e058807a94cb00fc20f83530729298e3a4873094c312242564a5f8e861dc42b1860b09412976396877b0bb1296e24384ac94b3144c27d4a5782ae13ea52ac5570035294e28a84ec94a31d243cd8eb6949f03dc2574a4d8aae155400d4a4b82ae291e24784fa948b0bdc3384a358a0228d2521d0650655290607984ac947f415c3224a3d839e08ca51dd0571d6d28e63ab87951d6d28de2a785d8946b12042774a33851e0b9c80e4a3188821caa517c00f03d5269e0dd89a700c528b601f8078945301040f84a278d561c8a512cf650d51288e0b88062944300941d983a3143f1ca40274a1d806601e250dc28b089a180a50cc527142f123c27c4a158336033c0ae4a138bde10ba507c4f31d792836046808b0c09282e03189a7037928260598a0780723bca502c19b02520432501c48f0a3a13e2500c137021927f604f802b081e019a4fdc09308ed27e604482b093ef02dc158455d8aba18ba4fac289064127be12d867093db023c08649e985120ccc4f047a9890e12aa12ec25d0f5127967f0825702fa0bf415a49e383420c824f0c0b70565277e21c872a93bb022418c49db834202524ecc3390ce1274e02789d1a0ee01924e7c041139b031c4e4c12901f1271e0d1810c938b04ac807800f00a9270e7b28f86938306841448333063126fe01a8f6a937b1ba40dd49bb8256089a4dcc28b055926de05b8476936b0cdc33849b385b606440a349b1851206940a0494b834a252a4d7c4870e0126b629d845c93570d2c1d0483d834220f24d4c1bd00ca269e35586e4932f0d541cc498f88a620ca4a5c2971df5250e36286ac92573d4c0734929881e0192493c0b51ded248634f891b9eca099a48cc397122f00640f849158a7606f2488cf0103e1243e08388859e0e0032430c26104be19c241fc019072d20de29a90b8906b1cac7c34833852e181a3d9c49f01cd1ebe78c81ea8f5b059c08047ab820e3e2c0a447a9884a01ea133c18f2089098e133866f04c51e9e39b845c8f4b3c0c2b347a18182061c35486af03f21ba40a381bb05ae0c9418c479f8162108c03d43578cbe1c54195435586ae0d543174797814a43523c7c439213d195e31b86568f1b010478847898cba3c5a3c3c18921751e1621b90c48acf18cc2b344a78c6a129a252c6350949128e31a84a2894318d425045698c6615a22b1c6330ac5159631985648f0718dc77e47798f2e1e323b9c7970ef11bfe3cb86fe8edb1e5c3b9472f8f4e1cba36fc7a70dbd1a363c7868c8e9b1e3c3a646c58f1e1b12395c79f1f4d1a163cf86848e2f1e7c39547158e2e1c52385c7170e151b8638b86e08ed71db43b547598eda1d623a4c76d0e911cd63b687348ef71e1c3c147758f0e1dea399c7870e651d9e3c387748c1f1ecc307470d8e1a1d9a3a8c70d0ea1) (ReplayFast.packedGroup 6 0x12045694a5f86d2297a767c1e51d9d446618182b705d5444e280850711dd4446280850d0a0e25b2887c22302720adc787510d844628da885c01120b544262ef85e310fd29562bf857b071e2952882c62b0f112b4e31a8ad29ddb16bc77651018e5a1dec2eac5510bea175243bc5e30bc221da87fc03d00f143ee1858356a1f317842ef897492fb17842ef897c9df711241fd4a638bca3bea253ca63094d43d61ed803907c11c4636f8710a1e7153c2ef85659e061592878c35901ae006a877c417089212ac24584890801291632e8a44a167022c04690b2a1db3ad425584ad06a603bc00d50eb99563d02874c5af11a9439e20084490861293e1c68a4ea1cb0bec53b50e38f021db477550e1819203e2481c6310c66240a86fc1b3214f0c1485350dd8616429a86dc08f012242ca86bc017002603fa86ac3811f4d434e2368094a1a318dc33e8670946f177c51b50cf861619da864c641096d431e32085a0a16708e400c84009473131451c90b292b71314264895aa18b18a430e84b6a1870e0465050bf8336033c0af50bd898a3ada85dc35b080129763058a5ca16b16dc2a990b49f9316dc7e450b994c6129285bc63f096d42d631e859692bf17d44af499d8bea26724c5c5f5131542ce2408ee4a163006c15e90af892618ba792c481146a3c9425050ad802607c2308c6110ce142a676b834294ef18dc53b45db8aa217d42ed50a794863ada852c38f214307a42be509f8c6218d4476509b871e10c284bc7930c8905d60d98174a12b16842df509381920402846c1cf03e133f62ef898899f332a467b853719f932ae2fa8904956b33e4299853b156a127c6554cf999f23a3c29a8d98a067130c26288d699f3127c67c8535194d40362ef89009dfb134c77e4a0b8136282a7f4c1a3140120de0c6883693cb02bc4f240e9805e03a27e5c0a520653df6221900c9df7169477d4f6b814e3fa24d4c09b1351363e0528f6a8d6302743584afd9efa363a57dcafd15f50f9e05083e69d2700a47e54e879d263a1a78bc1931e2d3bb62ef8eeca10f11148754929813e24a2546c0c11519288e0138a2294a713fc529507584f641d23c7c0a90f1d41e600f90789d8718c4761508583ae081a0f7c04503dd0fc621a83f0a03b067c80e5081833e400a7ecc0271fb1052e059814aa0ff0c2c33c4ab981622ae2502c0cf14090976058825c938b02cc4e2507b8132433a83bc65b0cba058c00b8161012210040ce80069dbf18c476f44f3833e13ca835c67d15ad3c460198f10a0d30b2c5674a0f833e283a768c28d1da141961fe83fb09120d4c257506381160234119801907f5418622982910129417e82f8b810426372a82fc20d041e2ec282ec7950c8d415e0ab902aa0a716dc32950518e5a1ccc209504f850e0822074c49f01d1413600a800f03e1412e0e68206a08f18ac2ce504586960e92821c4510c1141060d2852aa077010408050018bc2177c4bd4ac7a0022b1c69f503781660aca81acf0f048a1e22279c0d709e540ce1e6853b08c540c601983d91e2128760568a1ca05f00d4063812701f507be1228575039e07ba815c48909f5409e0cf81029e5b141479650258c5e0d542adc55b00350fc61a6840507e13f8e191832105ea3c3a29ec1d50a793e667cc82131fc5407622784f50a55406e40981e51055180632085968bff17fc0498600a0270f04207802b013e10dc1a58f590e463f3c38d873b06d6131c22e500d83261a547ac49fd869610dc4fe8f8d0d59402e01c83d700ad158e2f285629df7153477d86469fd305c47f450078a02120425049a9804e26a2801c4f502bd3ff60c48ffc984f06246134abb84521be455d49a78136269a800c17102d230ba7ffc67d0a953ff60538f769ff706247fcc0bd020d3fd60cb81069fdf105c7718a6107293fae52d83949fd3090c0314fe784ee28c27f1c20f1b913f76501815e9fb305c47ec4fdb83961a227ecc09b00c93f5e36286d8935305c44d44fd5881601924a1c0270136250a7e9c629095d3f36320859c898319042604fcb8486019a7e4c5530af13f1e28d870d0da1276619d89d89f8708947594fbf87760f1c5e84fbd8d02151a743cfbd1d0a0f447434fbd87920f2c7504e9387660efc1de8e9297c714747714bdb97c60ebc5ed4fb98a3a057a7d9c119031207027d7c23f04862dd27d6c241173d0a6614c86b695d314045744d3b8a9e177c2b24c3d8aa615ea5dbc6290c3a12f25cdcbb71735167e2ba8a288b37167c30e859a928705c44a14c2b985634ec0b78c3c985705c40b48c2a9f53045c6454fa78bde01d42184fa5871617127bcc3070cf12d361a783f09617063c7bc4b0996122c74583816b16352c265848b0b02de2d32584c17102d22c224a1c0651286039a7d1c5070a7d3e1617c8f8499cf0094027836d0e361a82596c3b9078a339a595cb2d075a2caa7cec4ff0d39289e513806494430d2c5104f999b6608646f74f95841a083c5da4f91890e12f25a1cbc102322d0a7c5c30b0cf20ca47c3c7150f752ede1068bb694ff0bfc53f4f8582ae05f27c1cb67042a2da27bec217043e35da7bdc2f5068533866708b25042e330a7bac213041e370a7b8c0550022080a7b5c6a50e4e0ee48954f29831e06447944f6785ee0bb27b0c2e5057d3d661a583af07413d5625580fe9ea300cc05680569b1f))) (q (q (ReplayFast.packedGroup 6 0x231c28a84ff0c66104488491308baf153c2eb48ad8bea22b255fc2f902ae2afc525848f0a52149c27e8acd87f6004c762808b00f605fa55fc1570c6e0be431f848f09fa0fd455a903322952ad632e8abf1e29260e0788071030123e6283898291c71cb42a78acc8f5f07f42c5446588ca434a3bdc35f0f511d1e1f58369200e238c3a381390ef6443478745e982fa05fc01d80fe8bb70a5479d447d8af201140f54411956a23ec20881570bb611f452985e90ca216dc2de85ff11aa130c6558e6c88fb104417c81572282292c86187af08fa292c2ed82f902ae450431c865d0c7e41a424785270c5e13f415e909a91df132c46848bf89220d72208c8fb082222fc1c090b90bd62bc42de88ee917f11f4475863511f110462088af08c1711241fe44719ea61c8a208c47d082211c42db847d11f623ac15785ff195623542618e4d1102128615088c688e323ec23e88eb0c163b1c1af88f30a0e120423884c309421d043a988af027217a2238c5070c6a21d42f485e30a2a04e4238460b8c1622fc46e48db8ea613aa45fc47d0c16236430588db0c6a11f4274860b213e21dc89988be8c1711f417c88fb0806182c472863522b1182e475840310ee182a84fc47d082319fc52988fb11c221dc27488f311aa23ac26184108c170fac31a860aa1370fec00980ff02f919661658658a0a70ddc2bc4ec7a17217ac477c8ef0af11ebe537862d09fa113c1fd801306a61ebc763857ca06701c40bf4a6f9e1e29bc176498389fe260a4bbc977130d17a62f582f9220a0e3c2f44f2185423e2a773c63f20a53b560e6859c8bb7176c4834af58a12141c46c45db91f611f42ed887715ea23aa763c2f921863b9c0458ec492ef14344bb4ec586423c8275cc44f07f52bc648385db08fa427c47d847d09d223ac43b8af094bb154c30048f985f2456233ac7a31d7e19d2399ceb90c0113a688888f8882312041f5836308b2128420887330e8d10561f58411082a14cc1208a5d09d12946528900695c717842f1889088e33b542384ab588fa23aa238c48108e128e62408ec692c7004400c839491f323e428484ff12c523e64b285031301235e1f58a38915f120457145e985f245042f585790af60dec78c914e8bb70be42ed91410bd617a41c0857d0f5e01c402081808bd345142ed8f3105f245042f5847d0bd2123c1f984fd08f622bc3d7857d14ca05fa457c5eb00e2426a2f4c5eb0bb60be48a0847d21721ebc2be857b06be0dec2e1864102fa036c2f4847f11ae22bc4c6863511f1235e2f582f90bb6450485c87af0afa0dec2bd88d70b8517a631c865d226e17a246bd0b920660c0c32082f92282452c787853d1d89176e2f581572172176c477857907020d7c23e890711ae455c55a88eaa17317ac0098071071e439a55ac6450f261d0c4c8d00711e5176e2ed88ef132217ac17c857d210607ac15d82ea8bb7176c4c8c38106f60d7c2d1815302ae11f42e186410bd211fc46b88eb222612843a4879b0c8a241a47cc9912171176e2ed88ef8aae15548a745dba28a0c540a781570bd615f40f58f490032439c0368177012a44ec86385a30b8611942f58429203a0f8c173815708fa0be487588eb156a23e447791390bb543ae18190eb120d44ee2f5913b207210a28a2c68314a5450631585571e2926462838501132140ce17c82ed0576453a476c2a10651235e81988d711fa130c47650339e4a40cc26788cc9e4b234426488e691c714047924803a2960baa117c1df045e02522f4c639204911f63d4847d06fa0e44243863f227e453a23ec7a908fa122482b815709fa113c8a2447d8f520e2c1c289071e4e23ec17c847d1006133c2f448039006238a2f4c8d710ea233c31885e92281456e318872e88fb23ec8a988e111e61fbc46a851508f9456643b88e1228223ca8abc5b511a945562d58904a2a7142427f88daa2a3452c176514f85f2452c00d914d82a63c528a5c2bb057a006a873d0e7085d45262179147816211ea073c0e71ed206f223ecedf08b211f28a2c38b22870d4c1fd514187d6182a89fc6390cba0aec2ab862ea27b19048124a818aa217d454086769007134c2678f27100522be2f188aea20b15e4882857ea27711342ff8ee508f544e62f188a6a26f0af431750c3811e06947904ee58bd6430a529c6390bd61e02305c4ff0f461d4c396877b0a2a294c77281390c16176434e9129844644a2277c13909dd41460309050a04b197400d82bb204944d61a983fe92f30e2c3d445d581e612c20bac50b02e916962d2850309fe25e22d2c9910a1225ca1cec54f0baa16941ce51338a2a44c6185869c9e2b3c3c78a82eca25744ac414850511dd44ae27f850b104d28fe3188a3ea2530c0c177512389560d7c55550dd9d9a19124bac22d04d51ec618585310a7214bc1958f870cf114c61858eb721ba1e4429887b090cf219c284850b109d219e4ba851110cd44860d98e90a23f447c46e85111051447e284850b104544761858ee098730a8477049678bc2177c4b3485985ea0254119831705d5215e42b84ff0a0a216242bc9810a16215a555c5df15563baa3bbceeb18721dda79ac50f1e6944667818eea9e6b1404283885c8f03197479a45db890218d42a885f50baa176c3c087b50ef2446433b510f8bc61cc22edc551090218d43aa877f0f1628d488785daa237) (ReplayFast.packedGroup 6 0x42c0d347e380ea10b23e7cdeb1eea2ea23bcc2bf06a91dde02180fe8edb0c3448640cd8196033431745278a4e37ac10b8ba88ea72bd44bb45498c5e034425e4495892a13ea293c215043e2e3a276c8e106bb116446a42b786ba06dc34085470e8213b4289854b08ce11bc2a482f90eda149c15b86190f0210940bf81390ea51db618a81dc8ea7153c31988f311d6120428084eb0ef21d5a1b3c6331556127482c435d86ce0d740db851f21d21216243912286bb0d9c1ae9109090a23ac26488d4890b0be40db876d08d6151428984ed0ea623ac242813914de05f44c1862d0c42452c1b9831107b91216319848511e51db647584cd0fdd1d663ac84c9099a1f3a3acc88909aa1f421b3c367120d1d4e17c81570eb21d4c5374759836e0be486185448e93144c2a34367836e0d9c7938aa08a3f29c43ac4367a21223ac0db867d0c7e194c2d1839d0e8218cc46a88f306ce140488c448589021404242435d836e0be432e835d0c76147c34086710be20d7428f85498cba06dc31d82f90d021524338451f86ba147c3168621057a12b407985d9897a271c25b452187c243d402a451fa21217641ae86330a3e14843a4451fa2121764321835d036e147c3ac90e90c8a1e4c3b88eeb06be12c407982d10b8a39aa3acc37f08d61c04245854b0cd210a477f85448e9328ec479850311c1128e11184a28e8f055c27e4521836e0be424481571e2a0064290451f836e0be40ab905705da3c3c78e84ed0a3e2a622ecc907036e0be432e90d10be219f41ae85498f5210842a54521a0ae29b427e44a387c6176220ac08b01120c821aec8eb06ba10543f1850111e510563a081b686530c2c194435d882a1d1c2ef861905f2197425185f10ce214841ae898d1332446c1b4897e8a4306dc340862d05f2055c52b84fd0a42147c56644a3836e1d042ef86190c660be432e898d13321404240911b0e620d7c1b387490eb2128c06d817d030604e42758a350a260f8c2a48669085211ac4b045498ce210942a44753857a18b417c815709fa2afc2f44747836e0be432e90d10be206dc3a082f90cba43442ee867d0c42194c2d1839d11d623cc28084810eee1a661b388d4882b105434c8753036e1d0417c88f50e8e25fa3a9c4150d3226323a0c51d14951a660db82f90cba17c48684415882a241a28cc6810a95105657882f9036e1974868867d0a3241a420a85470a96053c291846f084a060c07f801110b20c54293d0a905d514664758f31036e19f431f86530b46197417c910920d643441ce85470a96144c276846f083210942108a6f030604e406d8a05097a11fc28c85270a02228a293c77709460d9c3a088db1115146606d85a30a32140415782cd0b8226fc08785810a4e0a844a24527976a39047238d8d1c86028421e8a208a331ddc25183670e821d4c27588ce89db0be40a790c2890b236c3d144118c7a104220ac1b70cfa0be432e90d102fe10942a544118cfa1a621cec67d18890d761ae85010a0625aa1aec9850a1a25ca0eec46f08ce02520dbcab5207e06dc117887c836f40fc0ee82bd057618b420a87ed0822149c20a8411207e077415e82bb0c560adc316876d1e4e153c319816705ae23cc1ce87930f221e6c3aa878b1d7e1dac3f784850cf2146429f8313031606dc34586db028e13b41f183eb11c2293c00d837906b90e7679384970bbe191476f85af07391db628a88f28a4f13fc4794415a07e1054262822f10f1105681f8e4d110110460ee82bb0c5a0be40ab8a4b09fa149c208876d01ee43b2208c15703ba18b427e83e31496144c81f82f9082221e446190bc882340fc47c84110829230e3c987910efe3afc51b91290cf11fb679384cf09a612b425587e101ee0dd400d47e38bbe39b23b6c4af0302107c83245678c8218bc2adc5590ab507760ee88fa8a630de4257439d8fca1f8431d848714b626bc25580f70fc60d7c1ba83eb073a44f43f6422f8a9e08ba20ac54f0bbe29f476741dda07e14c426984c503ba21e479387ca83bb153c2ef903f0a62134c26781dd09fe18cc4618f27090e1f84255910f135e0d7c39a87590d221f8c3b684150acd230e81f853110f71314475453183ba40fc2ef863309fe28ea0eec531207e07742a7887b045f179c1174531a07e3cc443d88c31d8a239479387e72136134c2984ec5a22613147624f3185f2055c7988a4aa13721ec3f384d31d893cc62948a6e95f3177c57c41dd85f20772117c5b11d9d07760ab8f0f0f123c5429e82f902ae3c3c0ee801905da0c5c525848f0a4e13f41178f3107f540fe47c8906a067141c28a88af207e19e2769d06d08b93b3631586009d8b179c736c6331475175e87185d6957709c455d4e4d8bbe07942d88af98c8a3b3457c495186d20d9c4a848f991f223ea578c2f9002a4532038c07103052afe0ab82f907ea260c8a548f991f22ad6208890091f32ad42088abf15e219fc8a98ec511f12bc62a785df156a18cc55f867f05f22bc43d187531cda14544758481115e04e439787b50cf23b4c1818e4c9cdb19fc43d81e50c6643cc2d18782956b2afc834863f0c6e0be40ab8a4b091e14a455a82bd021a39b2763c50711d53b1631b863f135e121c3d48a4f0ca6296c1bc85c101de4092736c63f0979393615b82ec95e318fc31987a90ca60d7c2d19118957f10444808abf11e6)) (q (ReplayFast.packedGroup 6 0x146431d868107560fdc22589c906860bec5ac8d2705b2010c4e68d5f19fe043c08c812301f2031c59b4cff8d020d0c17d817302d6026c192852d1e6a1b9c0e08fb3031633fa79ac5a30a5a125c3a684d91ad321dc5aac63120b10b66021809b1a8615d461380f9021e04a45a3818903821bac3498d61077a2d445a78b5504860b626b0cb5f1aa208646a24d2780860eac1cb8019002e42a407c82cb1a2217146a14b59808619d41d590a502ce05ac192838b1a4e03e416585c51a862d646b083d11abd350e6a183bd07762d826a1cb5f077e35a2693c52d184f02ec0638b47184e045c08c8b5e984f026c6138b469a232d646a182191a9d2d1e59b8d03077a34024e4c339111d0fde83b83f6911f19c421089b68ceb438c337868114b6010c0b5809b214a0c9429684971e6a272433a8343068e1b544478b371a06434c4edd0f30d49223e34090e30cde19d41a38a5b0686151c0d283030086146421085dd0a2605cc0b3805f0192040c55880f9062a0b2c234888f0bda2464131488f9fca223a33ac52d064a026c8528a5b0086272479a851921c6108433785dd0d02151c225817302d6059c05b847706ea0f4c33a90d30d4a1ba40e0818503162d1c0648ff101f2276c09483331a4e085c6884b47864a1ba40e0818b168e0ccc8754b47a20a35524edc341026a0a244ed46758cea2d645a380c901f204a453449c982ce043c87090ec8ceb1a042a3844b016e14b424b867505120ccc5a980c913b604d407c4675864a0d044e48675204e273459b46758cea067c8a849c996aa2d1406789c88ceb062c0e086e70dd21d3433a826f028119d6289868b087a111487484df0c6219d2874cb5f16923ea45f34f3594b6059c85283250a5a125c79a80c90d02151c840819f1fb93cd60c48105008605ac04d90ed21d23cd2871c68114b6151c0218167214a0c94296863b1df2409c87690e2a20b125c879c74f09ad43b60b58167021e03e406390c31e69438e340809b214a05ac52d854702ce18ec77c902707ee19c402183250a5a125c87190d30d4a1ba43a781c10316062487684d71153059c45450ed865e43ae4e68cfea1c71a0404d90a502d6296c2a381670c763be481383f70ce20c94296849716be438c0c590e983821b9c3a684d6a1c72d541978b52a1a7007c02750c38246046459b4f3581362d7c681801f0312045c79a81c0a15f0224048847692a711248a1488f911e01844a942df85720b7a854c04500360df40f9486f82e221ba3bcc019002e1de2852c6811e7a152a359c71f0d6507ae01b81f103d617b42bc4847908e1454422509f816a0f6423d8f1108e61124217491581522452434c1fd10d10a360ea828d040527b681f820901a627b2833c0b320cd26b61da89aca1370d4c75c5071899a143c55348a982e205ac67290271aa907ce02281f2913f19f43c147d3889e0fe23e8d0710fa613143e847db913e22a426387daa0e3134c26688968ebf146c0a48f9f0ebd1ee63ba87b8a0d3124c25e47098e1213aa471c63311c5397e2c485851cbd1a5e34b8678a0cb17bc157400d869a00c4006505782ee057a81fcf33040d315e01080bf02d202840a48c57009d40f62218f58a03f10dc7ac5009887a44527fdc0bf030e05224e9c3c90816274a7e9c535031a0f9a7d4c0cf21011b0e01086c29eeb0d2c1d7849f06d53dce0588449083601e400983f89edf045c686458b870a17b465041ff83fe162a7b5c2b905893cd6508804e9e071c1416e45639e06158a794cb8f0b122ef278ec5ed1fa615f2775c38514d53b7e0138f6a9b1f10dc6c74ecf82223fea509c0751425215e79a88569d8b17bc8524e938bbe3baa04ec09d1d2539b633e85469447026c5114c498bda31224bfc65d12fd393608a8f729c7718c481e4e21830e3ca2534c68114d1387e1e28025009d228608b8d8f07723c1c3c3800900022282253c635094d3826319872e9b970aac15480948d23140c348439580860e52521ca430c8d37060d9850b0a7d36fe01c805a9b772d7c6a2820f1a9525167438bd7128a2fca06cc61f0c4203626dcc0ad00f531662aa837d0af1315e7cf86a0894b12042524c498aae079c2bd4bcf830605fc0648a9c975303cc2a3817b09e612b257dc51d148d101e30981f5080d2bd628e854695e319048574acd8cd6060a55acc491b9608fc6df4aa19c3e315c6dc4a6d9c4e38cc11f8c7094af2bec7108c59048636ea527c16502fd28ee51d8e2518d209046e64a3b947608f41218c5e9477312c11f8dc08a83141c2a0449582aa125251bc67120e205fa517c285046107d60fa9009047e174a494c02b125111f631581d108f9277680f8134937f066c067810c933306740b2498d802a28ba4c2c17f030625fc06490110086001c4c1c35300350ffe1ff855506a615f23fac98319523ea459847f38fea13143f9498382262d2408e8d04822704440898b6e92ff006400a865b02ca3dbc0488977a24e001a4b5cbc11c66084c6ff432b860e0caa214c3f5085125161d88bde82a3054427d47cf8f9e2de47ba8db0921b069425f48f981162772444ce331bae08f4713479f807e1e7a3e7c8890f9d236e2258474919f38ec5e782131c1111660dc850908b21502461cdff1bae083c5e0488b8bc224ea444c219041a2e3a42ccbc31c6e084c70147ed9d6a006c07784ac834f) (q (ReplayFast.packedGroup 6 0x3f720fac1f502463dba153c10f0086026c1928ef9204e03e46138187037e1b943558087054d0e7e4388117065f04645da42a7809a26340facb8502322cea0e1c44105b2026c852805f064a14b40e186e70dca3edc3558be30cb2218c2cf84e3054e001c3098f9b03e90a9e3b4859f0c763bdc340809b214a0b6452d8441064a14b40e186e71f6e1b943558be30cb2201c431854b0a8e112c37186a31df2409c34284e3054e022c137832f073e018c00f881b030e2d3a1cfc05f14760e7c5bb83bd1b910e7e11f8faf077a36f2197c86d03d90a9e3b4859f0c761a043388ef70136429416c8a5b08820c9429681c30dce3edc37286ab17c6196440388630a96151c22586e30d463be4813868509c612a427e86eb0d26017c197839f07ca405415343e581360f940348063102e007c1f58b8087cb017c55a83e500ca007c7d78b7687cb3f3c1f58839044a0fa41f283a91b790cbe02181a5065e04d43e180f90f7a26340ee8ab507d61f021cfc5810d56026c1928209073e0a9e0f6857511520a9c48c8213174a2e8c1dd8ba692332dec5c548a9971237bc6f983bf17190e7e355809b16b62bb411f827100d2205c1cf83eb20bd1da62cf863b1dee1a04338809b214a0b6452d8441064a14b40e186e71f6e1b94355865910c61a8c77c84e300861da419789dc873f026c6a08db3030e0e7a436c38b08ed0e7e1cf872a9037007c3958b7f087a2e023b4c135058203e400a87688f93005407c44e38d02152c05b863b0a8e112c23b840300ca000427189d9026a1f22271cfed020e138a342cef90052019420189b70052018c11d808710e2206c5b18b5117622ebc76880c1069e1a145c6481b848208ec0f0805f11523b4451d83bd1c45167e43188070cb22f8c192852d05b2026c0e186e50d563e7c220868114b6152c2a3844b214a18ec331866f0842223c1a3834310da0b5c18a84771092206c04388711536167c1738b5316c521c668f8b41077a346a40dc42100860b5c7cf881b1466167c54d8d0d16760ef46854849808615dc48c481b80be098c43883970ae2212440d487180be098c1be85f090db1a042a3866f0c76152c2258663111e21b41a1484980be28ec424887090db1084225886d08ed21c65c383bd1bc121b604581a50645218e3408a5b0a8e03bc02f8add0c76152c32c844b05fa067c79b888f146e3ba4210804310c617b423b839701160064436826305ce08e2436c01915dd218e3408a5b0a8e03bc02f8add0c76152c32c844b05fa067c79b888f146e108425485f10ae21a0417e83471482227c169484987760f447d78bae9023140c431480785b2196452d880701e6212232ccbe3064a14b416c809b03861b9c3a686a308821a0452d854b214a017c24b83ab070a0f4c8698d01102203cc32c886d0b6221c2408c4970a5a0c940e186e70e9a0eac68086e30d02151c2a587c915ba067c408846904de34242d884de9a132d245ef8be7031210f43954d0189ae2fca5f1c6810a8e2f8c2a54cff9e0228a25c4cb89042e233c1618d2097132eac1618b4096f7007c10f8063047e37a24eec09b1da2420c4ee8b5b16f62dcc6da8db3077a434a5bdc21316f60b0c59d4b5b9a1237141618dae93bb026c04388a917562d041618b8c9153434c1078f99077a37c2220c68114b6151c2a582d901364294192852d1152070c37386e51f9e1a8c3a686ab13ba2f8c22049dd818e1b5609489c688831a042a586d50a8e068c06384a9008614b44ee82c108822b96145814088830b041a082fb05ea02dc17e81a3089618ec25a87791fe2006c7808ae508ee100c1c580652036007c2204ae5892e0eac1c290d309ae406c5c249dd8d02152c36a85470346031c254804300be18ec5ad82fd05f60bd419880f9096a2b944ee829705261de400d8f011712007c7cc90d300c60ef451d4b8996c611062208b8096c700a40438fad00c511065b98b8908822dfa5adc6810a96151c1a3828902811b5632d86651dc6001c36a8299068d22a63408547021e031c4e3441d883a19d622784f51e8508160ea859304090b6616c8a5a87ef13840af42d985b242940b3816b07ee19d41d585190d020c9431d8547089606945ac88a905ea3be418a83470b3e03247dc4b5380be0eac5068b470ae215dc5a98b5b07a2391410c8de096b73a8410f8e4296a70ef41df8ea51c5a17447574b4780860e5c2f880191452098a2cfc6d50842026c2968b47184e06240e086e30b3e10842258b5112a618145ad8fe716c50a9e11f8271054d22a63408675214a059c0b582d90a8e409c67f832f11522d4a572cac10ed122a60b58ae5115133fe340854702ce18ec28c8675214a05ac1fb82d919fe19c22cfc043075634046a183bd0ae235841cb80190b3d34066a78d1104263d246a44cff8842069422583ab0646022c23b4c27a1862d7c08b8d0296b30cc444742d98cea0eac28c816b02ce429434082d906820b0417a8a5b0a8e112c813906b16b2350c6a94b59816e3e9423b42d98d020b642a34b3784ea3dfa2c7c58f0c5d0b6652d86810c76146433a83ab214a059c0b583f7089627241a182f5204e059c340863b0a3219d41d590a502d60fdc22589c90686010c17d83250a5a2d64693837d05b22cdc61389cd05f619bc00d85570af640546808d570586352259bc52d064a42940b3816b0cea) (ReplayFast.packedGroup 6 0x30044dd8c08938b27146074c4d81662dd661d805c938b282460680b305021624222834b17fe30244e2812b181601741d583d907462dd46094c3b825630221d4c589069611141d4459184ae1e7a2c6c5910b19220e4418bd707723a32441c3ad07662faa32cc30b0cb12166185830d1105046e08d81210246321a3edc2f710b11f463e887da98672aa46754c31986233cc2058c129863103c2028c1097873c1c0064ba786962a225cdc4370a760ed42314b8d9fbe41d256fc09915bd2de601d8100962f010c0804b13814a0f342318abd009d117e836845e8d2b3ddc34a907c961f2c3c6ed8e03041e2f0a587cb0f042e08445bc4b0f9b6208745c7485985e2067417541c3838621645898215161d216610b821f1899070e63581c3162d149e293885895fb2bf47c18b7088fb11f40f64b7396e635ac10b8b6496e708741088b66966b33845b98b350426334a5bbc0d502b92dce5d38215164121264248b8d17362dcc4248b8d17362dda5c6c849043608741088b8c96e708545b94c2b816630a601c8058984f02cc02e41f3873200640f94c25802200641cc4be383663cb2563ceb71e463aca20ecac708392ee61c28a728aef15dc83f4bb1870a1ea25d3c217043e330a5d1c5ef1db92e861838f3896032c046474b9f986234cc0b78c9c9737085c10f821d1b5d2e2e21e8c92827f3f3c804413b827604fc3b24b1182de30ca1f2cc2b07c92c365888b8b161a08f45894b8b847e09045bb4b898c42411a5c3c16b03792e067e783a296eb422c3094b1196222dd41218b9e94ab17ac52a4b7b8bd615e25b1c5e10a221cba5adc26b1dae09b23b4d0dd1d2516be2d7876896b303cc53f4b5185ee2d445a9c22d10052d4600d815b22a12d3e2f6839121412d2e1358b47815e01e25a2c38b1f4e43bc5094b4385d218ba5a0c50b0e5d2cfe1b48e92967b092480c4b3b91ee079443e4917808a245c1cc4aef946609923bec69b0ef9276e4ed804e95db3e4c3a547298e52402254dc6ab1fb129462968478945f3e4c38c48a987be0f844548a2b884628b2513c09f2012102451349dd832a3fe24e4c54d15cd26de0528e1e934314942a349198bbe4462489c295012922a605880ad07c1223e0178f748e0f417438344f1819242021acc35909e2100227ec4fd204e13e241fc011107d21c61498f3a90db17b42bd486383fa3daa424c84917362e1a424c8490426083c6e748499b6e08646f941bf8a6e06fa41cc0a304e21a2a410c01900220be4401481b8cb619c2073c0bd0312039a403c0331b711f0e01e8a668f8325dc1a980068f7b121c52d84ab008627323c6c4c514a11da677684c921b91bae52d804309550b7618682b905b91afe22990168d2717ac2bf468582e205a46124659861a244a309c18b01521afa2d5c2910471167e2cf8ddb1c6e0834701459f8b3e086c1088dea8b3f370c10a8db08aef3e1c74844e38c6a143c3974441888205bc0b48c3a888330a40b88d3887cb0f946074421865e300a20ecc15193605ac65443e9992a05ac65143e5994a05ac64b432f992205ac64f42d9865e0b621cfc30d15910cbe2d585b113410b664d185a7134907d62d989a28387084c62a40818046013a024c681064a14b431d805f0136429416c8a5b0952152c2a384410386043c51583e501020bf456e8671083a01240fa839f06660cbc043820d0d5e086410d86e9037e06245a58b3d07a615c42e082931e7618f4169439f8136429452d844103860b640408a2b0c761a0417e86710a8e017c56e841d009207d4014854b08420f9422583250a5a0d0c4e4838507a60e7c2f8823b00c61abc37481bf031606245a2439f822e138a024c68105fa15dc024834304b207b2024c57707ca1a042a5809b064a14b41998f49065e0e7c1288049037e06241f48123042634521f4c42100be2cf410a8b4b07a62d1a024c25104760cbc04d86e50d560124031827104e6007c5c5439f8aee0a9e21085f080931b9435586e3065e15dc210809b00be08ec128806300922d1c1e98d0902322cf410a8b4a8103429452d8441038628ac08782d9064a14b431d82a704763bdc2f680810f1a07d2040c09b0052018c35486af0de21ba40df81850102062c0c38189184e032408182d7200a0e7c0918d1705ce34921cfcb4515622cfa153d0a50882070c153839f03e90f965a18123022e348a153c2a70d02152c16c882107a614b419290a505b21a042a585470882070c1f2802907d2090405b859f022e04645578ba48b3f138c5578b3e89c7048c10e8d3087d3026c03189b10d5e1ba40df818b03122d140918d2487cb0a9c0e184410d02152c16c90a5065e0f941cf81f50486205410c821b07a62d2a1cfca5b0386043c021839e87cb026c8528a5b0882070c087804305b20c942968189037e1b94355808703ea0e7e4c680f8854f429452d844103861a042a5854705b214b431d839f07ca0a9a197c32f0246045c68f432f865e2d021f2c3ab1456043c225804301360c9444789c916b20bd407c9027002a02ec6138187037e1b947cf8147009a28bc5d082db17710e7e04d90a514b611040e1810f0d02151c2a5804305b20c942968ee309c213d46138187037e03e437280bb1f3e0522153c39f07561a042a3854b01360c9429682a70cde10841a18849034a07d404386af0dd206fc0c38c270192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34546098279180a09cc603827f1816021405d8017001e0b5c8a582e705c22ff42728f170db21b747e7823707e2303481a8c01038e1a340118b071412342437a4d158502306c0c2844d1a29353e29984391625349e0c68d4e93ef06844ddc9bb009d1bc634f872b181208a6605819510e22fea0e5c69f1f261a841d589e907a6302c6078c0d182a09fc1a58e2d180a072c7ed80bb04520a2c60d84451f8908a67168c0513d2302c35286e90d3e1bc40c289e113ee0c9411d8bff045241d4091818b05ae2ff469381ba9c5b0a147684ce189c2146a626c0b321112a8e1ec8ce1180631345514ce1816e0f646704dc58516408a6a0c20d042a30043668c1896170d2c22283af0b020e8c84586a7004a27c65ff821b8142048c0274211982a27c41088c07183202d42e7821b1801084622580b5030a30647f88211180527c605a844b030a27c460380951fe20a2c6018c1b138a2a8e6a08bfa93e33cf436680b50896303c0c28c0d06960ebc04a8c09040a2ffc0538c0113e22fec0c48f8f088a306c14a820d18052a4e0c2826f04ee34c460342118422085460086cf180d26ee1e68c14900b1cfc3c741a181522ffa0c2cc0f030a06820ecc3ad135506864dd8c1315262fec5ff81a3182e14dc60a854515460ed40858804830b26ec609843715262fec0c281d918062ffc05481a1181609fc7e88fcf0122023c1d583a7210e16043038c1a95472a4c5fd81a3182e06847168c0a952730545ff89bb182602a46e28a9293770764601808915462c1c5ff8b0b18323ba46038211181230042e789bb182a3bb45fd87271e0e2a4e08c8a929ddb2c2c60c8aa3160e076460183ab07aa303c606858720893ba65858c1903b237ce10a8c0296172a8c5838bff03b2300c4eb89d516ea301c13980a716152dd61ec80910112023c15889e108f60cf48574b0b95462c1c1ec80891616043c02e4b0b96ea305c7228b0a96eb2dd40d18bfa96eb06947748c0a96172a8c58383d9030a1a2c7838b0b15262fea585c08916e92a4e0ec8c0316162a4c0ce8d38961706140834aa3981e37cc605819d17fa2ffc05081a5182e06845fd8aa303b2300c047844304262c2c6038279180a083c7688c009be707646018185011e09fc7748bfb0346305c5ff80a11be63bbc6038f231dda1b8c77d4eed830a3bb2791c32513c13bbe6f98ee917f62ffc05081a3182e06141938eef1df7070429a8c149ddf3ba45fd8bff0142068c60b81d9180609fc0c286e31ddb39143954ee983b23b761618c029da309144fb4aa383422a8a757cac10471287e20b847683b3022404781d917f63abc50f8203002230ee61d80549d5f0224047810f1be63dc458341d98112023c101801103b2043c02a8df3160d07668608c0f011e080c0088089143e01641468c0503b208240c28c1b088a09f430083ab17fe0f6460980a90d293a9608c8c149d4319cc60b4a1f960e02240478203039a300410c8c0705662c1c6048219180e0ccc50f8bfe921b06844864e458886303a716c089011e043c6f98b0700aa00447168e378406300a716cc151be62c1c5ff811917f6066c5fe810f0112015401b8c0104fe38b41088c189c5b048c583810f2016303402e83d9181e304c0548f7c9be730540918bfe9bb711146074a1f9bb6306458380a1181606140478f47051a08246008c050b26303c60d84451a2e1a8c50f80809bb7376c5834def960e3d1c6f4c2191801378612282b09bb7424410e81cd180135861388d61180d373e1468c049b8b2e6c39f86d09b7341246004db7886e1cec7e78f589b6716041d590a3181d36be05b8d571825358605b8c131aae303c5ff80b3160e02dc60980971141355e21b8c0e9aa7043c08b810d17f5353e21c8eee9a9306947d04d4380723faa6a0c0b50b9e30041068c09180e27a469cc2c3181534ce39587369a6302cc04a4d2782ce0572690c18b04ea1caa68bc27b1fa134561398279180e43646024a8b86aa2a2a5c6cd09015204fc39d8b9b18290816137827104e609dc6028c03040a306a41fcfd11f9e342480446f58746161c60c414583aa073417b826b0bde075c17882630402006400a818302be051460980b71df6286404a414583aa0bdc0e6826b0bda17bc11d8c050b020b5c0e28457086e051460d827d0dea0eac1d6883f181905160ea81cd04c630040a28c19171a08745834b8d83aa07341318c13086e08ec5ff80a91a2a0bec0c18b8d1a030ccc60446f58452324c37a4b8d83aa30140eb81c5002a302c1758d0104f605747c48b8d17f934560ea81cd20ce098a688cc010436301a685c3d900b902ae05584629a130ed460a4d0183162ffa679c445074d3386885805886b3113c1ac4cd3814e2ffa652c215041a084c60c8c01160e32943668c12994b162422280ab182a2ffc5cd83b51947324c39d4953882e254a64bc2f9030532564388c0899273f3c1d34c6b960e287e1de8c1490e32ffc0c3818d03162ff460b8c0b096612d44eb89d5143e21c46014a1f981e26fc0958b07182a0ef40878a1f0d7e306a50fcc6b210e001450f4c6b888a162414089d713aa0e8c109820f1f9e422c6038c010d4e321c7e88c6b021e28840278bff181a00740c3818d03162ff460b8c0b019e12d425983331e022a541aa801a990f02845ff4c6b937e31565fe818717fd27164e28c190422) (ReplayFast.packedGroup 6 0x92e1e98c0d0696081458383d3181a009460a83ab088a0e8c84586a713e1068623b833d08f505061088c19030a05146078205160e06846088229181a0ecc6078211183205140c281a1182208a4606834b027a306c222821d040a2c1c1d18fcf05c20acc6058bff050a02840a0422987a6287a0d0c211030a04f460d82b3050a17446024185981e304c21b8205160e0ee40d08145043a092c0c28c05056630241448c0b0452324c68b4185830a3b5a125c145030a3fc46018c0f0496306c1458094849710dc1028b070772068410e8085030a0a041078c0118120ccc5ff8c0b0316156460286f11a2e3f3c1d180051aa6013a0aec28d209209aa0a2cc0f01260ac42198093040a2c1c04281850476100433782b3049609646028c010392083c6018c0906662ffc0c18c0b0142062c13d86bd209e416c37c814520ea0572200c09305660bc64eb89d513b2302210ec21d1806160460785890bfe306a10ec581209d08461028b07042e08746dc8c02840b10ec2c08401040a165460342058802084460d8205183206141788c13089a025414a8df285e3100421d8581181e084460d82051832061421b83b70b360a5404a845105e2304439d834f1701100621d8205183202cc60380b51826303c1db84370b02100465180aa8877081460c843b18061304045808d18d513066078205183210ec60185870422306c5ff81850b361304603459b9806081410a8c188b2b303c1088c1b040a30645ff81850983035c14584c10566304c04a8c11064a068421b83b708a60d3c60b83a3031a14dc3938fcf0dd21cec0e0845d021e2aa42c9c03900a9163e01b90828423081460c82110b06303a108cc0f0422300c6528c07138a30245fd82c318160a246264559850a3782108c2110877081460c904f20963442108c2050be602142cd8211006e073400d85590c0108462f982050b360a341028c190422304c05a8185180a34447f88449075317446084211982a303c1028c19076e06842228bff19462e6a102cc0f0876301c1028211182606845ff83a917f630542c6c437031204641da86948877163421d8c1a8b1b08446098bff030a13046078b8d182110ee5048c0d181e08446098c15078210ec0d08bff07522fec0c48b8d06963e3c25f8c11089e2a4a108c3a907b20842260c451051634c2200cbff0a7630521d4cc09010a0614095810c82bb05745fe42f197fe10dc2298c171a1214dc05542ad9fd2305a0e5c02313e10506602818b1a2d04f660c81cb016a2c1c0a08c07027a084c601413d811604f20e5c1410396301a108c211097d072e22681851226300c1098d41160d050660c844d13ae275405b828b1436050423b81c79812053605b89e113b217bc15841418b26300c5518b0707560f4c60a8c0d004a30245ff80a10436072c1078c0081af02dc6e240d3830a2b945838c070426300c06b8dee810b061400b80d317f6303c1568bfd010a10cc2228443087a10dc60d8c171822304c27a83f9203a077406bc295052e34e4601408597fe050406b8c17029a034c5fd80850176062417841418282300c60780d317f6071c60d82c318160a246528c06838f050460180d317f60a5c69c414197fe071c0a08085050e301c66980d317f60a4c60581951fa23edc05d800f1eee1e1c0878b071b66016a0a6c185012e068404a844b1825035e0a68c0301a6144c1568bfd01ae00542608206829b034c5fd82c318160ea46038401030a0534604440181a62fec1448d388753034c5fd8197010a02ec6698bff05e33a947bb42ad81a604e406c9068829b0ccc1904141802a081a069c14101a6306c14a8c03001e022c1458c07042630ec58340d3829a05040698c07050e300c15680851bb63e244e286f4829b033c5fe814101a6301c1448c0b050a301416d82ad012602ec00b8f9f029a174468a40d385e2300c1d48b07002a034406989d713aa087c60c82070b2a163a1d4c1410116003c61d42f1994a303a156c0cf18a908de27084008283303c0c28237012a050460581c718060ab460d8ca5180e30241998414855b071c601823718d6306406980d113ae27542c68606846f050460581c71806033c5fe80d1010a023421983a9046e303c1568c1b107a114c228868d18250ab66528c071812270419982f105591a3660b8c11032620fa1d4c1411816071c60181a10d1a304c60d83a9181d1bd66438b068753329460382e193d2302211bcc95086602340a08c0b038e300c0678bfd010a1a2c36d82371836303c6528c071a020aca11bc0bb002a114c2288c17182208dc78b4141819e2ff406880bb002a0c0c17081410db61bd42298451182e304478b82db07511bd617081c71806034c06889d713aa1bd42c68c6b183134562708401182131ae0c28215042e301c6988b068deb181c170414185c21a340678bfd032202143458d5705c2033c5fe8191010a071c601868d0d16061421980951c8a305c6098141016a301c36ec213160d1a360c28097034202542268c1285c3061460d82e1012e068404a8c1308963a821d4c23318090b8660d80cf17fa06440e38c03010a376c7e88fcf0212303c1d49087181a0eac6df8c6a846708e47b38232846f0b5c11c4085810a09bc0e3c015040502161378c030502306c3028c0304fe302c137818506460a0460d84511822303c1a78453182e)) (q (ReplayFast.packedGroup 6 0x38669182671f6e1b9c5858d9081bb04d4335848704fe0b3a016c52d123e0bfc17b866b04760c1c0168b8714b61ea407c80bb018e032406e8a491a06152c25c8ee3018628ac2898d6316be30bc69f81170142007c3c3817303121b2c7db86ab0dce300c0e0840d0d3a1f7206ec02d05fe0c1c17d866b0f52152c515848704fe0b44568402d860e247c17f82f70cd608ec07e86f50a4a148c0b0802d193633c42a5841d19523dcc129825f04b628ac0c38cf519ae32f466f8ced087a0d3c13881c90062029c09d8aba805b0bdc17f816101c60bc40a18d5f05ee0bfc07182f10286058407e82fb0cd6152c20e8f7304a6097c12d80b1012a09bc69f8d631aa235346a280a7005a072407081a901ba2e2a070c7df0fca06ac0708b8a85e30bc43f340e38fba038c459430785fe0bdc17d881d103e0c1c18d82cd1ca1302e05a8d0a8973121c25c4c0985f6231a34ec3070d39300e04d806697ab0c1416f48298a0e20a248fc2fb05ee0bfc5ea8c030a26231c4178a7911f5247648e84c5123d301e47b882b03662312602c109176d300e28e8bd4980301cc07c4bff891e13f452d427f8c7e1bec3de84bc84f709fc13d8de697fb154c2e14bfb945a098a5efc30b128d2f7631084bc97ab291c50a84be94b304e452c46198c421864313862d1d5d2f4607680f500352c2e0c38b0a93ef17944fb4827830e209a36ec0250db91636054858c973702a45cd41158cba045215bc55f056d2d3621e8b4c93af02dc4eb41d9886e07624dcc0b71371101e7cd8406974f02648694b8d82d23fea5c3c4870dd52e060cd8f5c945702c451543678bbe0d9a4fec3ad13f9261605e8e4c81ab03547b041158cca2612089c1150225175e2ef85d6915f14044574b699f8e3fe25b3c4871e4e13e40af4b6580823caa585c09b170d2c1e11f905495cb00fc1a9841f072d287e2248a1e936b067454c4331866226d2441c4f51dfd0a461488a3c906f046441b43b187622e9a156c2ad11060ef41da83af17a90ab61568ae507920f045ee4ae59d060f345e842ad855a3a1256dc3d907ae3e9a149c29304111b5636a86fa955f2a8c0db4aa98dfe0b12551c5ef0f012a4e31e90b51a0e07ec61e4a8b80d602e253cc1b30aed0e1e07a8387095d297e50784bc8b2f154c68390f70b2d29160dc84c71f450ace34082fd14f20aca50dc375095527de2868a5e93e317bc52242ad855a3a5a4f4c5bb0de5277e2fa89a4885f17ac1fa837b085d275e226847a93ab3b5c6c641518a5205424e2c1e51201270606882be9377147450189530a89254625e80c70bb1244e6bc8d0f022e2e3a36ac48714b612ac0218397002e12dc36a84bc8f170ae43c546b380560dac359806491c7172478148a18f060b3a1b2c95112ae0d944b44871886e2282431c189037920fe08f89149067047c3d94827823a315a349c3810d251f8e02f823f15411df600a801912c629541cc458f8d023be2122c2450b1d01fe26b874b0e9a3e4c37383a1010601fc0de46f9888614d41d08aed09ad1bd633585468de310fc29a851a8dbb0f247e98a1104351b0e08f89151ed21eca35ec0bf0d851a560bf803b02f91a36431877d0f5d166e304883305d51656064815e8ab300ec03c44c1898a28fa21dc43b09822da41078d76898308641068b66887735b45b282131ad510ce01b805a8833177c471440185fe05f21d4c49109790e9e33589a08747005c00980f8867b23ac071882e85e32394071882685c311247b142dd88d610c2159c68115b50ab644183c517bd0a062f7847684f30dfc25842738bda15f20a9c2ff02a63c3c127817a84b3089416e424b8bde06da114c687085d087631d8670842317bc3f14205883e44d2100c0c920ad07be185830d0fe1072e17e8342827b02a44ef40d3815e092455740858396300c0428bfb01a604f46b08dce83973024042820501a609fc6058273180e0ccc0c2c12f0599034e0c28c0f010a2fec1028437088a110c6098c1b01a6305a0c2c1850396300c0428bfb027a025c1028b071e92300410c8c07016e304c5ff88a1181d072e0428bfb027a025c1028b070426301c05b8c1317fe045c0c4872b0d3e072c0008f76839704f404b820513762c1a0c2c08517f6302c76e8185180e302c1028b0720923004011813d010a2fec5ff8117016e304c0ca8097051a301468b86a313ed06161028b070432084c0c28c01039a300a0e3c08b0405061609e808b040a2c1c1098e36828307345454085840a2c1c5ff808502463052042c085038e300a042cc0f030a3e4c09e814117fe02dc6098097040a2c1c04283b9086e421c80483a7183630442c09043180a09e4896818d10e20ab20e3c1851f2604f40a080b718260814583904f0b02303c6d7909c830b305409e8205160e05040c28c030d3e02dc60983cd039636e20c2c69f027a05045ff80b71826025c1028b07042e083c60c8c01181230541e681231c3e30340f78c0504f2303c21b8871225905066038185180e04f40458140828b1124114413d827a05140c2cc03040a1b720a2c13d040a2c1c0a2821f183105166078205160e051409e904b1bd105160a28295183604f41008205160e08646008a8f181a2c2c60a4145827a05061028dee827b301c10e82111832275c4ea8c0f028a061409e8c1b0282092c23b81c7050a301417884190751) (ReplayFast.packedGroup 6 0x12aa466c0b71fe1230e1a5836a91432e5c5c1820d176522166618b25041e32c243ecb731aea2dc41078d8090eb2bf40b881c290c310dc1d0481f89c2052240ec17d157205ea3f4c2ff00ea17bc13647e185fe17b486845638bca15342b147df831a06f2313c2191731176e31586210c4e18b42ce85db1d99186614786188fbb16f41c286530cd229ca3bcc6390cba44fc85847658c7603342548b648ea3155c0e6857a8e9300d402c45b58b6a2c02384c70902de05ac6534709810a05a461f45b5973e05c40b48c2283eb07d42d885b512b907d60fa89608e073c944cf46f790f221d4261887c8d3b08f46214601801a09b20f5c037039a07ac0e341fb85ee0baa0f5d04b03d607ec825436f893e00bc1b741fb806e18020f5c1fb039a00dc0f8855303d518060e68f5e83f70f5c0fd81cd209600dc0f8856f0c011a5e01b81f08cdb278404982d08ccb19f457a4529807a07c2228c45107f513660ce82e516ed12e6044809108f5115617a82ea881b3adc76090ce838f071c02c43a78a52291a19ec63f0b7d0c7e19e87ee861f0c6c8a58a6e860f3c2413342f184e23f42168c0b708f509fe334854a84ab2d3488b9008831f13cc81384ac801b0bec46382f7001a247c0c788bb11f60954479425f84fe097c47788e684ff1f843f484c30fc9097e26884c71199096e319891884ab050c0d983050e062f52123c12f00b202cc05a8e4883532ec449b4191898a2ba20c7c2ff105d05ce79e909e82c317844b440bb9bae38cc1068dfe805b401c1af8272801b3024016866b001a247c17f80bb11ea20c40a1902d0e161eec3a4907e81773024016866b060a0ae42a385131ef21edc3dd87950dfe1c5471d400d8cd61d2417b8c090c860034296891f061641fc2bb8f8b0f6a029c38288bb057240b434b8e210232099c3688fb70ea21b9c26c81bd017623ca09dc1191631045e2f088e081f3177c5aa40e3890e09fa070cc4920a502ee2878143090202ea06ec13b0dcd02ee38482de805b0bdc45d400d8cd600342a5401d861a1152006c2f7123e0bfc1d38161001a355417b891f05fe00b41d38161001a007412d8c2f04aa351401480b7021e14b417d866b04760c6c6ac85471a7e148c0c58a0b083a04b47f88dba803b00b417b891f05fe0e9c0b0800d1aa214b417d831b1ab23554087891f05f619ac11d88a101762d7c0958927025a340c69f801d00660654617841d141502ee17d82cf0cda1994335866f0432084c6a28d4b10c23d1c14a904b039a022c04985bb216a11dc0f88013008a439a006c66b0a8e03840068c71005a037400682ff0cd603e409a813702122de2006c0e1001a02ec620825f04b635cc10c8d8c817714b401685250a46038400680e3021e0bdc17d823b030e028408b80bb1842099c3658fb71fbe1b9c0e0817318d2091c12a8c5f18960724107907518a631e4143831e82e70bdc17d8327063631e205dc02d001a011c070852d0a4a148c0718117025e0374087891f05fe0bdc17d8f7304a6097c12d8b79145602ec0c781730636349473e8e291bba39dc133834d0392008c442418f9c4a37347238e411a3e07245e1826682e702840c38327038208643738d0d02773edc13341178252021412f825b197a086466f40e3821e247c17f82f705f602fc010831b022e028407186e70dca1a8c7cf804f06a20c3463c8e7b14560ecc73b41179b4236540c88c4105fe3dcc129825f04b628ac058809504de36946c28d731b1a366c1a6843d0392028c3b240e3830e05a405081bc801b0384016810f0a5a003409d81171e0e099c071413b8a5a00b4070800d017e043c17b82fb0dce1b947db8f9f04ce04ec0b4817302560c6c58a8bcd04a626cc5d2417385fe19ac5a480f91841045e296802d01c20034087811701c704ec0c38169037a029c071812b1842096c68f413b96de04ac68241178dee036c0708525005a043c29682ff0cd604140c7812f022e03e409c82f705f608ec620841d037a029c634824718be41d48398c78822f063c06d8139021e14b408b8c41083a06f40538c69048e095462f81c91895045e06d8105025e0bfc33580f9943a3114788400d821e247c07c82671f6e3c1c373800d022e04b458a825304be2e940e48b84822f0214129825f19ae072465e400d822e03e40c780c1021e00340968ca90276029c0de400d85fe2c547b9825f14562f9c5c2800d17ad04ee09c82ff083a3dcc12f8a2b19ea32f40068cec822f038c096808504b6337a071cb1504b62ed2070c0dd005a043c296891f05fe0bdc17d823b01c2038c0b581871616282c3738027003e3edc13380f981f204a40968b4881f3322c0958b3081c7017c29185250272043c167889f063636540c880e3083a32a405f802701f204ac5b78da1013241e403183b30d521aac6cd81f91dc6051c6d2843d061e3e2207cc05f027210740878d05025e099c54680b50d9a1b2c16d8d730d56361404389d481c7043c094812d1a0a2dbc13386cb1e0e1aac352907b174e100c1d580e31b360ecc6d040e39e362c5a070c10f01c2043c17f823b021236440b5818714160074013810119c9037601682ff05ee0bec33686650cd6121c52d85470f5203b406e87bd024e12d43bc8bd116ca3ccc46140dd8cd6151c52d902701ba04b46aa87a914b603740968a2b18e2296c096810f0a5a))) (q (q (ReplayFast.packedGroup 6 0x452c54088fe836b134c32387930ee2121c255835f1d2623da0d6c801035300b42668941030300b426a81a9028f018424288c4824b17ac1bd8428805b1fbc01680610c8a1e6c369864305aa231c0a38873063e2354417804d035e04920a3c4ef005a190c16a8bb101fa0c7c67240cb835e21aa016c7ef0b1600b406540df95e2159a065c061135a2d545a488eb05f2140406588f2805b231c06f858b09de14b403086450f3a1c543c88ebf0f321bbc3c987550e8625bc4758553061641fc20684470bf616e446a804d005a0a940a388f300161d040d690a71175051e28084810c92401c06d835f06c60604470402d865a08840da81ad03c200b400540df8b16231c03084ef0826059c322879b0ed61e643ba87930eaa23ac47d81b9148a429c2a08513087222ec22b8a4b11e61e34324851706be037c7d388e108b2116c51c88d5028e16e436d890503fe1a2a2dcc5b90e65162e463864305aa13bc03086450f223afc2c58a5d1691162e4b7858b10e72354026887294bb2ec459285c31cd513be48084ef00c219143c985df14ba29cc3dfc7bf09c61f92539ca5d09de177c4759071105d13be48080610c8a1e4c3b88d3b03ca297432287930efe220427788ea94bb018432287930ee21dee3bd8e9294ab09ac837826c93a73d4477a818289df13bc3b488e090e7296c77a8bc081df03dc0778a4c90e33e9c4c182108fb307944394413836e018458b84130982178c3ec8871110d26b62f1888092df32ac8674969a0022d523fbc7d51f861fda46fc82b16c6237a3b4c5df15f2153c3b484a383c20d7c251406b80d60252465c50916a921c61828efc8bef178c5a041ff8aa217dc0ff484b92d2212a435c841037221aa378c0990de11f8e04c8b0689fb02a427e41bf815206fa3bec0a110e11d7e2aa8a548e6b16e452e47078b72232a2aac5551601186617186188a63122c29847038cba42c236ac63f0da9130628384c08de300ac4e9419383261d7a35ec5b71525054e15e815285370a6c3f1460f80221df22f4c18d0de1048609086bc8bb7029c690413d831a04f227ec437135906fe0c681be894724642518a12820713f41fd8091020629ca254c62f06aa12a41ca459780c22d5229cc6430e050966030870704b11266318854f155612643074413928222741128924852b196c29c413385663c9c16940cb82ae3e142f4801501963c52030ca7b00c2455c8aa8ee5022d018614a91570826018409991551dca1d4c318872f0f263adc14a915708260184099887a8a7b19a43358264852b29ec2d19155052a19042cb854484b3227412c89248a43144c83f415582aa2bea209c64314fa455c8aa85a314ba0a545068520856b095c15a414b913a3f0c4924061a2aa1cd420991570c86168c53e8af3105e455c3218a7d1dca045c030896f11d501868ab864314fa3b9431c84130b4623841f0873311960f6c2ed8a1d110214f40a581eb226a0fac0308c5d156a08f4633496fa0e21fba427c84f0a2225ba579c27f1771286e3408c448e6b29ec39a8bb122ad1cd653d9157162223ec39a811715e623aa39ad157105226bc88f441394f6455c5888a7b22ae104c39a8eeb102125a627f884c8e6b104c398c57712d1104e8ab8a7b08263bac50d887708ae18c444088e1105e0fac828429594ba232c14a90288827286c5bb887708ae18c4398873511022384417806108260f8c50183ea96ef21dc318872f0f2623ac85e88fa96233b948aa487b90f623ea50dd1550b4629ec399cc490aa61ccc465448d826e031c09a437f86fe17bc380827914e2122c2468c0121cd25a64b4851110b51a162568a1b17a110862108685162234d25b9c95307bd2dbe3208853890e254452d4491802e12442ec45db8cb6168c24785db21ea214c5814b5f941e12fa3f8c7cd04b21fc24b8ced51d7522662ef85e31131232e3208d0690a704242b347a38bc2232a1abc7a31d7e41fc185853506ad08762f7821c902325c4408885292e314442828970969322044638225117524c64558931044a2522592c5530c82121c5c387a906fa1de258cc88104b222ea4aec63b12b9217e5e88a5a909f217c281884e92df14144b74b17836e251c4538225125d15de287850d10a514e62478566844b0894563452f8a5e14e42bb4b158bf2002a2ccc55b0b311fb61be87ec96030dec5bd48299052209428588e695cf1a0476d47d98bc61f621f5c8e107d623ca070c5ed01c12b46045809308f11c0e26787028bab168c1bb8a4d0af104ce1c285d4819b03340994abb8bc20fac8804a8d8a122a9a539d02b089e13f20a8c48f02a12926098813501e2016227ec48909f927ee375801a871b0e3425684ab06f22f421c6c48b1d6a2f441c684b08a53099429482689053143c414446988d2152a4fbcdcb0685253e2488566908b032407d4843929e210c42240e78222039a4d9c07502fd0b7e1868ebf1fee19e428989b305bd275628a8f9c936704e4815499f8a3a3ef2159c2b31f792426185830d121125863198ae692bb121c2b3494f8a0a14444a748438a06210a49bc08b13f5246617f89188097012c132481d9752290407984b10a96151c01f842309e62072493c9f1056d247e2f790e489df27dc84b418185fe01d4509818107c613ba48cc5ef00ea09aa257ce951d1613946ae439187223c2c25748ef86f2) (ReplayFast.packedGroup 6 0x52c16a8afb02722f5445d414b8a5a23ac030814b0a0226b45aa414b8c8e1e7438a87911d7e228c18583291486433c83f85fb05461032062c147005a05544bc800b118e043c0a581b702ce018432387910dfa1e4c0b685e32272221c26280c4829706dc03086470f261c140a5415580160554884806108262d5416e8181905e143c475416d80c2191c3c98705029613044978fc3114d05560c088c7001601840a3816d005a3c9c0aa86470f223afc290854508d623542d784c912610606005910900c2051c5aa816d0a0200b416a82b7132505b6016800b028e3c9c4c482b704b10556884806116aa191c3c98705036e06d403086470f261c143d88180801705540a3816d12f2231c03088eb0016191c3c88ebf0f261c1441782bb1175002e32e8061118e05b40a3897902aa06a432387911d7e23ac29686390f3a1c543c98643105e25bc271830b0652290c867907f0bf6190477285c90b8e029c0d585f90a262354167854500161324728846709c2389c7318619217506a64bc81a911f621ec41790df117506a631c86430d0627c20aac8c7028e01d40b689790c7217bc00681a90cb605441f9848f085e06e40aa851d14fe08842a2864108de2d945ad41b9801a196c58286430d0506a603086470f261d0c53f822101b63b9447588f303fe23520b6c1a9058e231c030832b037205b48068b5482db191c3ce87150f261c1416e892510b62f540b68e9085bb1ea41af89bb155623c4282882a835306a40dcc2c700c24034323832d0f2506a61638147118e018401681a911d6121c25687a906f226ec0d741a983721ea40d4835f155623da0dcccfd10522d520d4c00d0c8e1e6c3b587930dbe121c4d784ad0f52235406d835f071a133c55581a9037220aa163c14700c20b7448042bb868a138a062c705060a2f5485381870e0a0ae45ea82bb058e031424087aa86cf3c445c741b5898206d44968fc3114906d603083670369104e0308413105244245aa44138c8e1e4c31887a906be2aac43f88f70bee20aa1a2c3451d650cae195882916aa177c45b8305180e290a195c6470f3a1c543d4835f155622dc603832a881b063458a43458b92433a16ec5df0c8e1e4c3bf877105b90cb6271882e85bb153c55584a31a750b562478747157e3cc20b0c5510bea1eba0a3c06102c2051c16a873106590b5603087a91376045c152c81116a9051e4638161005a043c0b380610c8e1e7438a87911d7e14b418590cf20fe0ca452185fb0bf2051a0ffc4c915d1051e053814682c305840ff8161085200b403081b71e4e0b7432387930e0a0b540c082a5068a224a0c0c8971f86060216ac6470f261c1426282d511220d167e1891c82c301840b0911f065b045c5aa4161805a3c9c2148061068a058419682a511b90cb603086470f2a190c31889650bc21a44196898082c3018401684291e4e0d1432387930c8618c4262832d09d205843974345868a43e42064345898a104a16ec429005a3c9c030864705ba1e4c262888b068907fe88f81fe8853111c030911f0851111e0168f2700c21d4c214c117147d104e4b3840d8ea62d521bfc01f134d0d16318872f0982143449d432d8bda003431c865b06890b7649f893905ab178446542bb8c622b1c2e5878a854b1784112c50d16a9088603086470f223afc4b741ff80c235a20f7cf11141209b20dccdc114b205d20dac0610c8e1e4c3bf87910ea61da415b81b50572089424c8878836b22cc28388b4835f03cc17b81a917a106b617b81a9857608b478787db0b29051e0c68834805b01840d68147035200b432387930f96178c3df402d8352051c0d6802d00c206bc32387910f3a3afc38a81b5037220340ff85e316aa140411081ef11d908863a087e683ff1d6486785f30bea1cd43eb41b9805a06b40a381a9035e06d403086470f261c143b881b903fe178c5aa849d0a023a4c40787410fed07fe03083670fa906e60a381a90fc906d603086470f261c1432187d1036e3f0c3f941af8352051c01681b5035a1f342f187fb00c2191c3c987050fe21d043fe850116a906a6030802d028e06e40d781a8837300b426684d5028e255c03081a9005a06b40a384cd0c8e1e4475f84d30372060411082a50bc62d54030802d037213340ff85eb070211ac16e872507b90a963ac90cf0bea17cc39a889a844300b40d68147099a134c0d48061037222640c08b5503fe00b426680610372088415b88e88443133445941ff91b222cc281874111c906060db8922828f1fbc016806109aa051c0c081b90c8e1e4475f8bb1044222c20a3c061028e191c3c88ebf0f261dc43d4835f1d262dbc86785f511fd06d63fd84c50ffd06b63f781ad005a01840da81ff035f1334323879d0e2a20940d78e9083ff133446041b5836a00b426a81ad00c207fc3d48bb112f226ec42187a316a907fe03086470f261dc431887a906be3a4c469837f11bd06d601684d3099a239c016806103fe06d20d6c7ef005a06b426688ea8373191c3c886fd05720c141638119148506b601684d500c206b432387910dfa3afc0dc8221176224245218119058e0ae44584221964a25ba0ffc4d309aa2ec446841b980c2191c3c9877103721ea45b7835f1d2632ac57f88b68373018401681b509aa191c3c88ebf0f261dfc3b882ff11aa147c80087a9170e2dbc1af83751d26)) (q (ReplayFast.packedGroup 6 0x13062f58a36893718d4475447b8bfe277c727446d9d8e23ea220c633093510a615088808827079444043ef83ca1f2a1d1c42908250e661d18530868f19a4337834686ff18cc286855086e7153422040f185fa03c20a5cac10a2d051e0a584ff028e13a2168ca2f118507d6116882083573ad4342416d80720e62038c071001503de03a82ff14fe05b40bf40c588da3cba038c06101f20bf4321855f0c4a031431d80f716b201d42f781f51dee01c428f8115035507d632387930ee207d41af8e9283eb03e4062862501ee191c3c98fa7142611241f1807515ba1dfc0fa814f1b96443476441f59f4e284c22489af05a211ec76487e901163e5a0d5cae706e607d207bc64301ee1a0406280f90c761894493881d05a606aa1b9c5af00ad08463b88e9281ef03e40db84c480e303dc038416d81921dda062c625098217bc07c807515ba08443118615018a28cc1988ec8818b084430e86150c4618a407c8625098229fc03a8add019217bc27182fd0c86157c36f82c105520cdc48c80c5045a053c0ab837f0b8a05b4078846510e10cde16f8b64842303e431284c100ea2b7453f85ef05fa190c2af83731466404476482a902ba0cdc19983310422142c84a8aca86e703e431284c114fe01d456e80c90bde138c17e86430abe0fbc0a7815706fe171407885b105820aa40b6858b08ca0dcc5a9887086ff01d42f78a7f15ba03241bf85c5a1ae1ddc87343ef81f2189426080750bde29fc56e80c90476100c17e832502ce190c2af86c9021e16c416082a902ba084486385bf1b2631cc729818b01360fbc0344211a182035c81c82108b6301d456e8a7f0bde0bf450286d30676185c28584bc86ff043c53f807504760c940b3837f0b8a2b6c1d586b90b62184436fc5ef13b21b4e76487e9039e28a2364cbcf01fe004452a4611978241e463845b1939641e44f9437f9cd6043c0968dab1d0232145f9818b06fd1306271855f221213022d7c0b51e5d142e30d861081e303c403844e38c4a138c47542df803242b207cc00b00c203e2117c5e7110103e611785690bde20bc16f85af0c76163c07c850b11f516be32387930bbe18cc2d788290e5d16be475856909c716bc2d842df905e2aac1af822f0c8e15a42ef87930f222d54271850b11d61b2416f912a8d930bec3408ecb095514fe38b87a6845f08bc44044c58c8e1e4c3828b188323215c41788f311d623ec26281910a2a22bc0b4853e8b63286c46a456991c216c42f181e10bca191c3c987710ad20d7c70486c90da50c0600683008bc3178452a46d38bca1cc45aa46c994d6204227fc14b1095051e27f81468917122c47746af8152349a348c5e511c1178e099864314fa178c312c6470f261dc4470877b0c8e1e4c3b886248c933b0c313c30d1175189659f88ea8bc704cc480415585fe05522f0c03b0bc5158e7cc856316fd133e2be83d70af50ffe080813682072ffc5308a6b06a6040a0d5c68105fa06aa1c8c7930e860a9214ccb4f0fd907be43b88f30d222382077c27301de3c72099c299026607bc5d884ce83df238414c8133022e2a3447d413383de002c3218132854b2644475429980c2045c112c8e1044a23aa0f7c11703de1cc42cb41ef83de447c147c1170b2d07be03081ef070a12ac53588110c5209cc6b441ef80161a0431c82a505f617b458285e10c4a188c1ff839104e615ec003851703de3d341478a2d05321b22152c06110ee1ea44dd82a48c33375c5e082191c650b7e16f892e898323ac26088fa899f23ec26788d48bf73c4450482628bf337446fa820d1c5d178e28b8559011608e22f0c6811035172e6638b29041e32d20cbc19716d1172610b8df08b73278427b82108b171194218456595a227822b1cf99172a08345d745119e02157215ac03d05690b1610682c48a0b1414432850310a91416288850512e511a615484688aa30da42b144418c661e921f4c44107d202122a7c5e50cbd150631989c8864328f4175c2eb06420bac0ce8f0e8a730f4c2a544998932151a253c30d0616242a24dc72d094e2b4c3b3849a8a4319dc55487b68a2f2d2c132450f86161db2277c67d0ca913a6285896c89a718cc2b244cd9d5e098a16ac65b0cc6001c3e082d483eb17140fa43ef937a1aba0fac1f507dd128e21184b9149d12662258476890b067c25f437986f22c22240c4e517d108864a28e871f7e0882233c8751669116e1e48b0888b307f43e3444795e2253c00d4429965a33ac1d98cee88272cac597440d986230cc6744407963e083459043fda26a001c7cd8f4d21fd0de62da820f08410cfe19f8b8e868b2e541d78b92867f37e41dc8dfc865b07f4210432b86563e545c282131b990cae6f886271b690ca604c80a1186d07ce2ba81f2860b026c7bf42dd9b62313c1208de6858f0b1c5cc42d588620ff2163ce0d0766384215dc29720410ade010801f01090a8e05081c084b3101c19f42219d0e2f6a0e1c6290c3e25c2024cafd0092070a0ffc0b500b906e60498ff2836b398470285871ce106ae1a38341225e0a244fc41a9890e296c31f895082db256c29c895682ab196c582414b8a12140c288885c828f1414281884c818b1fa448c82851d5d00b623590d48017002c0aa814712f200b403088eb0c8e1e4c41789ad09c500b60628147005a05544bc800b118e018432387930e0a) (q (ReplayFast.packedGroup 6 0xb045c780b31bd609d41388df51bce09cc39d87391f9e1aac17390091bf50b9e0318dfd012e022c178809d1b62073c51e85ab04760b9c174806885e3100c207845106a637da160c18d00c637f421c8259012e0234160873b0ec211742018409081e37ec6fb8ce11e850b0600f82590d460b02148ce051af209640318dfd05221e3c39d85fd04b23f3c67942919af2018c6fe82590d5d094e6fc8e0104a638046fd834f1af206340578deb00c637f421c8259012e0a446f38f8d05e10a4605780ad01161f3c1278a3c84a702bc6f580631bfa10e412c80ab1af2018c6fe873b0e6e3f3c09e80af1bd602b45c780631bfa023413b82711c0a379c14883fb20c600641a482530b561e142c0859a852302bc6f582711bce09dc70280ad00de0a443e742e982d6351a160c21b1bfd0a5609e873684e7096403180ab1bf9096603182399bfa07766ff83b51bf1053e662814d82aa37ea08ac17113863b3a031c097016e02c405a8c4f171e007c08a8063009e021c4b54063816a2e3c03180871bfd033e5588d46810f0ef46fc4063819e38146bc8063031a062c70086bf1be9018e35286e90d421aac34f81f9022a02d45c78d790162313c05b8deb012e022c0318cc502e23b7c51181bb0fc636c411d83271bce2ab40e78df505ae2a0c1a88d4680c737fc35086ab0d3e3e4c0678e05016a2e3c0588c4f003e35e405b8deb012e02240a68df911aa2dcc1e98df7207a38040aa8063010e1f8c11d814e82ab059c0b58d470192400a0a7cdb10522379a0a6cdfb0e5237e208ec5351c01045605a8b8f1af203de0918dfe81e30b9c6f340cf816e37ac13b80b5171e02c4627801f1af2025c5428a871bf211146ff83bd04361a7c7c9872b031a061c0c48e011a8e343c3e780cf016a3fa406784b509660e841a48b6481df35e45c78913023a3db466240c58e6e3f2a016c4e3189216f44b140038c720bfc03a800314fe26cc064802d15462e8c0aa84c1133225fc047809105aa08e4298402d94fe0bfc4d980c9000601d40b384030476157c07780f112323b240f481e70e8e293443890990c6a0d242aa837b119a035c36685a1168a2a74005810f005a19b41d585bd059e26940628f290652339c83c8c6c805b000c33080f11d92246431a82ff136642640f48a7f0192079c43888cd01de29343a380d70b42155401687e10b8503c6077866114fe0bfc4d980c900ea18e4078874706f610bc509835b05d2436c54840f194fe0bfc4d980c900061fa407b90b9149a09cc1bd801b045a03c207bc7e9050a0bfc4d980ef0cc2000c31c81570b723aba077c66114fe0bfc4d980c90c72187c310861d1d8a03bc3af82730c960e042b385c281e342640b240ef81de29fc17f89b3019201d43a3837b085e284c07890db02c903c653f82ff136603243a385550c9601d421780ef0006053c0ee868281df1874762862114fe0bfc4d980c9000601d448c8ec903ce1d1c84c8871085e278430a8164818b2f1483c8c74800703bc3bb85751426079c0f482ff14fe26cc06490f11eaa03bc53f82ff136603243a387770aea3e9c3668a13089201d42f6863900060b2c2de90e50cfe03c412c400380ea03bc53f82ff136603243a3842f03d2079c3bb857514263e9c36684490ada18e42f680f71dca00b406285ff203a04541548dcb033604d40a684e700061ae435d85351339045653f82ff13663b244da82c1025212fa07bca1305fe26cc53f80c91f4e11242e180f11d9203dc0d090b305d2111a07bc65d21b63cda078c2ab05760682077c7770c7201d417f85ed123203bc53f89b3019203dc0788a4d0afa0e041bd811500362b9c48f822d03b6170c14a81650946436c21640f794fe0bfc4d980c900ea17b407b85c509c6055c27f47778aaa0bfc2748a7f019226ca3bac30d13a91dc605088348edb384c724821317d51ade019825d0a862ae42358f108d6b13d43e9468f80221f222e9d0cd06850aee46a80130eda197400b80190ba60aec34780068ba7004c3b6800311aa197400c86b5000e1adc7e085d10ba51ad6009801700321a3e4c186b50d1e0ebc35c476d8cba3c4402c808d016a3d2c16a41dd845608b485c81dd10e11da62db86f28ecf16dc44f45518aa225223acc1e916a11d4e446832d10291d1e0f481e700350bce8a582f28c2307444e042178c2208564678215043e085c6f64215975608545c847418c5e15b48264355818e0d545b244318cd210c2399c7d911891cc625e84bf091e3c320e5c67f03951cbe135826d050a40da396c3d71b7d06c671c8e0704262f32065c86b0362032c4a347178cd619a415790991dae09aa384c5b710d91c160db82348dfb140c55d46ef896612d47804261807a2ae43e182610a851b7e21a84050f2d04ee7b28f93088641f47fa411b804a013c4db80a11af9044e3fa811b0276044c08f8b388277046c09d8b1c8da7227415089408d931b2468d8d1d183a404c68c46c98232362c61a8d872026362231ac093219518a60fe88188c4b302c7ff4623842a2ed230bc28d209e098a30ac28903f51846233801c8b63114c2d045af9bf2110c7004551854222aa298c9e11d9108a611484728a3f1c2469e870915aa3262285c3e9083a0ebc1f244ff8bda2952274cc49003607a43af44e38bda155c0f3857c87173c040a540ef871603ba262c2411c45) (ReplayFast.packedGroup 6 0xc247008533087235e40608d0f04162e3c4db86dd0d4e059c39f813d0f2d03060c680a9087214cc03483070a3613840af8d470182099c41b86d102ce1cfc09e845c82bf0324173813d02be11740ce8d33062637d2173c16702ee0b9c6274307815201a43b1870d0e7a1bb422e830710c50c266bc835f000a008c1848d0f04160f72184cdfd1bfe14ec054800507560c2409e83291a8e03240cf908107a6057a194cdfd00d207646fc4309831237f46ff806902ce245437286ab1252313c0bb80dd1a8d0c1e0b3813c83b30c1c0ec413d8046100c2078559189d0016002813d060b37dc6ff8b8f05cb0f2446a42d1a126351a002cdf91bfe0b445c782e5080606fc6fe8d79086e0ef427e873b1f9e1a8c1d08005043506fe0348423082e313c0df8dfa85cb37e41de802900d2008c1ca83531bf606fc8048c4f0e4e28b40bb86e91af2059c6a38fd3030e380448a88db1bf90b46021802300b10a767d5900884e3257c2ff8e0481f7010c06480fb149203fa07dc04301f630a409a413d80461d22014cdf91bfe00a46fe83b5027a35e429d88d0827b04f41d58dff005237f424b80690046121c6fc827114821ea4805829c84e300a409e8df9135e0eac6ff8dfd092e01a40118559189e09c46fb83d7053b2e3c6c7874f09ae0a4629d8d7884e7099c687427183b200ac20782d0827b00a409e8657090e380c1ed83e1070a049c58182d8827b00a41f0813d0f5106660118258805300a4011819904b3112423c419983320eac01480231bf237fc24b8dfb04b23804225847884b30d3c03486f91af1089e57684da833311cc014cdf90f5237fc0348423082e313c6fd8029044e033e09380c28053105c6fd843d0846313c6bc8dff0806125c0118d0f04b20eec7018029077a402c5c740299af2343c0c4809b00d2008c07680f3026a1b5c5048db11bd600a404e82430d5a1aa40cc8fb70bb609c41338df5019e379a12cc34f00d21be480482551c021c9c270844b0a563c1c0cf823184ce351a113cb8f037f0ef40b5c34f087a2bac5d3406980d235e209ec0230b25047e1e788d48237027c22f806481ef0a4438c4069821e008c07b8b8f00d2343c0888fbb198903be20786b280d303dc5c780231bfe047c1058cc480c7102422e4023811201a462780ad01de01a462780ad015e37ac08d8e011af2018c6fe8259027a379c011824f0f9d04f613886ae804701a462780af1bd6046c7008d79031a018c6fe85370872008c04b808b03b608c41718df5064e2cda034c11b1c0235e40c680631bfa14dc21c8259012e0b9422e87390e6e1cf435586e902d606fc0de8065021e00a400f813d1b622e3c1138deb053a01a20b5c305198a35e4139808902ce05ac1ad42e580c637f420782e51bed0c160318dfd023638046bc85370872096404b802702e20b9c6fb82e51da60192172c27300c637f4046840308123d0c6fd42738236008c31684e104e613ea077c10f01dd09ce011827302ce13641728df484e735e40318dfd0236380421c8023012e022429b818d04e6343c28d870d0dda06f408c8dfe85cf103c769892885cb046c7008673141a3812139c0d1031a043428d810f0e1a1bb40de42538182343a08dc0631bfa046c6fb825304e62e3c4db869f1f260b060ec8df884a7094c139cdf9023637dc0568c4f0056018c6fe840f03b21c8c87e86ab0581094e0878023122603444e3411b80c637f408d8dff04a60b945c78273024635e2172c0230c4218b425e8d79015a313c01c80230c4218b412c80631bfa03442ec8df9024e33140b88027144e37ec1a9914b1e9509ce129802304b2018c6fe8b8f1af214ec1398d0f01a23fa46fc80431b1e1ba43a784d7092e0b9c0c38d4705ca3d2a173c7ad122909ce0318dfd1af209cc368873f1f9509ce6bc8189004609640318dfd012e1e1c13380011a8e2a54192814c84a735e46fa8dff04e62e3c0598deb064e09d40c58253189e018c6fe80890a760c14087811f023233147b68d0e84e7062c1298c4f04b2018c6fe8097003e37fc0a6821b0d3e0c24395425380c637f405680af171e37ac6bc80c51bfd053629d8123220e086a011c0631bfa008c08dc4371bf1008e6ff8329171e35e409180631bfa14ec589811b1bee35e41948b8f04a6018c6fe8a85150e00840118cc51b6237e43be8d0f096a12cc1aa40c58bb6031208dcdff06522e3c0a68c4f1af2048c0318dfd0a7602bc6f5825902361a9435386e90e7e09cc04182a3064a0c9c20a8df4829f10d46fd414d9af20ca45c7801f1bfe094c12c80631bfa14ec10d81230d421a9435386ab0dd21cfc5858d47029e37dc0a6840308120b9a0a6c25900c637f404b80891fb2019422e8cc5086a05320a7c329171e37fc00f825904361a9c39f86a10d56018c6fe853b04a6022420789290dbe3f640a743d39bf6138421a853f07e10ca66fc80ad189e37fc12980631bfa0ca46fb83d30806102484d8dfa87a7018c6fe84371af237fc129825909fa1cec39c8fcf21fa1aac89282c1815a313c6bc8fd9198a025c04480650582059c0b584e106b716546a343299af202b462780631bfa103c6db84fc85e3351c173c6751bf50b0604b80891fb201945a6814e85233e4c0ec425380c637f470082530a6637fa129ce011bf2094c6278d7900c637f412c86af0522018c6fe843904b2))))) (q (q (q (ReplayFast.packedGroup 6 0xc66fc8dff173635e2014cdff076a04fa002c001000a313c03480291bee00c46fe8d7902ee351c0c3852d02ce02a40de86e71f9e0b02018c0291bee00146278d7902ee351c0c3800102ce14b40348031171e009405081bd0dce1a8c6ce804e806300146278179007600040118a85150e37e4018846b084a015c2a18127097d00c60148df7069637fc0028c4f1af205dc6a3818702f200ec0b3800100462a14543807b00ca097412b8ab30a8636c46f38e010062072481e87230d12082c12940658a5a01a40118a85150e37ac05381bd0dce3f3c81e8e0104c2112c23b83d90b3d00a60028c4f1af205dc6a3818702ce0004014806501033cf45c740659bf214b403480a1037a1b9c37486a300ca36c404083bd1bfd01963cf8423150a2a1c2c8824f04c237ac6f385af107100a60028c4f1af205dc6a3818702ce000429680691bfa02a40de86ed0e7e37e421b8029067e118a014cdfd1bf210dc6bc80010a5a01a40b380a9004637fc1da8082803f100c20f814f08b9001600081670a5a00146fb8029171e35e400f8dfd015602640348ba705461a9470086e90fbd007e00f8d471af200a45c780011bfe02640b3852d00d2008c6fc83bd174e1a8435286ab0dd206f47e9818b1c0237d422589b51362379c3f18dea803f35e40148b8f003e026402f800102ce14b4034802302722c2c0bf86e70dca19ac35186ab174e01941d584030932152a055c3cd1bfd00a66bc80291bfa000408e80231bfe059c29680691bf20ed421b808380c6082c68740638312218c06086e2805300040028df7023a008c0b3852d00d20f5406780c31a1e03cc6bc88630dce3edc07d8230800b04746ff8023000a343c031802900cf351c000852d00d20f245d386a50dd22c2c6bc4063800a343c0b380231af237e41d780630806103c2058dfd1bf6082c5c786dd1c0213d43054063805601a401180df0053082c5c7400580020acc0b380290e4e00146fc402982ce000429680690dd2218c6bc400586960ebc015852d00d2407c1d283a1201237f42c08083088a37ec7028d79141608ec4dc8deb047e410c6f3400180d2008c00283ab00c602ac6fb80010052059c03384030836313c01580df171e082c6fc8d0f02aa019435686a91f6e04ec1338e01203a351a0aac06300ce000420d8c4f023b026c6bc40df974e02644e8406780c6066400040298002018c011802908361562014c063000202ac6fb80050756313c0148b8f07b2380c6fc8d790136037c6d885610696313c0158449004611e4201836d0e321c747c986ad15120e940338e050b02410c16e40df80522e3c011800500c6082c1ec8e03006a000422480ab150a2a1c23c8657176e2dec16c8b890386037a062c4451eb100a662780290192351c00283ab00d22e9c34f8f65018e09ca014c06300021124002802920760eac6278069174e1a8435580231b6211e42018adf013a08ec16e8deb219a3b5a000c0011bfd01060638b788003008c000820b171e37ec00283ab00d237e40628dfb000a018c6fc843d015637dc011800104162e3c01283ab0082059c0bb8d791a8e028410d86dd030e1a7c700872b0896068c083c26f0129010601d8029215600066fd80ab1bee018c00283ab00020f646ff8df9171e0094804908b0d4e086c6bc40019bfe000401a8041161d00066878dfb015637dc00283ab00d205546fc90090e461c9c3558f0704ce351c000816702ee35e4627802b01363f52000c069000a0eac6fc90090e4e3c1c1338d47015637dc6bc8189020e000408e840308162874627411d800a0eac80487270e9e1c8c38d80ab1bee0d34034825506da138407c859509ba067c08e41559a1e37ec00283ab005201a45c7815502be1a7c7b2826705a1057e5c78069174e149c5878fe1189d05560558df7004a00141d5806902ce1bc462781771af2351c490821a8157018c00283ab00d20f545c78df90156343c0aa8dfb02d64024627872714563c1c0bb823082ab2e3c6fc8dff037e0662055c063004602ac20b8258815700140318df907aa2e3c1d580691bf602ac0aa8177018905560348154815737ec00280631bf20f545c783ab00d202ac0aaca2b018b05ac62740ab804600140318d791a8e061c6fc8dfb087a0f545c780a11bfe0eac03481670156380422581a3012a09bc89640ab853a3f4a031cdfd1bfe0a446ff8dfd000a0eac03480231af202a4031820b1bf2343c21b858d031209bc06086e30e6e3ecc0558325206e37aa060cf931eca0e84004810680c737f46bc80a902be38040608df7008637fc00283ab00d22e3c14a80c5189e06745d382a3026a1a9c0d1873f02aa37ec21a8062818b02a403480231eae1564201841f1bf610d422e873b0d4602046d88fe1049e34dc6f5894b018a37d214acb8f1bfa35e40af8e01018237dc00283ab02ce0a8c14a8c4e854702a4034801f174e1a8435286ab0dd2019454f8b0b08060bc214ac167171e37fc6fe806902ee351c0c389150dd2363c6fc415f9bfe37f4002802302be059c14a8d0f04162e3c6bc83ab1fa620143764295820a0a520afcd790a26057c25f42958a2612fa0cec02900d2211417487c482bf37f46ff8533000a0eac011820b171e1e3c0c680a900d21cec39e82950d461ba45d380810546313c14f8db11fc237aa060cdff1bfa00141d580690046) (ReplayFast.packedGroup 6 0x37fc0008cc5004637e401d80790806106c20f8dfd00f637da01dc0571c0237fc6fc8001198a017c6a380bf0082313c0348167005600fc6fb403180ae380402f8d470082313c6ff83e300462e3c01d8065014637f46f5844908360ad46fc83bd00ce059c528803080cf000466280691456178c6fb849f044e40f202bc001198a017c6a3805702d235e202bc041189e019c02b80750002331404c8dfe80af00040208c4f00ce107c6fb8023198a017c6a380bf083637f403f805700ed01fe0008cc51bfe01a40198b8f136e1a847a980e880cf0004662807f1bee113c02f8d470082313c6ff8067002600cc1fc8b8f09c20f244138d7880cf01fc6fb8041189e008c03c805782ce35e40008cc51bfe017c6a380bf00d21ecc36281870d8637f403381a300ad01fe020803f189d01ee07b888e80bf01ec700805f02ce420400b888280bf0104627807b1c0235e427a844f1e9e37dc02f8dfd1bfe01fc201888307820004662849f005e0d241b58df9014b1c7439d84fc80ff01046278dff00be37f403d8e011af214ec27a844f1e9e37dc1e08001198a127c03487d3069201fc6fc407b80be37f46ff80690a6601ec6bc818d015206f4376873f014a37dc060878e814b02a42998069031a06f4376873f07821e3a04cc41f1bee12c424f885a80f7010462783e300be37f40328dff0a6610e40008cc500d2059c50e8403083e37dc017849f078201ec22e873b0e3a1d341b880f909bd01ee02f8dfd015235e2032cb8f014a00ea02fc041189e0f8c20d805f1c0201940b38a1d171e00ec0508d7880cb0104627805f1c02106c2248dff1af20fec29a8001198a01a41a483531bee37e424f83af00fd017e27a82e0808337fc0008cc500be009c6bc809b02e201040048e0100ca351c27a8ee31bee127c03d8d0f01ce14b480e407b89ea02ac7d440659af201047008001198a05c40048dff017e061c02b81a300ce1b1441980651bee1b947718f9f103d019e373807a80830f8c0208001198a37fc034809b031a05c429a8009037a019c3738df71f9e40f46fc4041971e026401dcdff1bf600046628b8f004201a401d8d4f1bf900ee6ff8b8f0046112401d84790002331401080690806106c20b8c4f1bee0f2406f81711af100ee6ff8b8f007611ac20b82e51bed00ee5c78023018e05142938b0f056a37e462780410076351a063c52d1bfe0004662802100d237dc1e4849f13b503160008cc5004201a42248dfb154a37e204fc23b1b62090c6f5805f05ba0a1401182b0801337f46fc80091bfe027c1a980c51af1027e6ff80091bfa0004662802700d2008c6fd8409013e2e3c06383ab1851031e0008cc5004e37f46fd8a271bf1027e1e680de801337f46fb8009078237fa004cdfd1bee01a40008cc51bfe24a435686c5013e127c3d9800901dd031621b8001198a009c1da811b081237ec201809f00d214ec5cd873d0dd206f4585818d1a8e1ad4700403f8002296c0118001018a00fc20f83530736254c6fe8dff145a2b140638e010a6610e41028e010bda0004662806909c2054424a81970e8e293468784cf1401031e011841f158a0d4c51680010d6a1002062ca5b14c903061d58353004603040628a1f1bf9031622b83ab0002350c19f40c18756008c20b8c29067d02ae64b8b808107000466280bd02e2009c0348ecf0d963d4c0724065800233140b480bf00d237fc03287b3171e019c6fb407b8002331405f81870db2052427080231f6a01ec7028dff1dc637dc0008cc5017e01a43d986c11f2603146fc407b80d20a2c14b8deb008637d2033c35300720f547f74065800233140c3883f1bfa02840908df71dc637e427083bd104d015e0c38001198a02fc6878057171e02844c281210db237dc0a484e11dc5015e00081311a1e331405f8069018637dc3d9891b0d81010e05389ea808314b46bc8443000233140348023031a026c0b88835037a09bc3738fb51f6e066c7fc8d0e80770004662852d02de37fc018c001198a02fc2218069032613847718df7005740f423887b28053000466280690346067c6878d791a8e05a44314025936e2af436f4001800237e2002c0250435000600080290f5100060028031189e00040208d0e800304140158023000a00c46278f570bde00a46fb800100d22a1454384bf0a3a149400682010a86351c0ec8dfc80630014000852d00d200c468784bf0a3a14942ca8d7900ae351a018c02b000200c46fe846b005237fc6fb83af000a01a48178043171e37ec04c843d14421604138402b807637ec21e8023000a156462780291bee102c015834b1bfe0ebc000852d00d226ac39187270e361d3c1b680f909b900ee01180050ab2313c000852d00d2010c687803b0b5e35e402b84f11a8d015e06e8b0a808737fc0148df7075e0014034902f171e2e9c34f8f93207a38047d48066807700146ff80291bee0ebc000852d00d226ac3938f070e9e099c26e8d470bc6032481d40319bfe00a46fb83af000a00042968437027a027c6db845c805300a46fe8df91bfe3cf45c783bd005237f479e8b8f000a28ac627804300d22e9c34f86a51eca1d3c01884970202031c06482311a1d00c66ff80010a5a01a426b40299bf237fc0028069004610dc1da80310e761cdc35180291bf600ec6278ba7171e082c6878d790312030201dc41f0ab1)) (q (ReplayFast.packedGroup 6 0x4a454e4009913e18fc3c186690cc20024012c3df07120e041f08639089611e43988377149a12cc780857a80130f841ef838107121e0c3358669218a42dc25f857b01c218b42478a67159a42fc3c487830cfe0f841ef83810712299c566889f0aca18fc3ee800907c2227c1ef838115a21e0c33f838914ce2b342b2810b0646085a011cb990c462fca010c1090599007e0fe865880130c7c59a40019af201a40118029031a00046fe8009015214dc627801f1bee00842018a2d02ce06f401286e680430084012c0011bfa37e401283b51bfd00960188dfb069e3f3c00088611bf9008600080291bfa14dc05480311bf61cec230401f803e00040048c4f005237f429b80311bf601a40128366803f37e41d580010012313c0148dfd0a6e02a40c680311bf601a4011834f004237dc6ff88610e4e3f3c374873b003e2452010c0311bf60d3c01480011bfa14dc054843f080a3bc2002c4250502299a000cdff004237dc0188dfb0002331424f8029005e351c01d843f031a00ac0028b8f007e00cc27090bf170212c402083c71c060be48188182808300a46ff853512aa41ac159800b12b100ee0188dfb004237dc0148001198a127c1a6806907561be46fc40339bfe00ec3a58001198a00a40108df7093e14d4034803309ad00ee0188dfb00521d742f4402f817e05a427288331fae2e32015c07d004200ac5c78305000233140108df7005e00a403483ab009e1a943a78dff0a6a2a5a015c03b1a1e00a428980310002331401580bf1a8e066c0338a17170100ae01d8d0f004600ac6f3827b04fa0102015c03b1a1e011c6f580211bee00a40008cc500d237e402b802b1bfd015e0008cc502ce05c459e8c4e808f008c13a8277008337d441e8e04807700846fb8001198a00a47678041171e020c6278f110002331405e80311bf610fc03483ab007637e2020cf070d4a01f40008cc5004237dc0178069008e36b40274021805206340008cc500d201040318d0f1d9e3edc373802104de01f402b40218052018c6878001198a02f401083ab006237ec21f818d00d23ddc7fe80a11bd630ac5c7406380823cf45c780631a8e066c0328dfe80cf008c1378095089a3814141827d01e237d2032c0a1006237ec014843f031a01a40118535018a041c3b84063971e02840008cc5008200c46fd8029087e063403484e5171a1b6c0fc868b0dc609bc02bc1bb064a0a7c4f08dea804337fc0208029031a000466285350102008410d8a1107cd01060008cc502ce05c45158c4e805300c46fd8029087a37e201fc001198a37fc24f80311bf601a46878131017a3d440328c4e805300a411c8dff0052021c5c7803f1e7a37da01fcdff005200ce1d78df880530104702803f1bea062c6ff8e01000233140118033171e0084050821b00fe1a84352827504f61aac3748deb20c2019c014819f189e14ec6a382491bfa05a4090879f1bed00ce0208e05007e37d46ff8e01006237ec0008cc500462a14543803300ae09d413d8deb20c209140cf81a31b62351c09880bf02d2018c5ba80c31c0637dc2b0834d10660dbc38f86c680c700046628e0100823814011803f1bea00cc02b827b20c2067c6a381690346343c6ff80691bfa14ec0318df8806738042298dff000233140348a85150e02a404d80a71bfa313c6f5803301ae40c412e819f0346380c4f281311e7a1adc6d8857f1ea237dc55b856104f2127c40540579c0201047028453007e37d40c58dff0002331403480231fa23e24395871d0d561b8c0338c4f0066015c0b3816900f2351c201819f012a0a2c6f58327038214ec02c8dfd07aa37e44478df680af062c7c486ab0e561b8c0338c4f1fa21c740348835008624542968deb1bfa275c81883d51c06015c6fb406783160004662806902e200245118043037608ec6f583251371010601f8df5031637fc0008cc5050601046fb8067189e009c04d800900f601fc040407b9bfe01ec0438b8e80f7019c62780090002331404d803f1bea0a0c0c58dff1bf20eec7c48e030d561b3404f8a2280cf01046fb8e0100462a145438067075607746fe844b0f3e28ac211807a80cf00fc6fa8283031637fc0008cc500ce2e3c01080a100ff3d6c10d4067808237dc01f8df5050637fc7008023150a2a1c0338dfd08961e7c515842307aa01ee17f82810a8611d2033c18b00d2008c054853b0c2620d439f801f82ce007c51640658816250a020c0311bf637fc01f8df503160a0c0028b8f000233140208065189e026c2058a9b1f1101961d58f10808337fc01f8df503160a0c0028b8f008202a404d80a71bfa313c6f590311c06015c38c8f93076237e202bc0311bf60d340008cc5093e00bc1b7836b0ac2100c15a8db0808300c46fd818b050600145c7834d0002331424f802f00d23f44518871d0dc60dac201840b189e00cc50e8167008637ac5598040800b0f240508f5b000901062e88de6807f380401f81a50046112c54c8031129634da01fcdff000233140348dfd0a7600fc5c78021162500fe6ff8dfd006237ec0008cc51bf200fc6fb8405014a015a01fcdff1bfa008c700894b1c0a07746fc80311bf60d3c0208e0307ae00fa02bc405111d01060208a88807f002401f40419f9e1cec5cd403f9e22313a004c001198a05c4004403b9fea1b4484589aa8063010462780310066) (ReplayFast.packedGroup 6 0x33c19983390c6e03942f682ab055209ac07485d901ce123c2438091034200ac1bc90bf090900ae22c8113034600ac2a2884710d2020467c40e9802a41a406889bf0465039656782cb0c7e031405084830082033c33f86530c6e433407380e50ad62762073c5d9021a123c75e811306f21162067cacf059618fc06284910cfe194c31b85c10aea15b407285d90e8e123c866810d1d7a033a072c4930a91010656782cb0c7e031405080a901ca12fc25b862d00810396567867f0c7e194c07082cb018a03942ba80e7131a17644e38a0f019d039e33f863f0ca615b42ba8acf0596124431b800d09c607a413483430e063522072c67f0c7e3bca070c5730b81033e08988d5019e1162020c6370c7e19fc3298acf0596031424180df090e03742498085137e12cc086900f011e0244020834305f61bd412684b90c0e0ab44af875319c608fc66c40df8e82176206ec575132d02866138dbf1ea2017402d843303fe022400785d9021a123c75e80a111aa142c22c40a18142083464e8cbd02323222067c3e908b6107205fc067019e02fa06bc3cd11a9033e56782cb1b7e18fc0628b21199e332c061c3bd11a902fe56782cb018602fc46a40c5814603f2061cc271ea23bd421981ff1986021406482431959019e0618905159e0b2c3f7867f0c7e194c17e87210b6e2354480804d00ce1b541c988eb06ca132c4e98bd680cf2b3c48088d505961fbc17e867f0c6e031426584d100ce23aa062c9d3018a2e8c0f684131709019e47d806714b503266668085199627f466440c7802a003c78f8702818b274c35c40c38bea16042ff80c3018a07f470d40c58cfe2b3c16585f50b0217fc061863f0ca61fbc0628519181607f46c181231739031631f87ef11f6131c42988ea81870a4c82781ca81833a5c75485891c2502fe163834507920ef470540ab857625da01dc46d14d60d7c53883850076219a054c885080e08641098cac814b156c2d840a3890e2542050c6c91b1a347c0888cde813f24d4196883a81331cb477a84b0810f155416f408389121c04081408189a2132c4c3405f8cfa017a021c18b008501fe825861680fb154c384407b8a021292005c00b120d01e619d846880e7196c1fe406f87ae17ea022c04503e501a61b188d480cf1a0408789a105663db4169863f1f2101965078b4280c7199c135405f8cfe2f7a004c5bd0011015e2fa88c9174222f202ac5f502c21ee4867404f82220452020c3171ef500fe1f787ea806b122c4fd4033871a0e62017c2f704da14f4039822d003500160bf869501620012009c4f71d79002e01788eb002623cc280800b135a165a005c02f11d600cc00585f3195600d41af803f09921cd446a400b80c2002c324403580c2191c3c98743006617b401788eb002623cc2808cab1942235426482a506c6238400180350b8e2a9a01fc013005e0e4475b4035801622ec00988f3005e23ac4178143146a1d6c385902c801700bc005887b00c2004c32287930f361d0c3aa876b006a00fc0188190807f002c00988f3005e23ac43d80610c8a1e4c280915a806b00bc00588fb11d6004c47988d711c1002e0058013006618e432e82f50d020fb408b802f11d623cc28085968027004c08b8061005e0892009c02f11d6004c264887b11aa286c005401380c200cc2f586390c8618c401a803f105e002c2c788fb0c8a1e4c3c885f71d7e22040098159074d004e1f982f50c7217ac2c78013008e010452380951b96144c037867904da0c0c3ac404785ea08ac18a82ee802717ac31c8ef902b6004c11582a9062a14f422a87470c560dec1fa88be8027056c17a86390bd6163c32d801300822d443a3833115dd010609283f5085e119450c9146802717ac009838f00e63b14274858b17f900fe2f5865b0c72000c0db8ae7001500d601985eb0cb618e401788eb1176002c01a800315ce220456188fa806b22ec15c8061005e06043228a3f061a1e4c4718f40806701c4480402f805e238401988fb0a120a3a019c035120200bc0198f270ad100ce5b78032807701845554035806600bc09985530f52296c320837d0aea1d9432d806107d644d457b4033805e00cc340890511c218c457a86fd11e500ce482802f11c2190c019848914d6298457d86eb06be0324531890102660df400d81cd059e280c0fe805e80672414019802f0c6223cc01a81330f522ec41be88d509aa16a43f7864710be1e540f381ee806b00bc47085030c86400416c8b54806700cc479899f001500ce01788e10a0600cc8008aa6806700bc09984e10c623adc3ca803303de079c3d4856f053100ce75b8793005e23843188b63105d00c68068003135900be0388979120100ae65f8cd1041e2cca014ccb319b60864593401f803e002c4d2401f803e0002012ce151d5a162474d40219c2e161c74e401f9cbe06d2004c7830cae18fc33f8009004241a2004c7830cd200243a8802903d60ddc1ef4009913e18fc3ee846d0cae1e0c33586690cfe1c1c0048025005612fc5db84bd0a2615ec2bc80e108fe18b42478381100e2b34507849b10ee1e2432f8715003e0074411884111da3b6440b401f86362b2400f84208057195c3c18669001204ac014803700aa022408640298afe15ec1c48a4c804b00d409680fe80131e0c33086690c7e1f7432b889f004a431425f857b0012))) (q (q (ReplayFast.packedGroup 6 0x1c006863b009a3ccc3348539161d019e793803b090e2c0c25e8061935e020c2f183850c7e141402bc0571349014e1ba885e8077007c1ba8385090e0e1c006803b211a200a01dc007070a121c1c3863b12223c9c01d810901da03640c784be8077190431f89af1e4e020c00f81e1070a0d7c0b18903007614144be89a500ae01840298525034d015e4be890300ad0186320863f134a3c9c4d78505070a0d7c006805314d21a0403c834280a70dcc024c99b132a1dd4499403b80e201844278968803f3c9c4d7890d003e00ec0dc80668077007c52d80ed121a0dd41c28487070e3c9c00389af001a2f448a5822d035a257428b866900761ef409386fb00a60c541a38049055616fc50c8fb51e25014e20a89f517f501266e5834680772edc14981de803f0dd42438387000e18ec00f864116063c04084801a803f296c076801f06ea0e1400384870c760cf45b2401f94b600ec32b890d06ea0e1424383871e4e26bc0068f4503e2073c0248053143a082c25f8eb9131e01cc1448269068e007a039c323012a28640d74049870a121c076863b000e0cdc310803b07c22dcc09a8385090e0e1c0f881cf01da24341ba8007135e003431d86ef16ce0c3c7f18fbd15a100ee793848714b6273c5ee8375070a001c31d84870a2218fc7a4890d1e4e003409689cf07c222a425f844b00e6263c4d881cf059e09a419a85dd05b2012457a807700762d5203bc9df08f62fe41098e1c809301242954073890e1a12033cf4b225e28b454c8262800f26bc00684870cba198c32d84ad0f5244d400381b91e9a019c79380730ab224345ad40738cb644d4003865d00e6243489740678c36214a02ed001134a16942a089a2809b1784008814a808f170432b40418442235201fc413115500ae0fa81b6802f0a348278264801f2b3c165867f0c6e019c00b863d0ca616ec248802b184e3d4402e8ef500b610cc04c808b01120234008800f021a2edc01f825f008201347a68047099a18bc1718262809b25dc7bd8c62808f3d3431782bf05c6035451d841d102501062478ebd083a20ba01fcacf059619fc312865280572b3c165802b14b60c7c56782cb0fde00fc026802b14b62cc426588ea807f19fc31e86530b762352015cacf059618f40624017959e0b2c31f8853008200ac33f8a750f0618fc0338acf059618dc07e8081137e005c392872d07b2021403b81ed008e00fc4ff89ec80ef00ac33f8783002e0f6456782cb0e5a1c9404089bf00ce03f4020807e807f021406f803f01c9011e01f901a802f2b3c165808100ce03f4020802b0cfe29d431f8637090627b402381ed015243340868015002e124c068855c808f18dc56782cb0c7e0204020806701fa120c4f689bf008e19fc0158a75001a01dc199809f01a63f842e580910fde032405082db19362c6c0918c8c81233244660809105b61fe204fcacf059603f431b863f090627b44df80c7013d03260fe88b8818f2b3c33f82cb14ea03f40068077066618dc31f848313da26fc3f7809103fa031a048c0911641031e1cf882c817f07f44824077868601dc8074091999e048c64f4081959e019c16580fd01220202050cb23041e32ba048cacf00ce0b2c07e80410cfe00ac3c18a750c7e1c9439683d9010a033c03f81ed007e406c65b8cbd197232ec6478c892026076203fc085047601fc06480e703fa20b203bc015209a081c054404780ce01040158077159e0b2c07e80a1159e024417a867f14ea1e0c31f82cb0c6e1244067804701ba0ccc18b80e10152031c392872d07b2403c2ec80bf06b212fa06ec2f50c7e2b3c165863701b9039e1f283e913fa147a050cacf01220b2c07e867f14ea1e0c31f81ed01420ccc05487250e5a0f6404280e5019e00fa072c1ed20361f1c65e8cb9196e404c65d403f83da0f942da841d07d2147c809803e817f0214215840d10a220241f2841d07d2404c28f40a1959e19fc53a82f5059603f41d580a105da11544df85d3017e0d0a050cacf059618fc05040dd8922031c2ec862d091e0bb485f8b5e80ef019c0158041159e0b2c07e807701b90386826900f0cba176425f862d091e283c78c8fe3151e07c4128803707ba112c2a1904081bb2b3c048867f14ea1e0c31f82cb03da037419980a90e4a1cb41ec80cf01bf02140f680df195a32f465d85b5196e32e4809845881bf406c0fe832e81bb2b3c17a863f0596028417680cf937e297c25f40bf959e07b4165832501a6440c1428ed71a62025c05b8113007e32f46448b1f197632740c482b70299028631682bd0bb1024675890850526115203bcacf059603f403b85ff0bea07f466a40779d62421414981fa8083019c020402b80ce00ac020cacf0596036c52d831e807b123c75e402b80ce2b3c165802b040e082400880150d1e023c02d810d010100ae33f863f0ca6019c56782cb0c6e02fc06280a1090600ac02080e1007a176425e80d101bd00f601e8acf059618fc06284830cfe194c31b862d090e037404882fb0d0e01da048cacf059618fc062848314ed01de1d188d4808300ac56782cb0c7e031405080a9008201dc040c1130fdd01de0548acf0672120c33f86530596043404780af0b822c141584041815e2b3c165863f018a120c33f8637001e2d1c03b85ef13dd00ae31f867f0ca6170456782cb0c7e031405084830082) (ReplayFast.packedGroup 6 0x3fc1068cba81ff15d448b40fb8016281c0458039038e08242db8c2481f333dc675805719dd03d6677813519ed0026004800a81e7227c00540ed9ffe002a06ac69904b5033e1858077829a231a037c65700150136005804d13d217fc6558e68809b002c0a6806f0c7a1da432a86690cd601dc788804d0e5e002c0a6806f0ed201dc31e86550cd219ac0268dd51e2213bc73282af1676052c08e80071139013602681ec80ef39945df80c31cb501be7328e5b01862efc7888e65026a030c5df80571cae31bc6148e671cae2824718831d0b8239a403b8575048608340008eb100de22b2060d14b045a07ea055c05d0ac5029607c800a814718cc2ef90fa813741ac0054085a29211ca007c00f010a026c0518123014a2d72051ce8909ca356a04dc11f024a03ca042c085023e04945ec408597da048c747400f828612bc09e800e80ff01fc0428bc905ca39ea042c05702822f3203fce77178e030c7394063807a29ba023ce991d4e030c5f6403b978239640a08e5c806b14a40e6853c8067119c1f28b09008a05041f4400f9ace3aac2728ea2800f002c52d863f0146001c03f800f006a00cc33e809b0a8e028401d8523063602aa019c035001a03b407a84871482001c03f863f008e432458189cd02162b5c334866101be02143d4803301fe260c57280628067156c006863f090e285403280d50066145a023c0f5090e2904003807f0c7e12f44e68046814b2f942728bec812b39fc0608658810b024c06780a480e328ec58680c300e100d6243863f006a049c8354035801e01fc06d84871482021404a803501f618fc09340fb80fe07b400784a11b8502163998b3b2036021453c81390a26145407d4095801e0aba01ac63f090e0c4403f81ed01da001c31f84870b9a040c04a812d019e034401a8936825b18fc24381270f9d040e03f81ed02060cac21d853b114d040e2e680f5090e2904003863f01b203445e88103139a374c02e8618812b121c31f81271ba9001e31f8095090e001c37d8127825212f2003c7a90cc2001c03f863f03da003c1578487024e27a432b80d907ae1f3a093c661000e01fc31f809503da003c15784870ca204a40968b0301b2212204ac63f014501fe0d4863f012a3b9c2db86690cc201fc52d4095890e29044bc863f0f52296c375837d01da12f44e68ad70cd219843358095001e1ea42438a4114b61bac31f84bd139a2b5c32b866101b215d409382af0f9d025604a801a829b003c005414397ea12045b0413b8286367c6d4813b16d9050e0a6813f02862dc20a6cb6b023e368a0a5cc6f1c62090c6ea41498b4e24120a3c133120903f608380fc828b0d8446a4143876e23520a0c3b311a904fe1dc88d4827b0f1446a413b877e235209ac3bb11a904ce2d688d4826316cc46a412587862352091c3cb11a904861e888d4823b130c46a411b89c214aa08cc4e102c9045627b88f282271474479411182ae23ca083c48f11e5026e33e86d4800b19bc002404f8136013a018c031022d040e32083a881ff2b8429540a78a5e0d5a032c65d00c901c6053807118b608f4632407180e21312053cdbd188e08fc6e44033803200ca040c0a70101013678886cf009901e6046865d00f103f627c88f281f740ac47940f98cca23ca07bc62905422102079cb5709ca2f4a078c2ad07ba2352077c8f30cb6037204ac0950715019604a806481d3025437740e7812a12a2072c095124d038e04a8aae81c302540a040df812a33fa06ec0951745036604a903e81ab025481240d3812a1e02068c0951e65033e04a8f3a819b025456040c9812a3c02063c0950ce1031604a862e815302543178f0122960afc30880cc814302544f840498c6617940248ee112c23c1434d860d0589027e7678a251fb102661e088d4812b18dc0054091861a22da042d1210e2205d2041c6330bce30e2033c4ed11f5009655080670d3a3182010c0210049018624683fe804300842c285831c1d008e03080228103062c13a8f81008501fe62c8bd10aae15e43b2857a80f323e416a40779cae15d46ea4017a096005a039cfcd180a156a038c23f048636f2033caa1053609046e1406180c2084c10f8e1880c31724725405d876a235202bc3af11a9014e1d688d4809b007c34b40498c66153a01dc00d043a001c58286d4803f423c1364007801606a43d4800d003e01340038fbd0d02149429189f6800f26bc79384870076014c1c285e3009a003c4be80830a0a240c1af80070f7a015a003c9af1e4e121c1c3803b00a60e1400f85e3009a003c4be8083035600542828903000e017411181db12ba01244ef841880bb003428b86690681015e58189a505b215040244053809a003c79389af0076178c00f8375070a0d7c2438387001a45444018b51217e088c58189a313be0b642eb404d803e0dd42438387001a014c5a989af1e4e020c01d85e3070a121c026814700c22c0c02e863f00ad0176243806116063c9c04189af009a014c01d838506be0e1c003800d0c762b0428b866901c6178c02e40619e4e020c4d7804d028e014c01d85e3070a121c1c38007001a18ec0308ac10a2e17743348a5b0f7a036c37d89030cbe1b844a688fd106223d45f188bc80bb0b6402e4061828e178c31f864100ad0136029803b1e4e019c026864100c1013652d81291e4e26bc01d8487024e)) (q (ReplayFast.packedGroup 6 0x6e4041897a803b001405a800f02b6013400380b3015a022404581350412007407f80bb00be17e200ec159002710c4033400f80de0014008805b025603e40ac81550e610016003801d000a1704016801d001e0064002808b002a0044526802901e2138c0588013005e15f433781bb08e6151c289803315b2060c09c811101b6053c3bc820900d611fc0de84eb0eae1d141958563034a015c03d40338052004400a8a4d005e15f4002800f003a03c400981bb08e6151c337802d002200640ba880322a2075403281570f9d00be007801d005203c4009857301a600bc0ba80190022003c0e7801501120bcc1fb80a4805f023401480f1003a15cc042814f011a006411b8011001e073c89f811502ea0bca009c4e300220054526808d011219a4335815902a215f40428f19227e06dc00940298022005400e802d001e00644b185750ae200cc237803d02b600bc0db810100c20c7c014403d81160014016801d0aea048400a8011001e258c019846f01c6040400e8575149a00b400c914b011a00140458137025e055c89f82090966077c47d860908760cac2b180c3023a14d44c58bf6806700742ba802d000a022c1048094805b007400780b7015e03c40038c250aea15c409282f712e9008606b805d17790076020801d000e258a00ec0f9002a0074008800f1892022c3af8019229619ac0d0401d81560102007c019011a003c7a58977000a0104044808b002a0044003814f01e61cc43078c2502be03a40e681d103a6073c06487470c0a19ac083811901ce040401080b1024a0854019801c8043049409d8047004214dc0cb8214801f00f40468019001e03c42b8802d00220054044808b026a25dc003814f0e62258c08680690336059a034c00300da049405c400f807a00b4002808d0116004400a8a4d04120064044813512ee02dc0588007029e1cc4086800f0cd6056c030817f0232041c05487ce801f00f401684730bd600640468089011604d44bb800f0336031a007c0150112023400c8005029e00f40168731021a058c094800708e602c405b808b041204d44bb817b01ba046408387050192003c52b86f7036100b600381590a9602240458135016e11bc016896300fe05e40c681b900d2063c15081b4807b00142e0400f832e05e408e832a800b00140eb80150022156c046808b0c0a431a002c091000a17bc007812d03da024400285ef011600f411a800f02ee05d409680150022156c0ef80710172109c0784071811602c41538071031a01fa01ec091000a05d43378663002a00442ad814b011200648a59151018a0304237803c8183022413f803d849600f2002c1750122003c09680190022001406085f0800b003c096801900220e5c0a580910cd2042c04680f108e6151c06884f3000a005400884b302060612068c00f025a0064008839701e202c405b817500fe0244331814b01a2033406484ab029a098c0c7843b03820c9c0c34091801e04b405580f1016e02c4048800d003d024607880b1016e05f4007812d011605d403f81bf012206340f2807103da07062b1832b0186015c5be4071851a3d1c03841bf82ea18b400a80110ab60234044808b00322834863828d03260bcc410866b0026283c2a38084837b063c195805705ca2eba0c7cbad1c7a030c720417d8032004400a855b029602340ba8977018a452c06480cd01a2003c0968007184a03c403f80b7016218042b1832b031a030c586416780c2056c063406b8a02140c0a18f211121003e0a5815f0cd21984335800f01a20334064808b00960494424400f82960054008855b001e07542ce400f82960054008855b0b3a0234044814b02be0564083811b000e19ac334806b02ce022c00c80110ea23d1c612804b046e08a40074167811200f2035c14b002a00442ad80e702be056433586690112041c08c806b016e02c400f81b680d7022400a81190296057c0ac866b0cd2052c0468089011600540088605036e1664035815d1515039e316815f0cd619840be817f016201b407380f080bf017c08e81788243082409187ce808f011c0908be100ba2fc2090c0d7027e3a7a055c007184902560de80ab065500860108167032602540c781bf02422f2a0dfce9b01862fba0dec76d0ac6030c45041bb8bd617020a6c1790d320242031c14d00c5012e0a6804a812b053404a4079829a01e207bc14d01ed06e60a684a680171d9c00541b5829a078a0d7c7210015017e02f800a830b05340c241ad829a27d203ec07d001500b6016800a8357053438b41a9829a15420d3c14d0c6906960a686d28347053484c41a1829a0c820cfc769001506760a6866c833705341804199829a15920cbc14d17bd064e0a682ea81970534065401d829a00720c8c6bd0015063e0a68658831b053442c4187829a1cca0bcc14d0a1d05de0a6906482eb053420a416f873a002a0b5c411001505a67e4800a82cf05344f141659cda002a0b1cad700150586379800a82bf194c005415b8ca2002a0acc67d0015055e327800a82ab193400541518c96002a0a7c63f0015052e31e800a828705344a04141829a24f209ec14d108104d60a68318825b16dc00541278b76002a092c14d055d048e0a682cc823f16f4005410b8caa002a081c007020103e63c1800a81eb001c07a8cfb19ee33bc0618b2f01f2282466e80fb199a) (q (ReplayFast.packedGroup 6 0x844824003800e23ac000801d0b46000c482837f01422382001c00711d6000400e85a3035e1a6412d8181000e23ac000801d01ca23841b485a31d261dbc75f90cf00ed0006012800700ee23ac0028003093600040f08507001223843488369014e1102004c00711d6141c03b80050006002441781b30145002600380f90cc2001400688eb00ee0c2c001855f000201d40a7818302fe037c09c9033020d00160038001024a002407988fb001617740028ae28017001c079846d093601dc214911c8013001c00081ed0bd6049447580f311f6001623e898d03da053c07c80090cc2001408e802301c205a482540038006240400c80010bda31240f4802700ee241405f830b0bea19dc29087b70c1a0ae43b987af117604cc2ea80eb02a5000e003800311d615dc24d807712020c2c01389050bea045c79c400380020064043800300ee24044178747001e052c00588fb14f2124c084870e801f01dc1858905017e17d433b85210f6e1eec30687730e2a1ebc890813302de23ea001c00312010006003801f0abe00040988149035e05ac007801708da033c03b80831101007e014801f120100a648080070936033c00088eb028e32ac34988e1022e143479c401f987a19a407c400f803201cc02883df21ea21241c18198800303cc003800108da007c03b830b11d6240404188810052003c3f488e106d20122014c00711f6007c03b830b093640340538e80803f01dc0038001093611b40188055223a241403e801e800323ec00c8077105e0c2c53c91210366144c28a8713029e041c25d86ff020a000416481f710f9009e2f68190804b03cc47d40218b4e1534346401f885201da000c12b000100760ad80008037035448040198246000200bc66b0cd20a3401a82872092012a008c9c5007d00162e78f3f131a00dc002801a801f068c0d6400182c619a43358001001e0a340088017033e00d40d389e702b90046000828d00de026c00381250022004c013811d0032007401288a6803b3c4400f8021003900660f580450031009e0008125051a22045368fb11111004e00388ea8023058c3308001029e009c06c81070136003c03788fb0a2a0824049811b024a168c0148e34801f0224047800100de026c00382090406067c0938011184a12e400740018002004a00ac4d30a9a2412009c0150026007e00c803a8027005404d81630cd201bc0b9804d1e22004a00ac1630cd2026c037814f002a3c440b98c291b7e00e402680050e6204244c1842d00cd00560378007002a03fc3e7401582c6026c000819d009a00540d3801e800300ac0fe80008057009c48240299cde047c0f681a908263762013c12702c1007e05986cf1e2206aa00ec79f0099006600c8bbd05ca395200cc05701862eea00ac021178204fc72e400f80b203c2002c00f000e001405980b50032007c00a8da71b3e362c02b8d9902da15d407d8d71041a35f200ac005016a001c00e8029003e03d401680270022016c087808b011202b403c802b05ae025c0e2802f02e2005473f82471a5e1ac471581cf1466378c6b287a11dbd00560168005016a001c00e8029003e03d40b880270022003c02d810f011602240568079005602cc00a8033031202f4767804f0d960474495401582e201340ad80190022452c00a816d12c615d407d8a4d025a100c52981df013e08b468980f71a3900b600280b5003e02b461f801d05ae001c01480f5002a022400c80112296320c04580790056307c76786cb1f3e0d44616800f18fe015c63d816d0aea03ec52681df007a28cc63b401f8116022400280ad016a01e400e8007005200ac076801f008600b2015c0190022452c00a810d029e04ac085866b159a018c06681928053005400280b5002203b408081750055007e0148005016a01040ba801e808300a401680150112001405a801d003200448a580ed001e001c05680b3012e0234045816d12c615d4526812d0806016c07d810f03be180c11681b70202014c0238c810082377a029ccdf1c7231a468f81711fb228cc3d08d50808f011c625820d18a5011e0208de51b6a32f42c4886e8083090c440402d801e001c00280b3003200b46d08d8d00a6366c0b6857501f635cc1068d7e805b006404c805d1b2e36240b685751ade03ec1068d7a805300140078007016600a4016809900ba365c07d8040805b003c0038005015a02cc04b80191b4236346828c4100a610dc13a81951b361cac0b689630aea1aa4201809d1ae500a600a80070022001400e8303016a03b40158101001e010c05980ad008e014c05a80cb005a03ec0144047990233c47218171064e04f2021c53b11f500a60218c8b184234b40148d1e80870b0c6f88ccf18a600a47084041813201746cb8d891af603fc1068d6e807b001405680b5005e31441618c1e805f001405a80f50022016c087802702e2062c00280b3016a0714017840312c600cc4ee80bd121e3edc0a286e7008638fa019cd2f1a56015c694402f8316027c4d48d2f1a3a04741938142805b3a346768e851c82366c63e8029886e05c4040401f803e39ec73f80531ced007e00f8e7900ae39d200ec0050022016c00e812b001e055c05a80ed0e61007e04c805d1ce500760b1800f000e001405680b3016a0064334866b02b2056c00f846d009a00740cf816d086223ec1ae8141112a) (ReplayFast.packedGroup 3 0x8003025a168c03b80551209000e48080070026000c11781250abe07b403b8429000200742d180111b9a00140d78699023a3c146e388fb0a020e4c0768417022603f2002c007000201dc0018429024a157c0f680111b9a004c117801d0b46170400a846d093a14e46e34003800e000400e88eb000617d448280050012060428080ee8013001c4758001003a06bc34c85a304b5001600388eb000200742fa8905035e1a642d188e10a1a096a001c001003a000c3138005035e001c47586990002168c2af800911f60594289867b04221ed2004c00711d600042d185070035001600186271176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33061 : (runProg 6 (evenMask 217) (s33061,get4 s33061 0) p33061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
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
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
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
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h80 h84 h90 h91 h99 h107 h108 h110 h117 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120) u127 127)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33061 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4835 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z956,Z6120,Z956,Z956⟩,⟨(R (R Z1923 u69 69) u117 117),Z6887,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7594 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z6404,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R (R Z7018 u99 99) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3306 126),(R Z7792 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1547 u90 90),Z6704,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2354 62),(R Z7181 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3579⟩,⟨⟨(R Z703 u110 110),Z5761,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1750,Z6800,Z1750,Z1750⟩,⟨Z2613,(R Z7421 u80 80),Z2613,Z2613⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4940 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z6192,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1962,(R Z6913 u108 108),Z1962,Z1962⟩,⟨(R u121 Z2957 121),Z7634,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),Z5287,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1193 20),(R Z6468 u99 99),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2157,(R Z7073 u80 80),Z2157,Z2157⟩,⟨Z3352,(R (R Z7828 u99 99) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z561,Z5537,Z561,Z561⟩,⟨(R (R Z1604 u91 91) u127 127),Z6735,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2431,Z7246,Z2431,Z2431⟩,Z3642⟩,⟨⟨(R u71 Z748 71),(R (R Z5854 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z6819 u28 28),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R Z2665 u99 99),(R (R (R Z7470 u80 80) u99 99) u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4988 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z6264,Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R (R Z6942 u80 80) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7708 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5342 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1352 27),(R (R Z6544 u28 28) u99 99),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z7095,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3412⟩,⟨⟨Z606,(R (R Z5614 u56 56) u120 120),Z606,Z606⟩,⟨(R Z1655 u80 80),Z6753,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2480 u64 64),Z7307,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3707⟩,⟨⟨Z783,Z5996,Z783,Z783⟩,⟨Z1829,(R (R Z6844 u28 28) u108 108),Z1829,Z1829⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7508 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4740⟩⟩,⟨⟨⟨Z267,Z5031,Z267,Z267⟩,⟨Z1121,(R (R Z6324 u80 80) u99 99),Z1121,Z1121⟩,⟨(R Z2054 u56 56),(R Z6982 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3195 126),(R (R Z7753 u28 28) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z447,(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120),Z447,Z447⟩,⟨Z1475,(R Z6616 u108 108),Z1475,Z1475⟩,⟨Z2295,Z7126,Z2295,Z2295⟩,Z3458⟩,⟨⟨(R Z649 u69 69),(R (R Z5705 u56 56) u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1713,Z6777,Z1713,Z1713⟩,⟨Z2576,(R Z7381 u99 99),Z2576,Z2576⟩,Z3753⟩,⟨⟨Z864,Z6052,Z864,Z864⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z6866 u99 99),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 (R u53 Z2780 53) 62),(R Z7550 u99 99),(R u62 (R u53 Z2780 53) 62),(R u62 (R u53 Z2780 53) 62)⟩,(R (R Z4787 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6140,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1928,(R Z6891 u28 28),Z1928,Z1928⟩,⟨(R (R Z2877 u117 117) u127 127),Z7603,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z5248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z6416,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z7039,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,Z7803,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z523 107),Z5509,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u27 Z1558 27),Z6715,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u62 Z2362 62),Z7204,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3595⟩,⟨⟨(R u7 Z710 7),(R (R Z5776 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,Z6805,Z1754,Z1754⟩,⟨Z2632,(R (R Z7437 u80 80) u99 99),Z2632,Z2632⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4945 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u5 5),Z6216,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z1971 u110 110),Z6924,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2961 121),(R Z7656 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),Z5296,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,Z6484,Z1210,Z1210⟩,⟨Z2171,(R (R Z7078 u80 80) u108 108),Z2171,Z2171⟩,⟨Z3372,(R Z7845 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z575,Z5561,Z575,Z575⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6739,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),Z7267,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3651⟩,⟨⟨Z759,Z5906,Z759,Z759⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z6829 u28 28),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2674,(R Z7481 u80 80),Z2674,Z2674⟩,Z3876⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4999 u56 56) u120 120),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1105,(R Z6277 u108 108),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z6953,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7723 u108 108),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5350 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z6560 u28 28),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨Z2256,Z7099,Z2256,Z2256⟩,Z3422⟩,⟨⟨(R Z621 u5 5),(R (R Z5640 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1659,(R Z6760 u108 108),Z1659,Z1659⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7325 u99 99),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3713⟩,⟨⟨(R u1 Z817 1),Z6012,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z6849 u99 99),Z1833,Z1833⟩,⟨(R u53 Z2723 53),(R Z7515 u99 99),(R u53 Z2723 53),(R u53 Z2723 53)⟩,(R (R Z4748 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5037,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1126,(R Z6340 u80 80),Z1126,Z1126⟩,⟨Z2061,(R Z6988 u108 108),Z2061,Z2061⟩,⟨(R u126 Z3201 126),(R Z7762 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z5376 u26 26) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1490,(R Z6636 u99 99),Z1490,Z1490⟩,⟨(R Z2316 u61 61),Z7146,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3472⟩,⟨⟨Z653,(R (R Z5714 u56 56) u120 120),Z653,Z653⟩,⟨Z1729,(R Z6782 u80 80),Z1729,Z1729⟩,⟨Z2586,(R Z7393 u108 108),Z2586,Z2586⟩,Z3760⟩,⟨⟨Z909,Z6068,Z909,Z909⟩,⟨(R u53 Z1877 53),Z6872,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u62 Z2792 62),Z7576,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4792 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4891 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z974 20),(R Z6156 u108 108),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1945,Z6895,Z1945,Z1945⟩,⟨(R u121 Z2949 121),(R (R Z7614 u99 99) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),Z5258,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z6432,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7055,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3323,(R Z7812 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z547,Z5514,Z547,Z547⟩,⟨(R u63 Z1569 63),Z6719,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2368 62),Z7218,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3615⟩,⟨⟨(R u7 Z719 7),Z5821,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z6809,Z1758,Z1758⟩,⟨Z2644,(R (R (R Z7449 u28 28) u80 80) u108 108),Z2644,Z2644⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4950 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u69 69),Z6232,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1976 u110 110),(R Z6932 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7692 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5328 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6500,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2188 u108 108) u110 110),Z7084,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3378⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z5574 u56 56) u120 120),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1634,(R Z6744 u108 108),Z1634,Z1634⟩,⟨Z2458,(R Z7288 u108 108),Z2458,Z2458⟩,Z3670⟩,⟨⟨Z771,Z5960,Z771,Z771⟩,⟨Z1821,Z6833,Z1821,Z1821⟩,⟨(R u20 Z2681 20),(R Z7491 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3880⟩⟩,⟨⟨⟨Z182,Z5007,Z182,Z182⟩,⟨Z1109,Z6292,Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z6966,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3115,(R (R Z7737 u28 28) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5356 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z6576 u99 99),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2260,Z7104,Z2260,Z2260⟩,Z3430⟩,⟨⟨Z629,(R (R Z5660 u56 56) u120 120),Z629,Z629⟩,⟨(R u1 Z1674 1),Z6768,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7349 u108 108),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3732⟩,⟨⟨(R u65 Z845 65),Z6024,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,(R Z6856 u99 99),Z1838,Z1838⟩,⟨(R u53 Z2735 53),(R Z7522 u28 28),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z4774⟩⟩,⟨⟨⟨Z291,(R (R Z5054 u56 56) u120 120),Z291,Z291⟩,⟨(R u7 Z1132 7),Z6360,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,(R (R Z6997 u28 28) u108 108),Z2074,Z2074⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7768 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z477,(R (R Z5391 u26 26) u90 90),Z477,Z477⟩,⟨Z1498,Z6656,Z1498,Z1498⟩,⟨Z2332,(R (R Z7154 u99 99) u108 108),Z2332,Z2332⟩,Z3517⟩,⟨⟨Z663,(R (R Z5729 u56 56) u120 120),Z663,Z663⟩,⟨Z1738,(R Z6791 u80 80),Z1738,Z1738⟩,⟨Z2598,(R Z7406 u80 80),Z2598,Z2598⟩,Z3776⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6084,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1893 u5 5),(R Z6878 u108 108),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7584 u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4932,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z982 20),(R Z6176 u80 80),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1953,Z6899,Z1953,Z1953⟩,⟨(R u121 Z2953 121),(R Z7628 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),Z5271,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z6452,Z1177,Z1177⟩,⟨Z2141,Z7063,Z2141,Z2141⟩,⟨Z3337,(R Z7824 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z553,Z5527,Z553,Z553⟩,⟨(R Z1600 u91 91),Z6731,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u63 Z2415 63),Z7240,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3632⟩,⟨⟨(R u7 Z725 7),(R (R Z5835 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R Z6814 u108 108),Z1762,Z1762⟩,⟨Z2661,(R Z7463 u80 80),Z2661,Z2661⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4971,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6248,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1986 7),(R Z6937 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7701 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z5335 u26 26) u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6520 u108 108),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z7088 u99 99),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,Z3385⟩,⟨⟨Z599,Z5598,Z599,Z599⟩,⟨Z1643,(R Z6749 u80 80),Z1643,Z1643⟩,⟨Z2467,(R Z7299 u80 80),Z2467,Z2467⟩,Z3690⟩,⟨⟨Z777,Z5976,Z777,Z777⟩,⟨Z1825,(R Z6839 u28 28),Z1825,Z1825⟩,⟨Z2695,(R Z7502 u28 28),Z2695,Z2695⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5014,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1115,(R Z6308 u80 80),Z1115,Z1115⟩,⟨Z2041,Z6973,Z2041,Z2041⟩,⟨(R Z3123 u108 108),(R (R Z7744 u28 28) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z436,(R (R Z5363 u26 26) u90 90),Z436,Z436⟩,⟨Z1459,Z6592,Z1459,Z1459⟩,⟨(R Z2265 u43 43),Z7117,(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3445⟩,⟨⟨Z641,Z5670,Z641,Z641⟩,⟨(R u65 Z1703 65),(R Z6772 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z7366 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩,⟨⟨(R u65 Z853 65),Z6036,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1863,Z6860,Z1863,Z1863⟩,⟨(R (R u53 Z2744 53) u61 61),(R Z7528 u28 28),(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩,(R (R Z4781 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5198 u26 26) u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1141 7),Z6380,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),(R Z7005 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7777 u99 99),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z5398 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u126 Z1536 126),Z6672,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2342 u110 110),Z7164,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3524⟩,⟨⟨Z695,Z5736,Z695,Z695⟩,⟨Z1743,(R Z6796 u28 28),Z1743,Z1743⟩,⟨Z2607,(R (R Z7413 u28 28) u80 80),Z2607,Z2607⟩,Z3787⟩,⟨⟨(R u27 (R u20 Z919 20) 27),Z6104,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R Z1919 u69 69),Z6883,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u63 (R u53 Z2839 53) 63),(R (R Z7590 u28 28) u99 99),(R u63 (R u53 Z2839 53) 63),(R u63 (R u53 Z2839 53) 63)⟩,(R (R Z4823 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4838,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z6124,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1924,Z6888,Z1924,Z1924⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7595 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z5222,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z6408,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),(R Z7027 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7798 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z5406 u26 26) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1553,Z6708,Z1553,Z1553⟩,⟨(R u62 Z2356 62),(R Z7184 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3589⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5765 u56 56) u120 120),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1751,Z6801,Z1751,Z1751⟩,⟨Z2619,(R Z7422 u80 80),Z2619,Z2619⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4941 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z6200,Z1023,Z1023⟩,⟨Z1963,Z6918,Z1963,Z1963⟩,⟨(R u121 Z2958 121),(R Z7636 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5289 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1196,Z6472,Z1196,Z1196⟩,⟨Z2159,(R Z7074 u80 80),Z2159,Z2159⟩,⟨Z3353,Z7835,Z3353,Z3353⟩⟩,⟨⟨Z564,Z5544,Z564,Z564⟩,⟨(R (R Z1605 u91 91) u127 127),Z6736,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u107 Z2432 107),(R (R Z7253 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3644⟩,⟨⟨(R u71 Z749 71),(R (R Z5860 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1788 u3 3),(R Z6822 u99 99),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2666,(R (R Z7472 u80 80) u99 99),Z2666,Z2666⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4991,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z6268 u99 99),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z6949 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,(R (R Z7714 u99 99) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5344 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u27 Z1358 27),(R Z6548 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2253,Z7096,Z2253,Z2253⟩,Z3413⟩,⟨⟨Z609,Z5625,Z609,Z609⟩,⟨(R Z1656 u80 80),(R Z6754 u28 28),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2488,(R Z7313 u99 99),Z2488,Z2488⟩,Z3708⟩,⟨⟨Z784,Z6000,Z784,Z784⟩,⟨Z1830,(R Z6846 u28 28),Z1830,Z1830⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7512 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4743⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5033 u56 56) u120 120),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1123,(R Z6328 u80 80),Z1123,Z1123⟩,⟨(R Z2055 u56 56),Z6983,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3197 126),(R (R Z7755 u28 28) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z453,(R (R Z5371 u26 26) u90 90),Z453,Z453⟩,⟨Z1484,Z6620,Z1484,Z1484⟩,⟨Z2304,Z7127,Z2304,Z2304⟩,Z3469⟩,⟨⟨(R Z650 u69 69),Z5709,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1723,Z6778,Z1723,Z1723⟩,⟨Z2581,(R Z7384 u108 108),Z2581,Z2581⟩,Z3754⟩,⟨⟨(R u20 Z868 20),Z6056,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1871,(R Z6867 u99 99),Z1871,Z1871⟩,⟨(R u62 (R u53 Z2781 53) 62),(R Z7557 u108 108),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩,(R (R Z4788 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z6144 u99 99),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1931,Z6892,Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z7605 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),Z5250,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z6420,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z7049 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,Z7806,Z3320,Z3320⟩⟩,⟨⟨(R u107 Z526 107),Z5510,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z6716 u80 80),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u62 Z2364 62),(R Z7208 u99 99),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3596⟩,⟨⟨(R u7 Z713 7),(R (R Z5780 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,Z6806,Z1755,Z1755⟩,⟨(R Z2635 u59 59),(R Z7439 u80 80),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4946 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R Z6220 u108 108),Z1051,Z1051⟩,⟨(R Z1972 u110 110),(R Z6925 u99 99),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2962 121),(R Z7678 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5300 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z6488,Z1222,Z1222⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7079 u80 80),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3373,Z7846,Z3373,Z3373⟩⟩,⟨⟨Z580,(R (R Z5563 u56 56) u120 120),Z580,Z580⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6740,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R Z7273 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3661⟩,⟨⟨Z761,(R Z5926 u99 99),Z761,Z761⟩,⟨Z1818,Z6830,Z1818,Z1818⟩,⟨(R u20 Z2675 20),(R (R Z7484 u80 80) u108 108),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3877⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5004,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1106,(R Z6280 u108 108),Z1106,Z1106⟩,⟨(R u71 Z2012 71),(R Z6955 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3102,(R Z7728 u108 108),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5352 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1439,(R Z6562 u28 28),Z1439,Z1439⟩,⟨Z2257,(R Z7100 u99 99),Z2257,Z2257⟩,Z3424⟩,⟨⟨(R Z623 u5 5),(R (R Z5644 u56 56) u120 120),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u1 Z1663 1),Z6762,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z7328 u108 108),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3725⟩,⟨⟨(R u1 Z823 1),(R Z6014 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z6851,Z1834,Z1834⟩,⟨(R u53 Z2726 53),Z7516,(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R Z4768 u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,(R (R Z5039 u56 56) u120 120),Z287,Z287⟩,⟨Z1127,(R Z6348 u80 80),Z1127,Z1127⟩,⟨Z2067,Z6990,Z2067,Z2067⟩,⟨(R u126 Z3203 126),(R (R Z7764 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z467,(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),Z467,Z467⟩,⟨Z1495,(R (R Z6640 u99 99) u108 108),Z1495,Z1495⟩,⟨(R Z2318 u61 61),Z7147,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3473⟩,⟨⟨Z654,Z5715,Z654,Z654⟩,⟨Z1734,(R (R Z6786 u80 80) u99 99),Z1734,Z1734⟩,⟨Z2587,(R Z7398 u80 80),Z2587,Z2587⟩,Z3762⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6072,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u53 Z1879 53),(R Z6874 u108 108),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u126 Z2815 126),(R Z7578 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4793 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4921 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z976 20),Z6160,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1948,Z6896,Z1948,Z1948⟩,⟨(R u121 Z2950 121),(R Z7623 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),Z5261,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z6436 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7059,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,(R Z7813 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z548,Z5516,Z548,Z548⟩,⟨(R u63 (R u27 Z1571 27) 63),Z6720,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨Z2401,Z7222,Z2401,Z2401⟩,Z3616⟩,⟨⟨(R u7 Z720 7),(R (R Z5825 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,Z6810,Z1759,Z1759⟩,⟨Z2646,(R (R Z7451 u28 28) u80 80),Z2646,Z2646⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4966,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z6236 u80 80),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1977,(R Z6933 u80 80),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7693 u28 28) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5330 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6508 u99 99),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2228 107),(R Z7085 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3380⟩,⟨⟨(R Z596 u108 108),Z5575,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1637,Z6745,Z1637,Z1637⟩,⟨Z2459,(R Z7293 u80 80),Z2459,Z2459⟩,Z3675⟩,⟨⟨Z774,Z5964,Z774,Z774⟩,⟨Z1822,Z6834,Z1822,Z1822⟩,⟨(R u20 Z2682 20),(R Z7494 u99 99),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3881⟩⟩,⟨⟨⟨Z185,(R (R Z5009 u56 56) u120 120),Z185,Z185⟩,⟨Z1110,(R Z6296 u80 80),Z1110,Z1110⟩,⟨(R u71 Z2023 71),(R Z6967 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3118 u108 108),(R Z7739 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5357 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z6580,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2261,Z7105,Z2261,Z2261⟩,Z3437⟩,⟨⟨Z631,Z5661,Z631,Z631⟩,⟨(R u65 Z1692 65),(R Z6769 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R (R Z7355 u28 28) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨(R u65 Z847 65),Z6028,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1856,Z6857,Z1856,Z1856⟩,⟨(R u53 Z2738 53),(R (R Z7524 u28 28) u99 99),(R u53 Z2738 53),(R u53 Z2738 53)⟩,Z4777⟩⟩,⟨⟨⟨Z292,(R (R Z5195 u26 26) u90 90),Z292,Z292⟩,⟨(R u7 Z1135 7),(R Z6364 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),(R Z6999 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 Z3231 63),(R Z7769 u99 99),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z479,(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120),Z479,Z479⟩,⟨Z1499,(R Z6660 u108 108),Z1499,Z1499⟩,⟨Z2334,Z7158,Z2334,Z2334⟩,Z3519⟩,⟨⟨Z667,Z5730,Z667,Z667⟩,⟨Z1739,Z6793,Z1739,Z1739⟩,⟨Z2599,(R (R Z7407 u80 80) u108 108),Z2599,Z2599⟩,Z3778⟩,⟨⟨(R Z915 u90 90),(R Z6086 u108 108),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1899,(R Z6879 u108 108),Z1899,Z1899⟩,⟨Z2825,Z7586,Z2825,Z2825⟩,Z4816⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4934 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u20 Z983 20),Z6180,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1954,Z6900,Z1954,Z1954⟩,⟨(R u121 Z2954 121),(R Z7629 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),Z5272,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z6456 u28 28),Z1182,Z1182⟩,⟨Z2145,(R Z7064 u108 108),Z2145,Z2145⟩,⟨Z3339,(R Z7825 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z555,(R (R Z5529 u56 56) u120 120),Z555,Z555⟩,⟨(R (R Z1601 u91 91) u127 127),Z6732,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2423 u43 43),(R Z7241 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3633⟩,⟨⟨(R u71 Z742 71),Z5841,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z6816,Z1763,Z1763⟩,⟨(R Z2662 u99 99),(R (R Z7464 u80 80) u108 108),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4976 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z6252,Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z6938 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7703,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),Z387,Z387⟩,⟨(R u121 Z1279 121),Z6524,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u107 Z2238 107) u108 108),Z7090,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3386⟩,⟨⟨Z602,Z5601,Z602,Z602⟩,⟨Z1650,Z6750,Z1650,Z1650⟩,⟨Z2472,(R (R Z7300 u80 80) u99 99),Z2472,Z2472⟩,Z3691⟩,⟨⟨Z779,Z5980,Z779,Z779⟩,⟨Z1826,(R Z6840 u28 28),Z1826,Z1826⟩,⟨Z2700,Z7503,Z2700,Z2700⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5018 u56 56) u120 120),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1116,(R (R Z6312 u28 28) u80 80),Z1116,Z1116⟩,⟨Z2045,(R Z6975 u99 99),Z2045,Z2045⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7749 u28 28) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z440,(R (R Z5365 u26 26) u90 90),Z440,Z440⟩,⟨Z1461,Z6596,Z1461,Z1461⟩,⟨(R Z2266 u43 43),(R Z7118 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3446⟩,⟨⟨Z644,(R (R Z5690 u56 56) u120 120),Z644,Z644⟩,⟨(R u65 Z1704 65),Z6773,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z7372,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3741⟩,⟨⟨(R u65 Z854 65),Z6040,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6861,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R u53 Z2745 53) u61 61),(R Z7529 u28 28),(R (R u53 Z2745 53) u61 61),(R (R u53 Z2745 53) u61 61)⟩,Z4782⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5200 u26 26) u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1143 7),Z6384,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u120 120),Z7011,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7778 u99 99) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z488,(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),Z488,Z488⟩,⟨(R u126 Z1541 126),Z6680,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u110 110),Z7165,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3550⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5740 u56 56) u120 120),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1744,Z6797,Z1744,Z1744⟩,⟨Z2608,(R (R Z7416 u80 80) u99 99),Z2608,Z2608⟩,Z3789⟩,⟨⟨(R u27 (R u20 Z922 20) 27),Z6108,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6884,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u63 (R u53 Z2840 53) 63),(R Z7591 u28 28),(R u63 (R u53 Z2840 53) 63),(R u63 (R u53 Z2840 53) 63)⟩,Z4828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4842,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z6128,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1925,Z6889,Z1925,Z1925⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7596 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z5227,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z6410 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2102 57),(R Z7032 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3317,(R (R Z7799 u99 99) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z493,(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),Z493,Z493⟩,⟨(R u27 Z1554 27),Z6712,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u62 Z2358 62),(R (R Z7198 u80 80) u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3591⟩,⟨⟨Z705,Z5766,Z705,Z705⟩,⟨Z1752,(R Z6802 u108 108),Z1752,Z1752⟩,⟨Z2620,(R (R Z7430 u80 80) u108 108),Z2620,Z2620⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4942 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u53 Z1032 53),(R Z6208 u99 99),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1966,Z6919,Z1966,Z1966⟩,⟨(R u121 Z2959 121),(R Z7639 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),Z5292,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u20 Z1199 20),Z6476,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2161,(R (R Z7075 u80 80) u99 99),Z2161,Z2161⟩,⟨Z3355,(R Z7838 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z5548 u56 56) u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1606,Z6737,Z1606,Z1606⟩,⟨(R u107 Z2434 107),(R Z7261 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3645⟩,⟨⟨(R u71 Z751 71),(R (R Z5866 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z6825 u108 108),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2668,(R (R Z7475 u80 80) u108 108),Z2668,Z2668⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4994,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,Z6272,Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6950,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z7716 u99 99),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5346 u26 26) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z6552 u28 28),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2254,(R Z7097 u28 28),Z2254,Z2254⟩,Z3415⟩,⟨⟨Z615,(R (R Z5629 u56 56) u120 120),Z615,Z615⟩,⟨(R Z1657 u80 80),Z6755,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z7316 u108 108),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3710⟩,⟨⟨Z811,(R Z6004 u99 99),Z811,Z811⟩,⟨Z1831,(R Z6847 u28 28),Z1831,Z1831⟩,⟨(R (R Z2718 u84 84) u120 120),Z7513,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4744⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5034,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1124,(R Z6332 u80 80),Z1124,Z1124⟩,⟨Z2057,(R Z6985 u99 99),Z2057,Z2057⟩,⟨(R u126 Z3199 126),(R (R Z7759 u28 28) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z5374 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1485,Z6628,Z1485,Z1485⟩,⟨Z2310,(R (R Z7133 u28 28) u108 108),Z2310,Z2310⟩,Z3470⟩,⟨⟨(R Z651 u69 69),Z5710,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1724,(R Z6779 u80 80),Z1724,Z1724⟩,⟨Z2582,(R Z7388 u108 108),Z2582,Z2582⟩,Z3756⟩,⟨⟨(R u20 Z877 20),Z6060,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u53 Z1874 53),Z6869,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u62 Z2789 62),(R Z7563 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4789 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4865 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u20 Z971 20),Z6148,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1934,Z6893,Z1934,Z1934⟩,⟨(R u57 Z2946 57),(R Z7608 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),Z5253,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z6424 u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z7053 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R Z7808 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5511,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6717,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u62 Z2365 62),(R Z7211 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3613⟩,⟨⟨(R u7 Z714 7),(R (R Z5786 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,Z6807,Z1756,Z1756⟩,⟨Z2640,(R (R Z7440 u80 80) u108 108),Z2640,Z2640⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4947 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1054,Z6224,Z1054,Z1054⟩,⟨(R Z1974 u110 110),Z6927,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2963 121),(R Z7683 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5304 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1229 u84 84),Z6492,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2185 u108 108) u110 110),Z7082,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3375,Z7848,Z3375,Z3375⟩⟩,⟨⟨Z586,Z5566,Z586,Z586⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6741 u99 99),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,(R (R Z7274 u99 99) u108 108),Z2454,Z2454⟩,Z3663⟩,⟨⟨Z764,Z5930,Z764,Z764⟩,⟨Z1819,Z6831,Z1819,Z1819⟩,⟨(R u20 Z2676 20),Z7489,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3878⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5005,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1107,Z6284,Z1107,Z1107⟩,⟨(R u71 Z2013 71),Z6960,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3104,(R Z7729 u108 108),Z3104,Z3104⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5353 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z6568 u28 28),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2258,Z7102,Z2258,Z2258⟩,Z3425⟩,⟨⟨(R Z625 u5 5),(R (R Z5650 u56 56) u120 120),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u1 Z1666 1),(R Z6764 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z7339 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3727⟩,⟨⟨(R u65 Z840 65),(R Z6016 u108 108),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,(R Z6852 u108 108),Z1836,Z1836⟩,⟨(R u53 Z2729 53),(R Z7518 u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4771⟩⟩,⟨⟨⟨Z288,(R (R Z5044 u56 56) u120 120),Z288,Z288⟩,⟨Z1128,Z6352,Z1128,Z1128⟩,⟨Z2069,(R Z6993 u28 28),Z2069,Z2069⟩,⟨(R u126 Z3206 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z470,(R (R Z5380 u26 26) u90 90),Z470,Z470⟩,⟨Z1496,(R Z6644 u99 99),Z1496,Z1496⟩,⟨(R Z2319 u61 61),(R Z7148 u108 108),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3475⟩,⟨⟨Z656,Z5725,Z656,Z656⟩,⟨Z1735,(R Z6788 u80 80),Z1735,Z1735⟩,⟨Z2590,(R Z7400 u80 80),Z2590,Z2590⟩,Z3763⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6076 u99 99),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u53 Z1885 53),Z6875,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u126 Z2816 126),Z7579,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4794 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4925,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z977 20),Z6168,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1949,(R Z6897 u108 108),Z1949,Z1949⟩,⟨(R u121 Z2951 121),Z7625,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5265 u56 56) u120 120),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1174 71),Z6440,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z7060,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,Z7815,Z3328,Z3328⟩⟩,⟨⟨Z550,(R (R Z5518 u56 56) u120 120),Z550,Z550⟩,⟨Z1581,(R Z6727 u108 108),Z1581,Z1581⟩,⟨(R u63 Z2404 63),(R Z7223 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3619⟩,⟨⟨(R u7 Z722 7),Z5826,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R Z6811 u99 99),Z1760,Z1760⟩,⟨Z2648,(R (R Z7457 u80 80) u108 108),Z2648,Z2648⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4967,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6240,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1981 7),(R Z6935 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7694 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5333 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6512,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2234 107),Z7086,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3382⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5578 u56 56) u120 120),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1639,Z6746,Z1639,Z1639⟩,⟨Z2461,(R Z7294 u80 80),Z2461,Z2461⟩,Z3677⟩,⟨⟨Z775,Z5968,Z775,Z775⟩,⟨Z1823,(R Z6835 u108 108),Z1823,Z1823⟩,⟨(R u20 Z2686 20),(R Z7497 u108 108),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z5010,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1113,(R Z6300 u80 80),Z1113,Z1113⟩,⟨(R Z2024 u99 99),Z6969,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z3120 u108 108),(R (R Z7741 u28 28) u99 99),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u84 84) u91 91),Z6584,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2262,Z7106,Z2262,Z2262⟩,Z3441⟩,⟨⟨Z632,Z5665,Z632,Z632⟩,⟨(R u65 Z1694 65),Z6770,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R (R Z7358 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩,⟨⟨(R u65 Z849 65),Z6030,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z6858,Z1857,Z1857⟩,⟨(R (R u53 Z2740 53) u61 61),(R Z7526 u28 28),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩,Z4778⟩⟩,⟨⟨⟨Z293,(R (R Z5196 u26 26) u90 90),Z293,Z293⟩,⟨(R u7 Z1137 7),Z6368,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,(R Z7000 u28 28),Z2078,Z2078⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7771,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z481,(R (R Z5395 u26 26) u90 90),Z481,Z481⟩,⟨(R u126 Z1530 126),Z6664,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,(R Z7159 u108 108),Z2336,Z2336⟩,Z3521⟩,⟨⟨(R Z675 u30 30),Z5732,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1740,Z6794,Z1740,Z1740⟩,⟨Z2602,(R Z7409 u80 80),Z2602,Z2602⟩,Z3780⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6092,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1902,Z6881,Z1902,Z1902⟩,⟨(R u63 (R u53 Z2836 53) 63),(R Z7588 u28 28),(R u63 (R u53 Z2836 53) 63),(R u63 (R u53 Z2836 53) 63)⟩,Z4819⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4938 u26 26) u90 90),Z35,Z35⟩,⟨(R u20 Z986 20),Z6184,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1956,Z6906,Z1956,Z1956⟩,⟨(R u121 Z2955 121),Z7632,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5274 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,Z6460,Z1184,Z1184⟩,⟨Z2147,(R Z7068 u80 80),Z2147,Z2147⟩,⟨Z3341,(R Z7826 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z557,Z5532,Z557,Z557⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6733 u80 80),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u107 Z2428 107),Z7243,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3635⟩,⟨⟨(R u71 Z745 71),(R (R Z5844 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,Z6817,Z1764,Z1764⟩,⟨(R Z2663 u99 99),(R Z7465 u80 80),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4979,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z6256 u28 28),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R (R Z6939 u80 80) u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z7705 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5338 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z6528,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z7091 u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,Z3388⟩,⟨⟨Z603,(R (R Z5605 u56 56) u120 120),Z603,Z603⟩,⟨(R Z1653 u80 80),Z6751,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2475 u64 64),(R Z7302 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3692⟩,⟨⟨Z780,Z5984,Z780,Z780⟩,⟨Z1827,(R (R Z6841 u28 28) u99 99),Z1827,Z1827⟩,⟨Z2706,(R Z7505 u99 99),Z2706,Z2706⟩,Z4734⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z5029,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1118,(R Z6316 u80 80),Z1118,Z1118⟩,⟨Z2052,Z6976,Z2052,Z2052⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z441,(R (R Z5366 u26 26) u90 90),Z441,Z441⟩,⟨(R (R Z1469 u30 30) u61 61),Z6600,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2267 u43 43),Z7123,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3449⟩,⟨⟨(R Z646 u69 69),(R (R Z5695 u56 56) u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1706 u99 99),Z6774,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2556 u117 117),Z7375,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3750⟩,⟨⟨(R u65 Z856 65),(R Z6044 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6864 u99 99),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2772,(R Z7535 u108 108),Z2772,Z2772⟩,(R (R Z4785 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5201 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z6392,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u120 120),(R Z7012 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7783 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z5401 u26 26) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u126 Z1542 126),Z6688,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2346 u110 110),(R Z7167 u108 108),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3572⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5741,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1746,Z6798,Z1746,Z1746⟩,⟨Z2611,(R Z7418 u80 80),Z2611,Z2611⟩,Z3792⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z6112 u80 80),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6885,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u63 Z2843 63),(R Z7592 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4846 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6136,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1926,Z6890,Z1926,Z1926⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7601 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5232 u56 56) u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z1161 71),(R Z6412 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7038 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3318,(R Z7801 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u63 Z1557 63),Z6713,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2360 62),Z7203,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3593⟩,⟨⟨(R u7 Z707 7),(R (R Z5771 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,Z6804,Z1753,Z1753⟩,⟨Z2623,(R Z7436 u80 80),Z2623,Z2623⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4944 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u53 Z1038 53),Z6212,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1969,Z6923,Z1969,Z1969⟩,⟨(R u121 Z2960 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5295 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u56 56),(R Z6480 u108 108),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2162,(R Z7077 u80 80),Z2162,Z2162⟩,⟨Z3359,(R Z7843 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z574,Z5559,Z574,Z574⟩,⟨Z1614,(R Z6738 u28 28),Z1614,Z1614⟩,⟨(R u107 Z2438 107),Z7263,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3647⟩,⟨⟨(R Z754 u80 80),Z5890,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6827,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u20 Z2670 20),(R (R Z7479 u80 80) u108 108),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3875⟩⟩,⟨⟨⟨Z141,Z4995,Z141,Z141⟩,⟨Z1104,Z6276,Z1104,Z1104⟩,⟨(R u7 Z1997 7),(R Z6952 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7719 u108 108),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R Z6556 u28 28) u108 108),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2255,Z7098,Z2255,Z2255⟩,Z3420⟩,⟨⟨(R Z620 u5 5),(R (R Z5635 u56 56) u120 120),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1658 u80 80),(R Z6757 u99 99),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z7322 u28 28),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3712⟩,⟨⟨(R u1 Z814 1),Z6008,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,Z6848,Z1832,Z1832⟩,⟨(R u53 Z2722 53),Z7514,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z4746⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5036,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1125,(R (R Z6336 u80 80) u108 108),Z1125,Z1125⟩,⟨Z2058,Z6986,Z2058,Z2058⟩,⟨(R u126 Z3200 126),(R Z7761 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z462,(R (R Z5375 u26 26) u90 90),Z462,Z462⟩,⟨Z1487,(R Z6632 u99 99),Z1487,Z1487⟩,⟨Z2313,(R Z7145 u99 99),Z2313,Z2313⟩,Z3471⟩,⟨⟨Z652,Z5711,Z652,Z652⟩,⟨Z1726,(R Z6780 u80 80),Z1726,Z1726⟩,⟨Z2585,Z7390,Z2585,Z2585⟩,Z3757⟩,⟨⟨Z897,(R Z6064 u28 28),Z897,Z897⟩,⟨Z1876,(R Z6870 u108 108),Z1876,Z1876⟩,⟨(R u62 Z2790 62),(R Z7568 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4791 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),Z6152,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1937,(R Z6894 u99 99),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7613 u99 99),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z5256,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z6428,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7054,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3322,Z7809,Z3322,Z3322⟩⟩,⟨⟨Z546,Z5513,Z546,Z546⟩,⟨(R u63 Z1568 63),Z6718,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u62 Z2367 62),(R Z7217 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3614⟩,⟨⟨(R u7 Z716 7),(R (R Z5820 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R Z6808 u28 28),Z1757,Z1757⟩,⟨Z2643,(R Z7442 u80 80),Z2643,Z2643⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1060,Z6228,Z1060,Z1060⟩,⟨(R Z1975 u110 110),(R Z6928 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2964 121),(R Z7688 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5310 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6496 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2187 u110 110),Z7083,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3376,(R Z7851 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5569 u56 56) u120 120),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1633,Z6743,Z1633,Z1633⟩,⟨Z2455,(R Z7283 u108 108),Z2455,Z2455⟩,Z3665⟩,⟨⟨Z770,Z5956,Z770,Z770⟩,⟨Z1820,(R Z6832 u99 99),Z1820,Z1820⟩,⟨Z2680,Z7490,Z2680,Z2680⟩,Z3879⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5006,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1108,Z6288,Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z6961 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3106,Z7732,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5355 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6572,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2259,(R Z7103 u108 108),Z2259,Z2259⟩,Z3427⟩,⟨⟨Z628,Z5655,Z628,Z628⟩,⟨(R u1 Z1672 1),Z6765,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7346 u99 99),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3729⟩,⟨⟨(R u65 Z843 65),Z6020,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,Z6854,Z1837,Z1837⟩,⟨(R u53 Z2731 53),Z7520,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z4772⟩⟩,⟨⟨⟨Z289,(R (R Z5048 u56 56) u120 120),Z289,Z289⟩,⟨Z1129,Z6356,Z1129,Z1129⟩,⟨Z2071,(R Z6996 u28 28),Z2071,Z2071⟩,⟨(R u126 Z3208 126),(R Z7766 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z473,(R (R Z5390 u26 26) u90 90),Z473,Z473⟩,⟨Z1497,(R Z6652 u99 99),Z1497,Z1497⟩,⟨(R Z2320 u61 61),(R Z7153 u99 99),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3512⟩,⟨⟨Z657,Z5726,Z657,Z657⟩,⟨Z1736,(R (R Z6789 u80 80) u108 108),Z1736,Z1736⟩,⟨Z2596,(R (R Z7404 u80 80) u99 99),Z2596,Z2596⟩,Z3775⟩,⟨⟨(R Z913 u84 84),Z6080,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u53 Z1888 53),Z6876,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u126 Z2818 126),(R Z7581 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R (R Z4796 u26 26) u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4929,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z980 20),Z6172,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1951,Z6898,Z1951,Z1951⟩,⟨(R u121 Z2952 121),Z7626,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,Z5270,Z334,Z334⟩,⟨(R u71 Z1175 71),Z6448,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z7061 u99 99),Z2136,Z2136⟩,⟨Z3333,(R (R Z7823 u99 99) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z551,Z5524,Z551,Z551⟩,⟨Z1582,Z6729,Z1582,Z1582⟩,⟨Z2405,(R Z7234 u108 108),Z2405,Z2405⟩,Z3620⟩,⟨⟨(R u7 Z723 7),(R (R Z5829 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,Z6813,Z1761,Z1761⟩,⟨(R Z2660 u99 99),(R (R Z7461 u80 80) u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4968,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6244,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1984 7),(R (R Z6936 u28 28) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7695 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5334 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z6516,Z1235,Z1235⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z7087,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,Z3384⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5595 u56 56) u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1641,Z6748,Z1641,Z1641⟩,⟨Z2463,(R Z7298 u80 80),Z2463,Z2463⟩,Z3689⟩,⟨⟨Z776,(R Z5972 u80 80),Z776,Z776⟩,⟨Z1824,Z6837,Z1824,Z1824⟩,⟨Z2694,Z7499,Z2694,Z2694⟩,Z3883⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5013,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1114,(R Z6304 u80 80),Z1114,Z1114⟩,⟨Z2030,(R Z6972 u28 28),Z2030,Z2030⟩,⟨(R Z3121 u108 108),(R Z7743 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5361 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z6588 u108 108),Z1447,Z1447⟩,⟨(R Z2264 u43 43),(R Z7114 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3443⟩,⟨⟨Z635,(R (R Z5669 u56 56) u120 120),Z635,Z635⟩,⟨(R u65 Z1695 65),Z6771,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z7363 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737⟩,⟨⟨(R u65 Z851 65),Z6032,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1860,(R Z6859 u108 108),Z1860,Z1860⟩,⟨(R (R u53 Z2741 53) u61 61),(R (R Z7527 u28 28) u108 108),(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩,Z4779⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5197 u26 26) u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1139 7),(R Z6376 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),Z7004,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7772 u108 108),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z484,(R (R Z5397 u26 26) u90 90),Z484,Z484⟩,⟨(R u126 Z1535 126),Z6668,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,(R Z7163 u108 108),Z2339,Z2339⟩,Z3522⟩,⟨⟨Z683,(R (R Z5735 u56 56) u120 120),Z683,Z683⟩,⟨Z1741,Z6795,Z1741,Z1741⟩,⟨Z2605,(R Z7412 u80 80),Z2605,Z2605⟩,Z3782⟩,⟨⟨Z917,Z6100,Z917,Z917⟩,⟨(R Z1918 u117 117),Z6882,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u53 Z2838 53),(R Z7589 u28 28),(R u53 Z2838 53),(R u53 Z2838 53)⟩,Z4820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4939 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z989 20),Z6188,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1957,Z6912,Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z7633 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),Z5275,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1187 20),Z6464,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2151,(R Z7069 u80 80),Z2151,Z2151⟩,⟨Z3351,(R (R Z7827 u99 99) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z559,Z5535,Z559,Z559⟩,⟨(R Z1603 u127 127),Z6734,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2429,(R Z7244 u108 108),Z2429,Z2429⟩,Z3641⟩,⟨⟨(R u71 Z746 71),(R (R Z5850 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,Z6818,Z1771,Z1771⟩,⟨(R Z2664 u99 99),(R (R Z7469 u80 80) u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4983,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z6260,Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z6941 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7707,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5341 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6532,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z7092,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,Z3390⟩,⟨⟨Z605,Z5610,Z605,Z605⟩,⟨Z1654,Z6752,Z1654,Z1654⟩,⟨(R Z2477 u64 64),(R (R Z7303 u80 80) u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3696⟩,⟨⟨Z782,Z5988,Z782,Z782⟩,⟨Z1828,(R Z6843 u28 28),Z1828,Z1828⟩,⟨(R (R Z2714 u84 84) u120 120),Z7506,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4735 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,Z5030,Z247,Z247⟩,⟨Z1119,(R Z6320 u80 80),Z1119,Z1119⟩,⟨(R Z2053 u56 56),(R Z6978 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z7752 u28 28) u99 99),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z444,(R (R Z5367 u26 26) u90 90),Z444,Z444⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6604 u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2268,(R Z7124 u108 108),Z2268,Z2268⟩,Z3452⟩,⟨⟨(R Z647 u69 69),(R (R Z5699 u56 56) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1712,(R Z6775 u108 108),Z1712,Z1712⟩,⟨Z2560,(R (R Z7379 u99 99) u108 108),Z2560,Z2560⟩,Z3752⟩,⟨⟨Z859,Z6048,Z859,Z859⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z6865 u99 99) u108 108),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 (R u53 Z2777 53) 62),(R (R Z7548 u99 99) u108 108),(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩,(R (R Z4786 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5202 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z6400,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z7017 u99 99),Z2083,Z2083⟩,⟨(R u126 Z3303 126),(R Z7787 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5403 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1546 126),(R Z6700 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2351 62),Z7179,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3575⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5750 u56 56) u120 120),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1749,(R Z6799 u99 99),Z1749,Z1749⟩,⟨Z2612,(R (R Z7419 u80 80) u108 108),Z2612,Z2612⟩,Z3803⟩,⟨⟨(R u27 Z935 27),Z6116,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6886 u80 80),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z7593 u28 28) u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33061 ok33061)
