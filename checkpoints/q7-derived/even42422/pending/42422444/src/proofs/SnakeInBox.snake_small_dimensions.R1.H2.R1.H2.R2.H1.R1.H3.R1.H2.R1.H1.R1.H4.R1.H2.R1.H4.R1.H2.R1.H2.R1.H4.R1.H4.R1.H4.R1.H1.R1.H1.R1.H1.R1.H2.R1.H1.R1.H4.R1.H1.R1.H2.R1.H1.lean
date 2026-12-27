import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s31579 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 126452897726488) (lf 155659) (lf 155659)) (node (lf 1333122667058085924) (lf 622632) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1008921229322158224) (lf 139654620758136) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140203773452463) (lf 8560172037099036901396) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000833945388945089052676) (lf 119852807847947) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 9150593961442522431532) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245001371) (lf 134706147819630) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902398014) (lf 909834889216999492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108525670547) (lf 1053947873035026456) (lf 117108525670547) (lf 117108525670547)) (node (lf 1153027620231053472) (lf 119859653066816) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9445746397716005126304) (lf 891802895300214820) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195179)) (node (node (lf 10671579287) (lf 8633941003393546321948) (lf 10671579287) (lf 10671579287)) (node (lf 15638012101) (lf 1144050653250650188) (lf 15638012101) (lf 15638012101)) (node (lf 57731273269289) (lf 8781316788803793485836) (lf 57731273269289) (lf 57731273269289)) (lf 3318163))) (node (node (node (lf 1335435) (lf 10469212171) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 15301640232) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 134705073684574) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 828752502127362080) (lf 1007699) (lf 1007699))) (node (node (lf 81605370723245044590002182) (lf 1026940568519524363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 104465954029718) (lf 1144019866924613684) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241755165) (lf 101164466110476) (lf 6241755165) (lf 6241755165)) (lf 3227907)) (node (node (lf 10404098780955983101962) (lf 14227767320) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55530505150531) (lf 116561655005256) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930430971973) (lf 891806193835098154) (lf 59930430971973) (lf 59930430971973)) (lf 3506485)) (node (node (lf 106113677893777) (lf 8265096193911231774748) (lf 106113677893777) (lf 106113677893777)) (node (lf 981897982089117834) (lf 9150621005030519259220) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080093896) (lf 7453232280287582666764) (lf 136355080093896) (lf 136355080093896)) (lf 3359083))) (node (node (node (lf 10000375941) (lf 94563100622859) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 1053936877918650412) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728663) (lf 1103486372243030036) (lf 1728663) (lf 1728663)) (node (lf 2007253) (lf 8560081973902582349860) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 1144042956669141003) (lf 1187857) (lf 1187857)) (node (lf 11732696719620923834398) (lf 1144030862041055284) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321435) (lf 999880490264281108) (lf 15101321435) (lf 15101321435)) (lf 3326223)) (node (node (lf 10478164982626875818004) (lf 1144042956669141016) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8412670170696942895236) (lf 139651399532616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474179749) (lf 936853185225162814) (lf 128108474179749) (lf 128108474179749)) (lf 3211591)) (node (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 126458467762266) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962027) (lf 7453376395475658784780) (lf 131407411962027) (lf 131407411962027)) (lf 3506553))) (node (node (node (lf 900799099506311300) (lf 900825487650652224) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 1144008871808434220) (lf 11879702699) (lf 11879702699)) (node (lf 16711950549) (lf 1103496268921569316) (lf 16711950549) (lf 16711950549)) (node (lf 1007707) (lf 8560226090190170095654) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 128649974317080) (lf 14027202705) (lf 14027202705)) (node (lf 1581121) (lf 1144042956669141044) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 1044919785072951322) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925)) (node (node (lf 990878240020267148) (lf 8486276978811053899804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 1053965465221333068) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 1071984263790706792) (lf 128108608413863) (lf 128108608413863)) (lf 3244369)) (node (node (lf 125355399856260) (lf 1144008871808172072) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 136354475212896) (lf 14966972615) (lf 14966972615)) (node (lf 15906676909) (lf 8560009907512451268628) (lf 15906676909) (lf 15906676909)) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 1138712) (lf 548883) (lf 548883)) (node (lf 10994466657705893576714) (lf 1026937269984591912) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123159329702032) (lf 134700107628564) (lf 123159329702032) (lf 123159329702032)) (node (lf 1144045712696787118) (lf 828753600967917590) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 95118293082253) (lf 1105996) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 9150611975841031946284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253801626) (lf 1103509465611436106) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140754603065566) (lf 1044943977549987910) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 116558702747794) (lf 954873077803057176) (lf 116558702747794) (lf 116558702747794)) (node (lf 5033730115) (lf 8634103152771341254720) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1044925282631090212) (lf 7181492323) (lf 7181492323)) (lf 3440941)) (node (node (lf 14966841503) (lf 8265042150715703230492) (lf 14966841503) (lf 14966841503)) (node (lf 14027399305) (lf 119860995244116) (lf 14027399305) (lf 14027399305)) (node (lf 66527500509225) (lf 828747003226963980) (lf 66527500509225) (lf 66527500509225)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 109955994943499) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 15435874344) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308434414017740820) (lf 1103463281961631756) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 679987) (lf 882806692772347936) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 1026943867054456843) (lf 1433745) (lf 1433745)) (node (lf 12752044182) (lf 119852807847988) (lf 12752044182) (lf 12752044182)) (node (lf 15101305045) (lf 936825697434468364) (lf 15101305045) (lf 15101305045)) (lf 3416479)) (node (node (lf 120407194837147) (lf 14630469656) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042054213) (lf 8634085142770878251080) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 909823890879496240) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309887)) (node (node (lf 864779649745649808) (lf 9150539909450900865052) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8634058124478159274122) (lf 136353669906516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 7305676342096147333132) (lf 61030076604459) (lf 61030076604459)) (lf 3506539))) (node (node (node (lf 13221666949) (lf 1008900880973791243) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 8412580083304722071596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14967005383) (lf 1103509461987557396) (lf 14967005383) (lf 14967005383)) (node (lf 2039929) (lf 8560226089090658467876) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 85764591550488) (lf 3288604689) (lf 3288604689)) (node (lf 12953575583) (lf 1144034160575987764) (lf 12953575583) (lf 12953575583)) (node (lf 17114603743) (lf 747680010642702358) (lf 17114603743) (lf 17114603743)) (lf 3293463)) (node (node (lf 88521223397525) (lf 864776894657396764) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630151028807) (lf 1035944469373550668) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003056068993060733092) (lf 936856483760046148) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342663)) (node (node (lf 1351717) (lf 9371999917527620468764) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 9371999951612480929882) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458690218) (lf 8191264172823892541452) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3375485))) (node (node (node (lf 1138699) (lf 1144019866924613643) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 8634031084182186917932) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 1103509463195516966) (lf 1794139) (lf 1794139)) (node (lf 1711434936395595868) (lf 909828291207708714) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1812127763) (lf 94563100622872) (lf 1812127763) (lf 1812127763)) (node (lf 175926222913568) (lf 8633977051981774651456) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401323032608) (lf 101165808287776) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3178785)) (node (node (lf 2214846487) (lf 900805692213329948) (lf 2214846487) (lf 2214846487)) (node (lf 12101532530700077023300) (lf 1053967664244621388) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191)) (lf 3424597)) (node (node (lf 10846892702916925472774) (lf 136347495333928) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 53331750412365) (lf 9150639028225121796196) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 828752501322055700) (lf 69826438324303) (lf 69826438324303)) (lf 85770966892568)))) (node (node (node (node (lf 1138821) (lf 85765396856843) (lf 1138821) (lf 1138821)) (node (lf 129204227498147) (lf 1144030862041055272) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698586323) (lf 134701315588134) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 6272631660065350516762) (lf 1007733) (lf 1007733))) (node (node (lf 774698310208405636) (lf 981901273039798283) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387172460461703204) (lf 9150638997438796218412) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869909) (lf 1103512766159634536) (lf 6241869909) (lf 6241869909)) (node (lf 17249067257) (lf 1044949475108126800) (lf 17249067257) (lf 17249067257))) (node (node (lf 10256524826167014998022) (lf 116553870311448) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161584323) (lf 9371981922920320254016) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 882796795557085222) (lf 15369789603) (lf 15369789603)) (lf 3178801)) (node (node (lf 53328528777241) (lf 981870486714155036) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 7453205258689818394636) (lf 136904835916005) (lf 136904835916005)) (lf 3375461))) (node (node (node (lf 4630618117) (lf 126452897726504) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 16643981352) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916693) (lf 765688910721662988) (lf 14295916693) (lf 14295916693)) (node (lf 16376414418) (lf 8781532972581023940640) (lf 16376414418) (lf 16376414418))) (node (node (lf 1695883) (lf 1144037459110920203) (lf 1695883) (lf 1695883)) (node (lf 1556650) (lf 136347495530548) (lf 1556650) (lf 1556650)) (node (lf 1826911) (lf 747678911131074580) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 14698143899) (lf 1144037459110920216) (lf 14698143899) (lf 14698143899)) (node (lf 125907571876035) (lf 8634103157169387765832) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304034852) (lf 107764488667204) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440961)) (node (node (lf 1008911880453062800) (lf 119857237147676) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 42336231399437) (lf 8634085152666482901082) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288167125515646877738) (lf 8560054939110678544396) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3342703))) (node (node (node (lf 188423) (lf 5100699659) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 9371846803936382615596) (lf 4228259887) (lf 4228259887)) (node (lf 122059885166742) (lf 101165808181280) (lf 122059885166742) (lf 122059885166742)) (node (lf 206716307144808) (lf 882806693175001126) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10805715085) (lf 10469212184) (lf 10805715085) (lf 10805715085)) (node (lf 140200686117039) (lf 1053967664244621364) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587355) (lf 891795198718820374) (lf 17114587355) (lf 17114587355)) (lf 3490073)) (node (node (lf 121506572230805) (lf 1053928081825529884) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736546106405347334) (lf 1144030862041055308) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616135) (lf 1044943974328762438) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 55528894341157) (lf 94561490010152) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 8634103170363527299168) (lf 7449862223) (lf 7449862223)) (node (lf 7315742821) (lf 8781695091172493295628) (lf 7315742821) (lf 7315742821)) (lf 3473789))) (node (node (node (lf 614411) (lf 1008916276754251848) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 8412697176895033917484) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357895706) (lf 1103489672657010736) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007277) (lf 8191264189316566958122) (lf 2007277) (lf 2007277))) (node (node (lf 14161240211) (lf 11543085080) (lf 14161240211) (lf 14161240211)) (node (lf 106115691323553) (lf 1053947873035124800) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321377) (lf 936836692550746144) (lf 15101321377) (lf 15101321377)) (lf 3162407)) (node (node (lf 6375596059) (lf 1008892084880834588) (lf 6375596059) (lf 6375596059)) (node (lf 110514274869385) (lf 15435874380) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071984270166769830) (lf 828743704692031500) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3359067)) (node (node (lf 11745419427) (lf 1053947873035026472) (lf 11745419427) (lf 11745419427)) (node (lf 53331750395921) (lf 128658296356966) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503516619794991923246) (lf 6494019607249497178132) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060319256)))) (node (node (node (node (lf 1204359) (lf 981870486713761803) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 1053965465221333032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 134702926200894) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 7674611231267590848538) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 1035944471588290644) (lf 385035) (lf 385035)) (node (lf 12819308711) (lf 105558217064500) (lf 12819308711) (lf 12819308711)) (node (lf 6510321741) (lf 738667313829806092) (lf 6510321741) (lf 6510321741)) (node (lf 17249018049) (lf 8560226109981379395658) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143619768341) (lf 622616) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 1008916274136842312) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 1044926382142717990) (lf 15772442819) (lf 15772442819)) (lf 3326257)) (node (node (lf 87046201075363972919820304) (lf 10469605404) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291233317385788735498) (lf 125358553464916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425608) (lf 8560027917512914272268) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506533))) (node (node (node (lf 9463472261) (lf 136348502523944) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 954857684640104492) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295802005) (lf 1103509461450686476) (lf 14295802005) (lf 14295802005)) (node (lf 958549) (lf 7453250307880231714852) (lf 958549) (lf 958549))) (node (node (lf 1433759) (lf 15435874315) (lf 1433759) (lf 1433759)) (node (lf 12752076954) (lf 1035944469373550644) (lf 12752076954) (lf 12752076954)) (node (lf 69825364451359) (lf 882786899952435220) (lf 69825364451359) (lf 69825364451359)) (lf 3162383)) (node (node (lf 18143888236565) (lf 1144039658134208536) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 9371981927318366765128) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681061) (lf 122058139828318) (lf 130307497681061) (lf 130307497681061)) (lf 3178821)) (node (node (lf 2886000675) (lf 123155772080156) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947084) (lf 8486529214475047567450) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900334283) (lf 882806691430170636) (lf 130307900334283) (lf 130307900334283)) (lf 3408249))) (node (node (node (lf 1237127) (lf 126452897726516) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 1026915279751970860) (lf 7449468971) (lf 7449468971)) (node (lf 1843401) (lf 1103478676735262756) (lf 1843401) (lf 1843401)) (node (lf 16712016057) (lf 999900283486847014) (lf 16712016057) (lf 16712016057))) (node (node (lf 11879456905) (lf 3489988632) (lf 11879456905) (lf 11879456905)) (node (lf 2089151) (lf 15435874356) (lf 2089151) (lf 2089151)) (node (lf 9371954918371161129118) (lf 882790198487318554) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277083)) (node (node (lf 121506840682637) (lf 774704902915325980) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503794375) (lf 14630469708) (lf 15503794375) (lf 15503794375)) (node (lf 128108608643271) (lf 999913475613114448) (lf 128108608643271) (lf 128108608643271)) (lf 3457357)) (node (node (lf 125905692565637) (lf 1026915279751708712) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 9371981940512506298464) (lf 16040730831) (lf 16040730831)) (node (lf 7315693613) (lf 6493974571253223391252) (lf 7315693613) (lf 7315693613)) (lf 3383707))) (node (node (node (lf 1663115) (lf 13422362635) (lf 1663115) (lf 1663115)) (node (lf 11215841098488869093392) (lf 9371927868729675431980) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510733439131) (lf 134702926594110) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089087) (lf 1044936280431722544) (lf 2089087) (lf 2089087))) (node (node (lf 46731190542357) (lf 426008) (lf 46731190542357) (lf 46731190542357)) (node (lf 141300197695665) (lf 8412670166292385923136) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101304993) (lf 765702105733611556) (lf 15101304993) (lf 15101304993)) (lf 3309863)) (node (node (lf 10805829787) (lf 1116978477548339228) (lf 10805829787) (lf 10805829787)) (node (lf 13490512009) (lf 1117021358502264908) (lf 13490512009) (lf 13490512009)) (node (lf 57731273498697) (lf 7453151215494289850380) (lf 57731273498697) (lf 57731273498697)) (lf 3490139)) (node (node (lf 26940786663461) (lf 116553870311464) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502259728) (lf 9372063008604333998182) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407411994799) (lf 936849887495585812) (lf 131407411994799) (lf 131407411994799)) (lf 119855827861528))))) (node (node (node (node (node (lf 286731) (lf 128649974185995) (lf 286731) (lf 286731)) (node (lf 1333122667527872550) (lf 136347495530536) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 114912791167120) (lf 16442785915) (lf 114912791167120) (lf 114912791167120)) (node (lf 1144045712696983758) (lf 8560181044298291658772) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 81000834017446539126980612) (lf 123151745384459) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 9371954890327439704108) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410684874907) (lf 1103509464806129726) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544365527102) (lf 936856486981271620) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 117108525670533) (lf 12885426200) (lf 117108525670533) (lf 117108525670533)) (node (lf 1153027619828400288) (lf 8634085138372831739968) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1859683) (lf 909817293809729572) (lf 1859683) (lf 1859683)) (lf 3244331)) (node (node (lf 12819095707) (lf 105563585773596) (lf 12819095707) (lf 12819095707)) (node (lf 13490495625) (lf 8265123246295321624660) (lf 13490495625) (lf 13490495625)) (node (lf 66527500738633) (lf 6272568601973985820684) (lf 66527500738633) (lf 66527500738633)) (lf 3342687))) (node (node (node (lf 1335443) (lf 94560953106443) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1117018059967332392) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 134705744773224) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007667) (lf 828753601639006240) (lf 1007667) (lf 1007667))) (node (node (lf 1187979) (lf 14630469643) (lf 1187979) (lf 1187979)) (node (lf 12752191654) (lf 13422362676) (lf 12752191654) (lf 12752191654)) (node (lf 15101305051) (lf 882782501905924108) (lf 15101305051) (lf 15101305051)) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 1117009263874179096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021443) (lf 9150539933640156676168) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930430971941) (lf 101166882029616) (lf 59930430971941) (lf 59930430971941)) (lf 3522869)) (node (node (lf 123705863938193) (lf 8412670146501176623132) (lf 123705863938193) (lf 123705863938193)) (node (lf 1053955576127045770) (lf 128657088397396) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355080077512) (lf 8560036924712169029644) (lf 136355080077512) (lf 136355080077512)) (lf 3391851))) (node (node (node (lf 11074117765) (lf 954857684640038923) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 11543150636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1827015) (lf 1103492969312894996) (lf 1827015) (lf 1827015)) (node (lf 8523817079) (lf 936849888569327652) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731789) (lf 16643981319) (lf 2214731789) (lf 2214731789)) (node (lf 11732696719620923834398) (lf 1053962166686400564) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025195727) (lf 1044916486538067988) (lf 123710025195727) (lf 123710025195727)) (lf 3211543)) (node (node (lf 10478164982626875817996) (lf 16643981336) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1026937276495052932) (lf 981901273039798348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 1044939576282251326) (lf 130307497435301) (lf 130307497435301)) (lf 3227975)) (node (node (lf 15235080355) (lf 126454307012636) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 9371981937213971415130) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 8560181039900245147660) (lf 131407411765419) (lf 131407411765419)) (lf 3539321))) (node (node (node (lf 900799099506311300) (lf 954868679756480523) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 8043735273822407524396) (lf 11879702695) (lf 11879702695)) (node (lf 16711852233) (lf 1103509463061299236) (lf 16711852233) (lf 16711852233)) (node (lf 1007725) (lf 8781587019075087368230) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 327704) (lf 1204243) (lf 1204243)) (node (lf 35738356162593) (lf 16643981364) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457348640) (lf 738678308946083872) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3473693)) (node (node (lf 990879889489035404) (lf 94568469331996) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729259987013) (lf 15033172044) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 5534689831825006821388) (lf 131407143526599) (lf 131407143526599)) (lf 3342673)) (node (node (lf 1026915284114751620) (lf 5100699688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 139653010145376) (lf 16040714439) (lf 16040714439)) (node (lf 130307833233580) (lf 8781370836397368541204) (lf 130307833233580) (lf 130307833233580)) (lf 9059893259)))) (node (node (node (node (lf 548899) (lf 136348502523928) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 1053958868151468072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 134700241846294) (lf 1728595) (lf 1728595)) (node (lf 1144045712428351662) (lf 8560036930209727168534) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 95118293049477) (lf 622603) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995960976) (lf 9371972904725949218860) (lf 105564995960976) (lf 105564995960976)) (node (lf 990912328639266970) (lf 1071967769841221706) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140754603065534) (lf 1071965575314260038) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 116558232961156) (lf 1026930672914726936) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033746499) (lf 125357211287616) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1071946880395362340) (lf 15504023779) (lf 15504023779)) (lf 3457325)) (node (node (lf 1318945) (lf 8633977032190565351452) (lf 1318945) (lf 1318945)) (node (lf 128107132035209) (lf 9150566961834990714964) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757368004680) (lf 7453178237092054122508) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490145))) (node (node (node (lf 1089541) (lf 5100601355) (lf 1089541) (lf 1089541)) (node (lf 11068262641749675245580) (lf 1144040757645852712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 102762974726246480931749908) (lf 666609718919331852) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007267) (lf 909828290536620064) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 1053965465221333003) (lf 1695889) (lf 1695889)) (node (lf 16711688377) (lf 123151745384500) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 1044912088491556876) (lf 15101304989) (lf 15101304989)) (lf 3449251)) (node (node (lf 10537361555) (lf 1026943867054456856) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 123158724870216) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 936845488643768368) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3350935)) (node (node (lf 1008894837821505680) (lf 9371900838335818137628) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388921925) (lf 139652204838996) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133265261609034) (lf 7453250294686092181516) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539307))) (node (node (node (lf 13221798021) (lf 11543085067) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 14967005335) (lf 1044916485665652756) (lf 14967005335) (lf 14967005335)) (node (lf 1693419988264583272) (lf 828755801064947750) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5436088337) (lf 1008892084880637976) (lf 5436088337) (lf 5436088337)) (node (lf 17114341567) (lf 1026943867054456884) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862863) (lf 792716006916489238) (lf 140202833862863) (lf 140202833862863)) (lf 3326231)) (node (node (lf 88521223397517) (lf 85767007567900) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027628456416746422278) (lf 1053958868151468108) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9003074083391570215076) (lf 999906878543347780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457353)) (node (node (lf 29140078370853) (lf 136349911810076) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731147) (lf 136354072559706) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458493610) (lf 8560199054298754662412) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391869))) (node (node (node (lf 106507) (lf 109960223096904) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 116559775957036) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 1103478677137915946) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105589) (lf 936849888971980842) (lf 2105589) (lf 2105589))) (node (node (lf 10403094675) (lf 981879282806915096) (lf 10403094675) (lf 10403094675)) (node (lf 106115691389105) (lf 109964048269376) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321437) (lf 855771899257929760) (lf 15101321437) (lf 15101321437)) (lf 3211553)) (node (node (lf 4228128799) (lf 85767007666204) (lf 4228128799) (lf 4228128799)) (node (lf 1477237857751474244) (lf 15301640268) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1071984270166999238) (lf 6124985642184786214924) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3473749)) (node (node (lf 88859811084653856798556166) (lf 139646432870440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412361) (lf 9371999957110039068772) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324271) (lf 8560027921910960783380) (lf 69826438324271) (lf 69826438324271)) (lf 9060024344)))) (node (node (node (node (lf 1204357) (lf 864776894657298443) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 14630469672) (lf 15772000427) (lf 15772000427)) (node (lf 14295916739) (lf 134701584023594) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 828753601236353050) (lf 958563) (lf 958563))) (node (node (lf 774704907479523466) (lf 1008922871206674443) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1387172460461703188) (lf 9371999926323713490988) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869901) (lf 1071984262918291560) (lf 6241869901) (lf 6241869901)) (node (lf 17249067233) (lf 1071984267011932264) (lf 17249067233) (lf 17249067233))) (node (node (lf 1252017190627065862) (lf 123151745384472) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 15235326147) (lf 128655746220096) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 891803994811842598) (lf 15772475619) (lf 15772475619)) (lf 3211569)) (node (node (lf 53330676293661) (lf 1008892084881031196) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 9150593983432754987092) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608659657) (lf 8781370831999322030092) (lf 128108608659657) (lf 128108608659657)) (lf 3391845))) (node (node (node (lf 2483200005) (lf 327687) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 17046683688) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 1103478675124649996) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 8560226086891635212320) (lf 2007157) (lf 2007157))) (node (node (lf 1302663) (lf 15301640199) (lf 1302663) (lf 1302663)) (node (lf 1556634) (lf 139646433067060) (lf 1556634) (lf 1556634)) (node (lf 69825498701915) (lf 792714907404861460) (lf 69825498701915) (lf 69825498701915)) (lf 3195149)) (node (node (lf 14698111123) (lf 1053967664244621336) (lf 14698111123) (lf 14698111123)) (node (lf 125908377182403) (lf 125357748158536) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425541) (lf 108864000294982) (lf 128108474425541) (lf 128108474425541)) (lf 3506497)) (node (node (lf 1335331) (lf 9150566931048665137180) (lf 1335331) (lf 1335331)) (node (lf 51132727140421) (lf 123159932829786) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176132714901618730) (lf 828759097855049740) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3482023))) (node (node (node (lf 319495) (lf 116553870114827) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 954857684640301100) (lf 7449485359) (lf 7449485359)) (node (lf 1843413) (lf 936836691678330912) (lf 1843413) (lf 1843413)) (node (lf 17249018089) (lf 891813892429758502) (lf 17249018089) (lf 17249018089))) (node (node (lf 11879456909) (lf 1116978477548142616) (lf 11879456909) (lf 11879456909)) (node (lf 140200686117023) (lf 15301640244) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070879) (lf 936831194992607254) (lf 14967070879) (lf 14967070879)) (lf 3522841)) (node (node (lf 121506572230797) (lf 10469310492) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106338197510) (lf 1008926169741606988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 1071965572093034566) (lf 61029942616103) (lf 61029942616103)) (lf 3244363)) (node (node (lf 55528894275589) (lf 94563100622888) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027448523) (lf 125359358771296) (lf 14027448523) (lf 14027448523)) (node (lf 7315742797) (lf 7305586274501646270484) (lf 7315742797) (lf 7315742797)) (lf 3506557))) (node (node (node (lf 1155211) (lf 1026930675263766600) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 8634058105779951190060) (lf 16040583343) (lf 16040583343)) (node (lf 104576584816600607743361050) (lf 1103490772168654896) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007261) (lf 882806693846089776) (lf 2007261) (lf 2007261))) (node (node (lf 945840594210685075) (lf 1116987273641295896) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 141300197744817) (lf 12885524544) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025113761) (lf 999887087334047776) (lf 123710025113761) (lf 123710025113761)) (lf 3211559)) (node (node (lf 4228112407) (lf 1026906483658752028) (lf 4228112407) (lf 4228112407)) (node (lf 14027399367) (lf 1117019159478976588) (lf 14027399367) (lf 14027399367)) (node (lf 1071983720075411622) (lf 7010429357724455305228) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391835)) (node (node (lf 15503515811) (lf 12885426216) (lf 15503515811) (lf 15503515811)) (node (lf 101553310987325458780586000) (lf 9371999958209550696550) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503584176538181550126) (lf 828755799856988180) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 5100470283)))) (node (node (node (node (lf 1335431) (lf 1008892084880637959) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 15033172008) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 134703328854084) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 909828290133966874) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 14227767307) (lf 647179) (lf 647179)) (node (lf 12819308695) (lf 981890277923356724) (lf 12819308695) (lf 12819308695)) (node (lf 6510321693) (lf 747674513084563468) (lf 6510321693) (lf 6510321693)) (node (lf 17248821441) (lf 8781695128555888640080) (lf 17248821441) (lf 17248821441))) (node (node (lf 153933775577110) (lf 139646433067032) (lf 153933775577110) (lf 153933775577110)) (node (lf 14161633475) (lf 1026930672914759752) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 1071947979906990118) (lf 15772442787) (lf 15772442787)) (lf 3391797)) (node (node (lf 106113677910173) (lf 1116978477548535836) (lf 106113677910173) (lf 106113677910173)) (node (lf 129206509461699) (lf 9150611997831264501844) (lf 129206509461699) (lf 129206509461699)) (node (lf 136355080093924) (lf 6272640659568023879692) (lf 136355080093924) (lf 136355080093924)) (lf 3539301))) (node (node (node (lf 10000343173) (lf 139646432772107) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 981879282806980652) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002017000365523092) (lf 720657312494387220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958517) (lf 8191120070829955956772) (lf 958517) (lf 958517))) (node (node (lf 1695903) (lf 15436177510) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 1053958868151468084) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 891794099207192596) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244303)) (node (node (lf 18143888236557) (lf 15435874328) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276696404162) (lf 128656283091016) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 125909316706469) (lf 127555697967208) (lf 125909316706469) (lf 125909316706469)) (lf 3195205)) (node (node (lf 11208532131) (lf 9150593952646429409308) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 8634103167064992415834) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900334251) (lf 909828289194442764) (lf 130307900334251) (lf 130307900334251)) (lf 3424633))) (node (node (node (lf 1368199) (lf 425995) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 1053936877918847020) (lf 4228243495) (lf 4228243495)) (node (lf 2040033) (lf 134702523777060) (lf 2040033) (lf 2040033)) (node (lf 1153058410180968632) (lf 1044936279760633894) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14026940553) (lf 105557411561496) (lf 14026940553) (lf 14026940553)) (node (lf 17114325167) (lf 1117019159478976564) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 891797397742075930) (lf 1843297) (lf 1843297)) (lf 3326235)) (node (node (lf 720662262378037388) (lf 7822194192156302082076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503777987) (lf 1117012562409111628) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643239) (lf 1044949471886901328) (lf 128108608643239) (lf 128108608643239)) (lf 3490125)) (node (node (lf 94569074278532) (lf 1053936877918584872) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 128657893703776) (lf 13893198023) (lf 13893198023)) (node (lf 7315497005) (lf 828750302298767380) (lf 7315497005) (lf 7315497005)) (lf 3408255))) (node (node (node (lf 1155085) (lf 13422911560) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 8412724198492798189612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510733373595) (lf 134703463465030) (lf 121510733373595) (lf 121510733373595)) (node (lf 69826438225983) (lf 1071957878195994672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46732801155093) (lf 136347495333912) (lf 46732801155093) (lf 46732801155093)) (node (lf 141300197695649) (lf 116561118134336) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821457) (lf 792723703497883684) (lf 17248821457) (lf 17248821457)) (lf 3326247)) (node (node (lf 10805829783) (lf 1144000075715215388) (lf 10805829783) (lf 10805829783)) (node (lf 128106595147913) (lf 1144042956669141068) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273498665) (lf 7674512144379207122956) (lf 57731273498665) (lf 57731273498665)) (lf 3539291)) (node (node (lf 57727112241189) (lf 123151745384488) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085573321) (lf 136355146301546) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 1044936278552674324) (lf 140203773485263) (lf 140203773485263)) (lf 119852807421963))))) (node (node (node (node (node (lf 548875) (lf 1105944) (lf 548875) (lf 548875)) (node (lf 1333122667527872548) (lf 981901273039798312) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 123159329751184) (lf 134705744666728) (lf 123159329751184) (lf 123159329751184)) (node (lf 1144045712696983726) (lf 7674755343157132083220) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 81000834017453136398098442) (lf 125353386082380) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105564995961004) (lf 8634103141776224976940) (lf 105564995961004) (lf 105564995961004)) (node (lf 999920078253867210) (lf 1103509465208782916) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 141304358756543) (lf 1044942878038360132) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 85771907383428) (lf 1144019866924613656) (lf 85771907383428) (lf 85771907383428)) (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 936838891574001700) (lf 6913040483) (lf 6913040483)) (lf 3375405)) (node (node (lf 14966579355) (lf 9371810766343270563868) (lf 14966579355) (lf 14966579355)) (node (lf 128106595131529) (lf 8412697198885266473044) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738601) (lf 7453160222693544607756) (lf 66527500738601) (lf 66527500738601)) (lf 3375457))) (node (node (node (lf 1597587) (lf 9060122664) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 1144039658134208552) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308438262509879364) (lf 134706147426414) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 811091) (lf 828755800662294560) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 14630871130) (lf 1187975) (lf 1187975)) (node (lf 12752191638) (lf 1144024264971190324) (lf 12752191638) (lf 12752191638)) (node (lf 14832853205) (lf 891789701160681484) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 10404368998033136959498) (lf 1144030862041055256) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734412161093) (lf 119860189937736) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 882802293115224112) (lf 57731139018789) (lf 57731139018789)) (lf 3162431)) (node (node (lf 123708011454621) (lf 8634031075386093895708) (lf 123708011454621) (lf 123708011454621)) (node (lf 1053962173398212746) (lf 9150639019429028773972) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1925227) (lf 8781397853597086302220) (lf 1925227) (lf 1925227)) (lf 3441003))) (node (node (node (lf 13221601413) (lf 981879282806915083) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 1116987273641361452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1826967) (lf 1103496267847827476) (lf 1826967) (lf 1826967)) (node (lf 8121147495) (lf 1044936279626416164) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 16643981323) (lf 3288473613) (lf 3288473613)) (node (lf 1581247) (lf 14630469684) (lf 1581247) (lf 1581247)) (node (lf 140202833862875) (lf 1071938084302340116) (lf 140202833862875) (lf 140202833862875)) (lf 3227927)) (node (node (lf 10478164980977407000588) (lf 17046683672) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276696404100) (lf 1008922871206674508) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9003074085041039229124) (lf 891820487486259268) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260743)) (node (node (lf 15235113123) (lf 128653330300956) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 128657491050586) (lf 7449747535) (lf 7449747535)) (node (lf 129207851638955) (lf 8781541968785162420236) (lf 129207851638955) (lf 129207851638955)) (lf 3187075))) (node (node (node (lf 109960357789828) (lf 981890277923356683) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819243183) (lf 8412670155297269645356) (lf 12819243183) (lf 12819243183)) (node (lf 16711950537) (lf 1103478676869480486) (lf 16711950537) (lf 16711950537)) (node (lf 1007709) (lf 828759099868315690) (lf 1007709) (lf 1007709))) (node (node (lf 1543675923) (lf 94561490010136) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028272) (lf 17046683700) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600452128) (lf 747685508200841248) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490077)) (node (node (lf 1302559) (lf 9150359765465805717532) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 1117015860944044108) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 5682263784414951669772) (lf 131407143526567) (lf 131407143526567)) (lf 3375445)) (node (node (lf 125355869642884) (lf 123151745187880) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 126459138850916) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 6272631656766815633428) (lf 1957999) (lf 1957999)) (lf 85770966892555)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 14227767336) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 134700912934944) (lf 6107603027) (lf 6107603027)) (node (lf 9372022478413690945710) (lf 936849887629803542) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6346382602072256233604) (lf 139646433067015) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995944592) (lf 126455380754476) (lf 105564995944592) (lf 105564995944592)) (node (lf 1810525) (lf 1103509466014089296) (lf 1810525) (lf 1810525)) (node (lf 140754602934462) (lf 936859785516154954) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 116558702747780) (lf 1053952271081603096) (lf 116558702747780) (lf 116558702747780)) (node (lf 13356277955) (lf 9150611986836148224064) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 792724803009511462) (lf 15772459235) (lf 15772459235)) (lf 3506477)) (node (node (lf 53330676293663) (lf 109961632350236) (lf 53330676293663) (lf 53330676293663)) (node (lf 15638012041) (lf 9371927890719907987540) (lf 15638012041) (lf 15638012041)) (node (lf 13282128667113555558440) (lf 6272613637970259607564) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 116557292929064) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 15704342568) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308438262509764628) (lf 1103472078054785036) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007251) (lf 936849888300892192) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 15033491552) (lf 1302667) (lf 1302667)) (node (lf 16644571321) (lf 125351037075508) (lf 16644571321) (lf 16644571321)) (node (lf 14832803997) (lf 675621317093015572) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 120407060603027) (lf 1053965465221333016) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021381) (lf 9371954905720602493000) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678058756990325784612) (lf 1044931879700856880) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375425)) (node (node (lf 1008911880453079196) (lf 8265123215508996046876) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388921869) (lf 9372062998708729348180) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609002) (lf 7674611223571009454092) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 105557411659787) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719403) (lf 900814488574951468) (lf 3288719403) (lf 3288719403)) (node (lf 14161600663) (lf 1103512760522489876) (lf 14161600663) (lf 14161600663)) (node (lf 1693419988264583272) (lf 828759099599880230) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5436219409) (lf 1026906483658555416) (lf 5436219409) (lf 5436219409)) (node (lf 12953575583) (lf 15033172020) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862815) (lf 101165137199126) (lf 140202833862815) (lf 140202833862815)) (lf 3408153)) (node (node (lf 121506840682651) (lf 954848888546983964) (lf 121506840682651) (lf 121506840682651)) (node (lf 98531217785703672605851654) (lf 14227767372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 1044942874817134660) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490121)) (node (node (lf 55528357437477) (lf 139648446742556) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 139652607492186) (lf 6375989319) (lf 6375989319)) (node (lf 1062978719843958954) (lf 8781559983183671934988) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3416479))) (node (node (node (lf 221195) (lf 109960491532360) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 9371900847131911159852) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961290) (lf 1103509463463952426) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105581) (lf 999900283755282474) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 1008900880973791256) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389089) (lf 954868679756578880) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321425) (lf 882793497022201888) (lf 15101321425) (lf 15101321425)) (lf 3244321)) (node (node (lf 6375612447) (lf 954848888547082268) (lf 6375612447) (lf 6375612447)) (node (lf 114912455614661) (lf 1117018059967332428) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071984270166999206) (lf 6272559594774731063308) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490133)) (node (node (lf 10847144907794660253702) (lf 105558217064488) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 53331750395977) (lf 136354743648356) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 828753600833699860) (lf 69826438291535) (lf 69826438291535)) (lf 2684551179)))) (node (node (node (node (lf 1335429) (lf 85767007469579) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 1117012562409111592) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 134701986676784) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 7453232287984164061210) (lf 958547) (lf 958547))) (node (node (lf 774704907278172292) (lf 1026937272333533268) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11363716796102272647188) (lf 136350985551916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869853) (lf 666609719791747084) (lf 6241869853) (lf 6241869853)) (node (lf 17249067201) (lf 8560226107782356140102) (lf 17249067201) (lf 17249067201))) (node (node (lf 1237139) (lf 125351037075480) (lf 1237139) (lf 1237139)) (node (lf 13624729795) (lf 136352327729216) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 936839991085629478) (lf 15504007363) (lf 15504007363)) (lf 3244337)) (node (node (lf 53330676293657) (lf 1026906483658948636) (lf 53330676293657) (lf 53330676293657)) (node (lf 99739700883462732043010058) (lf 9371954912317672259668) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 6272631652368769122316) (lf 136904835915977) (lf 136904835915977)) (lf 3424613))) (node (node (node (lf 4630683653) (lf 327691) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 1144050653250650152) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832804037) (lf 792710508485935116) (lf 14832804037) (lf 14832804037)) (node (lf 991349) (lf 828753601907441700) (lf 991349) (lf 991349))) (node (node (lf 1433735) (lf 15301640203) (lf 1433735) (lf 1433735)) (node (lf 12752076954) (lf 981901273039798324) (lf 12752076954) (lf 12752076954)) (node (lf 69825498701855) (lf 101165002981396) (lf 69825498701855) (lf 69825498701855)) (lf 3244301)) (node (node (lf 8043492070650799079562) (lf 15301640216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 9150611991234194735176) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425509) (lf 111063023550538) (lf 128108474425509) (lf 128108474425509)) (lf 3522881)) (node (node (lf 2617548835) (lf 8412724189696705167388) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 9150593986731289870426) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245347) (lf 7453277316283856453644) (lf 131407546245347) (lf 131407546245347)) (lf 3252619))) (node (node (node (lf 581639) (lf 119852807651339) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 981879282807177260) (lf 3154468903) (lf 3154468903)) (node (lf 1745097) (lf 1103509462792863776) (lf 1745097) (lf 1745097)) (node (lf 141303956185273) (lf 909828290939273254) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940557) (lf 1144000075715018776) (lf 14026940557) (lf 14026940557)) (node (lf 1564847) (lf 1117018059967332404) (lf 1564847) (lf 1564847)) (node (lf 17114587343) (lf 1044917586049695766) (lf 17114587343) (lf 17114587343)) (lf 3162395)) (node (node (lf 88521223348365) (lf 1116978477548240924) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893181639) (lf 1026940568519524428) (lf 13893181639) (lf 13893181639)) (node (lf 57731273252903) (lf 936859782294929482) (lf 57731273252903) (lf 57731273252903)) (lf 3342667)) (node (node (lf 88255274378863047984037892) (lf 954857684640038952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027448519) (lf 9150612004428334268512) (lf 14027448519) (lf 14027448519)) (node (lf 7315742765) (lf 828747003763834900) (lf 7315742765) (lf 7315742765)) (lf 3539325))) (node (node (node (lf 1269899) (lf 13422362631) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 119858310889516) (lf 1450033) (lf 1450033)) (node (lf 104576584825607806998102042) (lf 1103496269726875696) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1941725) (lf 909828291610361904) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 125351036878872) (lf 1220629) (lf 1220629)) (node (lf 141300197744801) (lf 1116998268757835840) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490593) (lf 1044923083607834656) (lf 141302345490593) (lf 141302345490593)) (lf 3227943)) (node (node (lf 6375596055) (lf 1053928081825628188) (lf 6375596055) (lf 6375596055)) (node (lf 128107132035271) (lf 1144040757645852748) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 7231790286609372577804) (lf 1908841) (lf 1908841)) (lf 3440987)) (node (node (lf 15503581351) (lf 1008916274136809512) (lf 15503581351) (lf 15503581351)) (node (lf 12396576851988690042896) (lf 136354877866086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140203773485287) (lf 882806691967041556) (lf 140203773485287) (lf 140203773485287)) (lf 116557292929048)))) (node (node (node (node (lf 1597575) (lf 1008892084880637963) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 1035953265466703912) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 134703463071814) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 7674701303260138422298) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 1144030862041055243) (lf 647199) (lf 647199)) (node (lf 12416508055) (lf 1026926274868150324) (lf 12416508055) (lf 12416508055)) (node (lf 6241820749) (lf 765688911594078220) (lf 6241820749) (lf 6241820749)) (lf 1157564758855778496)) (node (node (lf 153933775577108) (lf 1026937269984591896) (lf 153933775577108) (lf 153933775577108)) (node (lf 15235375299) (lf 13422395464) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 101166479376426) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424565)) (node (node (lf 123705863954589) (lf 1144000075715411996) (lf 123705863954589) (lf 123705863954589)) (node (lf 129207314800843) (lf 8634112170965712289876) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108541542600) (lf 828753600296828940) (lf 128108541542600) (lf 128108541542600)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 94561490010123) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 1008900880973856812) (lf 130303739125901) (lf 130303739125901)) (node (lf 1827027) (lf 1103472078591655956) (lf 1827027) (lf 1827027)) (node (lf 2040053) (lf 8560054952304818077732) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 1117019160485757030) (lf 1695919) (lf 1695919)) (node (lf 69823350956063) (lf 14227767348) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357932668928030) (lf 909808497716707348) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260687)) (node (node (lf 15944730714125) (lf 1144040757645852696) (lf 15944730714125) (lf 15944730714125)) (node (lf 954873085387358340) (lf 9150639012831959007304) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130307766132933) (lf 130854232850542) (lf 130307766132933) (lf 130307766132933)) (lf 3227973)) (node (node (lf 11476967587) (lf 9371954881531346681884) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 125358956118106) (lf 1695823) (lf 1695823)) (node (lf 130307900137643) (lf 936849886958714892) (lf 130307900137643) (lf 130307900137643)) (lf 3449251))) (node (node (node (lf 1630343) (lf 1138740) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 11543347244) (lf 7449468967) (lf 7449468967)) (node (lf 2040009) (lf 1103489671851704356) (lf 2040009) (lf 2040009)) (node (lf 1040507) (lf 1071957877524906022) (lf 1040507) (lf 1040507))) (node (node (lf 11879587985) (lf 123151745089560) (lf 11879587985) (lf 11879587985)) (node (lf 17114325151) (lf 15704342580) (lf 17114325151) (lf 17114325151)) (node (lf 53332689952801) (lf 909811796251590682) (lf 53332689952801) (lf 53332689952801)) (lf 3375389)) (node (node (lf 990879889489084564) (lf 8043555121041219354652) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486430125394151096454) (lf 1144034160575987788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 1071971069651173456) (lf 131407277777095) (lf 131407277777095)) (lf 3178833)) (node (node (lf 125355869642914) (lf 11543085096) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 9150639026026098540640) (lf 14966972619) (lf 14966972619)) (node (lf 15906726117) (lf 7453205263087864905748) (lf 15906726117) (lf 15906726117)) (lf 3441023))) (node (node (node (lf 42334217805837) (lf 116557292929100) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681310224) (lf 8634085127377715462188) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245066955) (lf 134705074077790) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902529118) (lf 8560226095687728234544) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46732801187861) (lf 139646432870424) (lf 46732801187861) (lf 46732801187861)) (node (lf 1153027620231119024) (lf 8412697187890150195264) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101206689) (lf 101166076723236) (lf 15101206689) (lf 15101206689)) (lf 3424553)) (node (node (lf 12819112095) (lf 864776895462899740) (lf 12819112095) (lf 12819112095)) (node (lf 14027399365) (lf 16643981388) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755017) (lf 8191020978444014092300) (lf 66527500755017) (lf 66527500755017)) (lf 3162463)) (node (node (lf 57727649128487) (lf 125351037075496) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085524113) (lf 139653681234026) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773485231) (lf 7453367392674450538516) (lf 140203773485231) (lf 140203773485231)) (lf 123154362794008))))) (node (node (node (node (node (lf 286739) (lf 196619) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1008922871206674472) (lf 1400875) (lf 1400875)) (node (lf 1008921229322158224) (lf 134699570757644) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1076488969238724782) (lf 8560226080294565445652) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86321394720901) (lf 125351037075467) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318457409680) (lf 125355869110316) (lf 97318457409680) (lf 97318457409680)) (node (lf 999920078253867162) (lf 1103509465343000646) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140203773386943) (lf 936857586492899398) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 954848892909928580) (lf 109956263641112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 9371954901322555981888) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 999889286357303332) (lf 7181475939) (lf 7181475939)) (lf 3391789)) (node (node (lf 12819095703) (lf 900805692481929244) (lf 12819095703) (lf 12819095703)) (node (lf 15638077641) (lf 8634058127770183745620) (lf 15638077641) (lf 15638077641)) (node (lf 57731139051561) (lf 6272586616372495335436) (lf 57731139051561) (lf 57731139051561)) (lf 3408225))) (node (node (node (lf 1597603) (lf 3489988619) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 1053968763756265512) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308438262509879316) (lf 666609718516678668) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 811059) (lf 7453250305681208459296) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 1144034160575987723) (lf 1302673) (lf 1302673)) (node (lf 12349390998) (lf 116553870311476) (lf 12349390998) (lf 12349390998)) (node (lf 14832853149) (lf 909804099670196236) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 10671595675) (lf 1053962166686400536) (lf 10671595675) (lf 10671595675)) (node (lf 55530505183301) (lf 9371927884122838220872) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162274341) (lf 891809492369981488) (lf 59930162274341) (lf 59930162274341)) (lf 3277119)) (node (node (lf 123708011454609) (lf 116558702215196) (lf 123708011454609) (lf 123708011454609)) (node (lf 1053962173196812426) (lf 9371999948313946046548) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 61030211084331) (lf 828755799320117260) (lf 61030211084331) (lf 61030211084331)) (lf 3457387))) (node (node (node (lf 11074183301) (lf 1008900883591462956) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 1144008871808237612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1630359) (lf 1103503964429336596) (lf 1630359) (lf 1630359)) (node (lf 8523800679) (lf 8560172045895129923620) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957261) (lf 17046683659) (lf 5435957261) (lf 5435957261)) (node (lf 12953575599) (lf 1117012562409111604) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195679) (lf 738672811387944982) (lf 123710025195679) (lf 123710025195679)) (lf 3277079)) (node (node (lf 10478164982626875768844) (lf 1144050653250650136) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630279) (lf 1026937269984591948) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 909834885995774020) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293511)) (node (node (lf 1017906985415508131) (lf 9150638988642703196188) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 5302214727) (lf 9150639022727563657306) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458690250) (lf 7674755338759085572108) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3219847))) (node (node (node (lf 109960827576454) (lf 12885426187) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040468655) (lf 8486457131592242069548) (lf 16040468655) (lf 16040468655)) (node (lf 136354475966664) (lf 134702523793446) (lf 136354475966664) (lf 136354475966664)) (node (lf 893021) (lf 8560081977201117233194) (lf 893021) (lf 893021))) (node (node (lf 1812111379) (lf 864785690750451736) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028256) (lf 1144050653250650164) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457250336) (lf 792721504474628128) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522845)) (node (node (lf 2214846491) (lf 9371720694350722990108) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874309) (lf 1144037459110920268) (lf 57729796874309) (lf 57729796874309)) (node (lf 127008828350631) (lf 5903624713299868942348) (lf 127008828350631) (lf 127008828350631)) (lf 3391829)) (node (node (lf 1368103) (lf 426024) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 128658162139236) (lf 1712209) (lf 1712209)) (node (lf 69826438324327) (lf 6493992585651732906004) (lf 69826438324327) (lf 69826438324327)) (lf 123154362793995)))) (node (node (node (node (lf 1106053) (lf 774704900767711243) (lf 1106053) (lf 1106053)) (node (lf 11611234467) (lf 1117009263874179112) (lf 11611234467) (lf 11611234467)) (node (lf 1745107) (lf 134701181370404) (lf 1745107) (lf 1745107)) (node (lf 974965) (lf 828750302701420570) (lf 974965) (lf 974965))) (node (node (lf 702640716170477700) (lf 139646433067019) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3557187603) (lf 128654404042796) (lf 3557187603) (lf 3557187603)) (node (lf 6510321755) (lf 1103509466953613406) (lf 6510321755) (lf 6510321755)) (node (lf 140203706269886) (lf 999913478834339920) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1237015) (lf 13422362648) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 9371972915721065496640) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 101166210940966) (lf 15369789635) (lf 15369789635)) (lf 3522861)) (node (node (lf 35736342732825) (lf 954848888547278876) (lf 35736342732825) (lf 35736342732825)) (node (lf 8560226109437932765320) (lf 8412724220483030745172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757367775272) (lf 828750301761896460) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539297))) (node (node (node (lf 2483134469) (lf 123151745089547) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 1117021358502264872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916741) (lf 1103475376589717516) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 1044936279357980704) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 15033171979) (lf 1433739) (lf 1433739)) (node (lf 12819194011) (lf 622644) (lf 12819194011) (lf 12819194011)) (node (lf 1008927827197329564) (lf 720657313366802452) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3383707)) (node (node (lf 14698127515) (lf 15033171992) (lf 14698127515) (lf 14698127515)) (node (lf 97926681079912863791333380) (lf 8486529204579442917448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 1071953477465129008) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408193)) (node (node (lf 1008911880453079184) (lf 8634058096983858167836) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 51132458688581) (lf 8412724223781565628506) (lf 51132458688581) (lf 51132458688581)) (node (lf 109412288176133265261412394) (lf 8191120057635816423436) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3309935))) (node (node (node (lf 1105927) (lf 109960223064116) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 109962706092076) (lf 3288719399) (lf 3288719399)) (node (lf 14966907031) (lf 1103509462121775126) (lf 14966907031) (lf 14966907031)) (node (lf 206716307161204) (lf 855785095410728998) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9731940489) (lf 1053928081825431576) (lf 9731940489) (lf 9731940489)) (node (lf 17114341567) (lf 1144037459110920244) (lf 17114341567) (lf 17114341567)) (node (lf 14967070927) (lf 882787999464062998) (lf 14967070927) (lf 14967070927)) (lf 3424537)) (node (node (lf 86322065875085) (lf 1008892084880736284) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736542807803314182) (lf 1117009263874179148) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 936857583271673926) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 55528894308389) (lf 9372062967922403770396) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731143) (lf 9372063002007264231514) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 8560226075896518934540) (lf 1941613) (lf 1941613)) (lf 3441021))) (node (node (node (lf 352267) (lf 954873081225707592) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 8265123224305089069100) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357961242) (lf 134702523875376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105565) (lf 7674755355251759988778) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 1026915279751708696) (lf 10403111059) (lf 10403111059)) (node (lf 141300197744825) (lf 1026926274868248640) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821471) (lf 891800696276959264) (lf 17248821471) (lf 17248821471)) (lf 3178789)) (node (node (lf 4228112411) (lf 981870486713958428) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147973) (lf 1144039658134208588) (lf 128106595147973) (lf 128106595147973)) (node (lf 1044962122311188646) (lf 6493920523659648335884) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3539285)) (node (node (lf 10847144907794593103878) (lf 1008911876090232872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388905489) (lf 139653278580836) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438291503) (lf 8560036929110215540756) (lf 69826438291503) (lf 69826438291503)) (lf 109960223064088)))) (node (node (node (node (lf 1597573) (lf 954848888546885643) (lf 1597573) (lf 1597573)) (node (lf 15771984035) (lf 1026943867054456872) (lf 15771984035) (lf 15771984035)) (node (lf 1794259) (lf 16443179144) (lf 1794259) (lf 1794259)) (node (lf 1007735) (lf 7453250302382673575962) (lf 1007735) (lf 1007735))) (node (node (lf 253969) (lf 1026937269984591883) (lf 253969) (lf 253969)) (node (lf 1387172460461588500) (lf 139649520484396) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321749) (lf 720652915320291340) (lf 6510321749) (lf 6510321749)) (node (lf 17249018081) (lf 8781587036667273412678) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302679) (lf 128649974611992) (lf 1302679) (lf 1302679)) (node (lf 14161600707) (lf 139650862661696) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 999890385868931110) (lf 15504007331) (lf 15504007331)) (lf 3309873)) (node (node (lf 87046200935750735069642768) (lf 1053928081825824796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291179273090748661770) (lf 8634103163766457532500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899593) (lf 828752500785184780) (lf 136904835899593) (lf 136904835899593)) (lf 3457381))) (node (node (node (lf 4630814725) (lf 1138728) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 94563100688428) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832803989) (lf 909804098797781004) (lf 14832803989) (lf 14832803989)) (node (lf 958565) (lf 828755800930730020) (lf 958565) (lf 958565))) (node (node (lf 1695879) (lf 1144039658134208523) (lf 1695879) (lf 1695879)) (node (lf 1392794) (lf 1026937269984591924) (lf 1392794) (lf 1392794)) (node (lf 69825364451407) (lf 855765302188163092) (lf 69825364451407) (lf 69825364451407)) (lf 3326221)) (node (node (lf 1286173) (lf 1117018059967332376) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 126457259802696) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307497681093) (lf 114361558433872) (lf 130307497681093) (lf 130307497681093)) (lf 3547567)) (node (node (lf 2885984291) (lf 8634085118581622439964) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114947140) (lf 9371954915616207143002) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407546245291) (lf 8560081960708442816524) (lf 131407546245291) (lf 131407546245291)) (lf 3375481))) (node (node (node (lf 1122439) (lf 125351036878859) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 1008900880974053420) (lf 4228243499) (lf 4228243499)) (node (lf 2040021) (lf 1103475378200330276) (lf 2040021) (lf 2040021)) (node (lf 17249018041) (lf 936849888703545382) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805715081) (lf 94560953106456) (lf 10805715081) (lf 10805715081)) (node (lf 1564831) (lf 1144039658134208564) (lf 1564831) (lf 1564831)) (node (lf 17114587295) (lf 101165405634586) (lf 17114587295) (lf 17114587295)) (lf 3244315)) (node (node (lf 121506840682645) (lf 7379472334386467536924) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007486189767) (lf 1053962166686400588) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 1044946173352017994) (lf 61029808136231) (lf 61029808136231)) (lf 3391821)) (node (node (lf 125905692565667) (lf 1008900880973791272) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 126458870415456) (lf 14966989007) (lf 14966989007)) (node (lf 7315693645) (lf 6272613642368306118676) (lf 7315693645) (lf 7315693645)) (lf 3359103))) (node (node (node (lf 1400971) (lf 13422878792) (lf 1400971) (lf 1400971)) (node (lf 35737416605737) (lf 9150566939844758159404) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610379350171) (lf 1103509463866605616) (lf 122610379350171) (lf 122610379350171)) (node (lf 140753864851676) (lf 936849889374634032) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 29139004497941) (lf 128649974415384) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288670369) (lf 1144019866924712000) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305041) (lf 747687707224096804) (lf 15101305041) (lf 15101305041)) (lf 3260711)) (node (node (lf 6375858207) (lf 10469408796) (lf 6375858207) (lf 6375858207)) (node (lf 114912455614601) (lf 15704342604) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 7305577262904345001996) (lf 66527500755045) (lf 66527500755045)) (lf 3473755)) (node (node (lf 1035923583015338118) (lf 13422362664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502292496) (lf 139653412798566) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407411994831) (lf 891813891221798932) (lf 131407411994831) (lf 131407411994831)) (lf 116553869885451)))) (node (node (node (node (lf 1204363) (lf 1026906483658555403) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 1053967664244621352) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 134704134160464) (lf 14698569875) (lf 14698569875)) (node (lf 1007715) (lf 7674755346455666966554) (lf 1007715) (lf 1007715))) (node (node (lf 647215) (lf 1008926169741606923) (lf 647215) (lf 647215)) (node (lf 12819161239) (lf 12885426228) (lf 12819161239) (lf 12819161239)) (node (lf 6241820701) (lf 792710509358350348) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 1269787) (lf 1053958868151468056) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1117002666804346952) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 882798994580340778) (lf 1876069) (lf 1876069)) (lf 3473717)) (node (node (lf 123708011454623) (lf 8043735265026314502172) (lf 123708011454623) (lf 123708011454623)) (node (lf 129207314768067) (lf 126458065109076) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117020816129425608) (lf 7305658327697637818380) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342697))) (node (node (node (lf 13221568645) (lf 94567060308012) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 1026915279751774252) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728711) (lf 134702523645972) (lf 1728711) (lf 1728711)) (node (lf 2007269) (lf 828759099465662500) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581133446) (lf 15704342539) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1432179870104141854) (lf 1117009263874179124) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 12913288357382577569822) (lf 936830095480979476) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3293455)) (node (node (lf 18143888187405) (lf 15704342552) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 136352864600136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132901) (lf 891817188951375934) (lf 130307766132901) (lf 130307766132901)) (lf 3162439)) (node (node (lf 15235063971) (lf 8634103132980131954716) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 9371972930014716657754) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 7453340366678639755276) (lf 131407411962059) (lf 131407411962059)) (lf 3473785))) (node (node (node (lf 79174032212100) (lf 139646432870411) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 1116987273641558060) (lf 7449600047) (lf 7449600047)) (node (lf 15101239497) (lf 909817292937314340) (lf 15101239497) (lf 15101239497)) (node (lf 1007723) (lf 7674737338654227218470) (lf 1007723) (lf 1007723))) (node (node (lf 14027071633) (lf 125351036780568) (lf 14027071633) (lf 14027071633)) (node (lf 17114325151) (lf 1117021358502264884) (lf 17114325151) (lf 17114325151)) (node (lf 53332555735073) (lf 936833394015862810) (lf 53332555735073) (lf 53332555735073)) (lf 3391773)) (node (node (lf 990879889489084556) (lf 8264916049926136627228) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1646665) (lf 1026943867054456908) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 1044957168468295774) (lf 131407277777063) (lf 131407277777063)) (lf 3211601)) (node (node (lf 1026915284114751620) (lf 1116987273641295912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 9371999954911015813216) (lf 16040714443) (lf 16040714443)) (node (lf 15906726061) (lf 7674566191972782178324) (lf 15906726061) (lf 15906726061)) (lf 3506559))) (node (node (node (lf 80999653353768227677749252) (lf 116553870311435) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751783085) (lf 123156845821996) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066907) (lf 134705745166440) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529086) (lf 909831590682116158) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 46732801122309) (lf 981890277923356696) (lf 46732801122309) (lf 46732801122309)) (node (lf 1153027620231119008) (lf 8634058116775067467840) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17248821409) (lf 882795696045457444) (lf 17248821409) (lf 17248821409)) (lf 3457321)) (node (node (lf 14966595743) (lf 7822284264148849655836) (lf 14966595743) (lf 14966595743)) (node (lf 114912455598217) (lf 17046683724) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500754985) (lf 8559955859918876213260) (lf 66527500754985) (lf 66527500754985)) (lf 3277151)) (node (node (lf 57727649128485) (lf 128649974612008) (lf 57727649128485) (lf 57727649128485)) (node (lf 123159329751240) (lf 9372063010803357253738) (lf 123159329751240) (lf 123159329751240)) (node (lf 140203773452495) (lf 7674728321559367811092) (lf 140203773452495) (lf 140203773452495)) (lf 123151744958475))))))
set_option maxRecDepth 524288 in
private def p31579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b963c686e48f4f1ecc3d347598f661d623a5c7b30e951e5e3d987968f431f643d0472b8e561ec23cfc72b0f3d1e0e39587828ec71cac3b147818f021eba3cec7810f391dfe3d6877e8d3f1f1c34f473b8f8e1cea334c7d50cd11f463e986688f971f2c33447cf8fa219a2350c7cf0cd10036350800c8d3f1a7c0064f2d80a63cb2090c16702413bfe03b8efe9dfb01dc77e43a180f20e8204ac0730129024603980908a8f18fc2a343a380f20e8a1d3c079074d07de02d81f6843301dc10c435d80ba0d72033c05700cd0236039808c812701cc04945458c7e15122a6c63f0a99152631f85488a9718fc2a5443b8c8210ea031c05700c5196e31e865a9d4701d4751413580ea04d2765c03d1d953b3606d8ecc80c300fc0304fbd8d2619da090c06d01ce04e40904fbb8a3200a2385c7b30e153ee6068808f80e6023a02fc03900b2017a7dbc1f904f13ed601c80cf0ef93ece26c8fb1882e122a394c7810e511d5639587549f5f00f477946d58f8a1b527d6c24701a60a2a7d5c1cf1d693ea613182868d7b06ec0f040a181421af43d6877f09753e9e136860c9f4b015c01e80629ef702ec7bd4fa38d7a0282767c03d1d9d3e860708f9f87ae02fa7a5cf4b01053e7626e84ba9f3701bc3514f7f86163dfa796c2551e593e660708f949f2f1d043a8c7c70ea13e5603b8261017d0e9603c83a4875301e41d4473f8e7e1f143ae83f89f2728a451685e714653e2e02d8263017d05be0b7806d1f153e4605580bd050d3e3e1f28f8d84e218227c5c0e90d453e2626d84bc9f0f02ac1454f8584e618227c1c26d0c111b0636080a0897f19ec25f4f81814e02e41434f7f8b520e627bec4dd1d811ae635c80a083cb07940f54f7b817218227bcc2e304f93dde26e83f89eeb19ec16147278f5a1c9a7b9c0bd080d1cf63da873c9ee306f412247498e561d227b7c2eb05153d2e7a580a09edb010c11c8f6b837a076a7b4c2f705593b0605083f91d821ae27b3c97505d13d9606982829ec70bac1544f6185320c027a8c0471ea1082603782089eaf18d47ab4ed984ee0ba237eced90df93d7e06e828a9ebb1d8c39586b692eb1eec39846a78d4e1d8a47bc91f11ee2aec07c8974923f247c07b80fb1349247e48f80fd119d19363268f5b8cd21ee43e687ca8dff1ecc37f464f8c6a1034248864e8d5b1ab43b64f598812138a7abc6430c991dce3e687728f771ef43dd46bf8d7e02823b3c7cd0ecd1aa635486689eab0f6430447d78fb21f5c78c4f5387b202fa7a8c1bb03b53bc6055860880bf033c02f4713807a3bc237ac7b50de9044602881108d47014435147018e021c4c13c46b38f8e1aca357cf2b04f11a0635786809e9f18d43578f189e9b1f1c3804f4780a63d1a7a5c6b90f8a1ac2353c0a10d4e1b0235dc6bb01413d26050834d0d761d0e3da87428df31be43c087469e8f06e40f54f4586160d4a7a1c93b128a179c49f4ecd807a3b32389c7c70e251c5e03c83d3017d1b163da86c48d47028435d86a30d8a044a352c6a50e2d3d0602181da9e7f073c52146d98f5a1b6279ec26f054d1bc63e286f09e771f1439f4f3981421aec351874306953cde37481969e6b028435d86a30d8a0442363c6c70f5a1bda76ac0791da93cce35286f89e631f6c3d1c7cd0f453cbe069828683cb1be405086a50d7d07760ee801503c93cb60dc81e89e57028438887c50d71019602b80649e53016c13781bb03ed3c9e321867f1e4b3a9c3254f23802e009c0ed4ebb807e3aea790c6471e3f19fc357c7d70d5e1f263e486689e3b070c318464f884e1db432786ad8d5a1f0278dc49b0322138a78cc6431e113c5e3dc871b8f9a1c6a355c7bb0d561cc41724f0b84ea0b92272c66909ca3c2c3e54f158e660b9a789ced70051077e02181de9e2306541734f0f89c23c363b38f0b8f9a1e1a784c65d0d013b6635587308e3b0a4c3348ed90e393c1e31a864e8ed31ef43b447718ee21f6436e4f0581be0c0a368c6ad0da11d963b28f038fb21dc2780c7bd0e393bfe0e2826d04313bf6134821888131eec3de878887ff0ffc05584089df7004c012833c9df306f415b4ef785660adc77ac077037a09ac10c4ef380ae036402f4ef180ae0e340324ebd862a3af2777c07907b60c541d44eed96fa15dc5b84eeb84f23ba637887c50e211c963e287249dcf1a5433b4ee5815602ec0d54ee38e8a3b863d686c69dbf0d742ac86309dbb02c405b80289db719a43ca8ed98f7a1f3a76bc1bf0c613b561ee83a89da719642334ed187ca02fa767c0d70efb015c02f406181ae015c1c1806083631f143be41ad8362029c0d64ecd80ae0e2c0314ecb80ae03640314ec980ae0e140314ec781ba0a22762c0dd1d870bdc1454ec18f8a1d7275fc2670c153af603c83db07413ae603c830f1d713aee02b80db06fe018275cc3d307413a7633482e50f961f3439746a98f9e1aac38e87cb0d521ee474e4eb7892619841c985d308da19a43b887d90f9116be33085d3072616ba75ac6350c9a14ac759c7b90f271f343c94eb18cc2124c2ed8eaf845a3ab6334870b0f661f42755c66109260e4c2394ea9891e11ba1fec3fb07fa02fa2b9c6350c8619742b785730aea1794326867f1d4f1edc752c7d90fad3a8e07881349d4318d42c48650882b104c20a80289d3f18d474ec64f0c3a0a42325c6350c95) (ReplayFast.packedGroup 6 0xe4c2d550fb80f201d425290faa20b10342135103872616c2880c42721ff0a4c87ec7230edd3ff6039801f002201d47fe815aa1f7104424550f9802200840ed50f78d2a1a3287ac073002201dc0108ee72056091a879c7cf0f2e14a2878c245015e028c14550ef8a1618c2876c01100420782875d05b0b5943a6259846e8d5b1ab421350e7815e028c14350e5881a41a683486a0a1c7422c21250e18c6a192c3dc87930eae187c29550df84d207040fb50dd84c6434a86dc045012108a631d871b0eae08a414b4f218cba17542f38f20a1b3071431850d78c62071415b50d58ee61e1c27150d3837607da7cbc3c706160d4c7cb8398a1a303842024ff1861a3fc2141c0dd05ee0a0a1e5c3cb0616155c1a950cf8c8e19fa866c0dd219705f405f50c981ba431e0bf80bea18b098414350c38b062cda860c57d0aee2cca3ebc7d70f6d2216759864a90e7141c297486b90e621ac194888490e70cac1928872a17f0eb41d58d74a17b0f8c34450bb88860c64344856306b9082e2d4820aa173011c0854eb7881a3ada85bc78b0fa142d603b826b017d3cd60288f34a16706e410450b1809600a2857c6930d1142b628a8630a1570f3c2a8834ca15302f405581f7002a018a848c3db2121429e2d690a58576428e10382b0a143186433e428d88a6116419e4285851a02a4142509f9e021cc284ec2c5056112de25b85e90cf9426e571909993ce161456950979d4a19f284ac5050a550436321864e821304340098108a12703542025091862a0d72847c2950c4e14ba1a2c63b0f9d0cee19d801706894236187833ca1171db43e850898966123c27150878ba2412a842c7670f2614a43128424a107127419583baa103104421d507f825e058283ec7cf0f4e16c283dc62f0a8e15140258311067941e610982b6a0ef12c424350758a1a171a839c1a505fd41c615d82b2a0db129c836506f8dca1f42836c12f090d41ae2598470a0d31da421350678c863c1a832c5110a1e00a2820c49b2081418e2088484a0c304bc82fc417090d40e62489038833b068c0ce80bea0bb03f40a2505b8f4e1f3a82cc2bb05cd415e10985c8a0ab19a430b8f06a0a71344346505184260ac2827c7590eed41360de8218a09701c4037903ca0931a34823c68b056209b41f28606a08b1eec3d250439eb63c1a820c06d00d6064c0a1503f8eea1eec783503d8a0e16c281dc69b0ced40e62068472a06f014c3a387431e661aec00181eaa06b01c41e586b8a06701cc06880bea063004c0ed502f808a023a7cfc04703c13b8e0bf80df1f3d1ece02887b31dc6044a816c25105c60afa815c63f03c140a628985c6a04f12ac0b14dc19b9a155c6e05025882e1212811c47f1d45408605580a91f8e144c304501f8aa217c280ec0d91d9300fc764501b8882121280cc417094613042425017818e00c41da80829fbb17747ee420b843a082a80ac287017a100a809c6570ced3eee28d8fbaa023158c318500f8a3a18c2806c4ad0ced402e06c90098712019a18bc319062e18c2803c4fd07fd4016189833ca00702f4202500187aa0d727ffc3d70712101a7fec10b095a057a7fdc40d08d93fe637a81e89fef03647fac38d00cd3fce070828a9fe30dbc1ae4fef87861ae27f6c69309921a32754c0d91d513fae28685449fd3123c3504fe78d2a1a2a7f2c2c9017d3b460c48ed09fc7182c30485130b993f86183834a8dd7065c04086b30dd53f7e0f5800b06993f6e1f28fda9da309cc7684fdd8a1a17327edc6871f8d3f661da80809faf0e0c0324fd5870a01926e5cdc10aaa372a7e9c02703c13f4676b81e085df0bbc1564fcf8a9e16827e6c2ef0ced3f2e186833c9f93009c19f434f8df61d241a74f378d723cda7e3c2730c153f1677c81da9f8713fc33b4fc1807a1df27dfc5551f730c1c1a64f7f8bbe090a7bccedb0a5d3dde06a80908e03177c122420b849a06dc380820a9e9f19a47a5c73505cd0c4e18983110c613d1634984c90d113c9e24987569dbf035c754c03b0ef91f6637b87d59dc2044a3e9c6590b411f3602081551f711f2e0358f4a83cb014c0f246818cba1a023e3c05d1dbd1f161e18f768f7b09447bc47b580e23dfa25fc3d1097d05be12d816e8f670f247a247b18cba3d3a3d7c04703b51eb632e8f268b67197c2d945b18cbe16c22d6c65f0b5916ae32f85aa88eb198423a44718cc211c2236c66108d914b631b852c8a5f18dc29741e980a607a2041c06b0105082e037820a824701b4091412580da04921a7c055069d0d3602a834c80ff01ac03f439780e20e5a1a5c05506950d4e02a835286a301541a841ef80a607ba0f5c05303d507b602981ec82270144089439580e20e52040c06b010102160358084852b18ec14a42938c760a4a14bc63b052d10a631c8428885b18e4216442b8c7210aa213c639084d0a4631d8290873301c41cc467d8cba19f2239c66108e511be330846e8f2b198475446518c6a1942212c639084919fe32e867e8d07197434145318c6e14c2294c6370a5114ae31b852a8d9f1ef4367478d8f7a1e523abc7cd0f951d3e3e687568e0f1f3438346df8f9a1b7a006c7b500191ae63e286b88e6f1f143a747358e6e1cd2391c7370e451c3e39b870e8dcf1cdc37346d38e6e1b4a3c5c78d0f151de63c687788edb1e343b6475b8f1a1d6a3a6c78d0e99)) (q (ReplayFast.packedGroup 6 0x136c05b80b500ae013c65f919119e205d43e68ca91d8a34ac8e087490f060d4c25e854f0aae19e41a451c180d6093c06286c0a37f32b48bf805d00ae34cc6988ce906c213f469b51bd89d6353a656c09b0962062c8bf8107195a0d7c8dc41078032003c27b84a90956041c65f519180b2015c667836119a546061b29180995b45fc8dd867709f632b465f486b86be21aa65fc057232232fa8ddc0570032003c320810b181146e6336867509d614028dbc05b00ae32b465840838446020a8dac50b0a8946ce3df8650a2eb12c402e805908a210c48ba51b1886211428bfc00f06be007419e842f013612c402e805908a10b06160917f235f0be433b46a78d4e0fda8d6c7c30ca146ae0da81e8a353017402c862f08a1469e1af84eaa34b1c8c14b519989fa45aa8c7c453080d3c5e3258f17052545e60dc81e49e8f09547a351058fae3d5a7e7c1f922cd3dbe00e800f0c8218fc1a0401b8782015c027801b1a3e01bc12a86b90d623f3c2d180b7014a015c00e800f0bc214fc04883a319fe328c6a38221075a020a00dc0b500363dbc10c8fcf8bba168a7b7c5e10b4522566aa83b1195121f609782b290d721ac43e832711293b86248910489d702dc0528402813713ac656809a99830074007833c995b114c8ba409b813622b2427c61d052513ae275805d00ae32ea275c4eb0fcf116c15044eb80ae330404d805718120d7c3f3845309d613b42778cbf2322213c8c786768fcf015c65a835f233a32fc42783c1195a3dbc7e787e71dc13dbe05980a500ae032c0668caf19660bdc0d74cad80b2015c65680b3014a05cc0b48cb7233232ba770c057196a3dbc02c8cad009e3b827b7c05700b632c405a80a504b6093c65b8f6f19653b8635d874306a60024351409b80ae136c437809b233a32fa45ec7450e863b8435d80010221026e26d886f06be02dc052805d00ae026c2038d4e8137026c4379178906322f42c48830a2f30d7c15080b7014a015c00c800f0036101c60f8d05217245e42188d4906c6356c0f085350c6146061b18d488f13141c2e8852a813721bc150809b09ce1e243dd86cf023a35763f58ea11015026e1af80b7014a101c04d47e58a16151a3f1d1811a311d36328836b0e9a1f021a4c60b1ab9026e02b886f1ab207241af82a122f23524183803706c6356c1a4809b1a560b0434fc5a30b42142c2a542c1816a02942d185e1050d026e02c805719a605a402d8d15036a07e4064809b05810d2602b806b00da1f8c6548cdf0322053c3f242c1849e013c35f80e99e6607a204dc05b00ae3454127805919a605a405b80b3009e026c1e78349078e35740f58d550de61bdc34f872701d2337c24082c109b1468e38d8296a34302cc05281aea33f05a46b1519d86be45aa8b6c54122d9466e321867ca3330bb40d751798872119a84bc7b911131c6c148486f87da2222150c2a10cb21fbe02d8059054d0a861509097100a117422b87ee909f017402b884e8fdf02cc05281af00ba015c00c800f02161fbc8c991950232213e661836519751fbe00c800f021602cc05281af0fde21bc8bc884ea32f125c271517981f645e28cac05d00b2015c66a836519a1464e02e805719ea0d94677511d8bb24472150c05b00b2448c32c82c50541464602e805719760d8465c518f803a003c29e8340a31b178477351238556448a8c5c5e10ced20b68868290904b209407d882ca12f117484b47d98fb207ba8c4ccd3023232fa8bac019001e042a84bc45722ea425c32c916b05560074007833d00ba015c6788d5b1a9e35241b187eea2eb02cc05281af22d60aac8ba51878bba0e8a84bc0b7014a101c8ba4785a12e1e128c2c2e523071cd43f0518183f234b2438c4a7025e0572430c71b05251fbe43887ef032a21828bfc0b5014a0a2a8bec2cb060145ee2538676a2f3015c657517780b6016416c82a8a2eb015c69b51738bc215328b8c05d00b645be285856ea2db003c00d81e0a2d702dc0528406a2d3170c2e2856aa05b05ac8165167849e07928b2c1b522c709740f5514f8072453a7ebc03f1fad1d4e39e8752a2c33b741ae515f87c60d728aec0bb015606ba8adc5f70a2615aa8acc30f074104962358124a2af01440ba86bea2ab106418e8630a2a709540f75151809210e41a142c18cf21a1c6a082e30581453e0678062a29b0ce4023854aa2970b647f6514987be16fc18e83a2a28f451c24984911699451e5c4849d16b145163d38776919b45148a388cd01f6268a8a3c0f701fa24728a2c8f512e603e455b51438f721e4c29451418ee2050a89fc40f0c6144ce2eb9132a11f00ec03244298652423c21486250c5214bc8868292a11f1dac3b787970e46423a89ec627052944ee2838528a273186c30e9100a26f12ac28050f7859e43da89ac417090a42442285133864e160c294513182fa42d2897c67502be05740208090a243142c890508d8a8e1514025908c88db123c259846ca25b0cc419b8028a25717640e68277046144a60228094a24f142c892c3590add448e34c865aa243164c2a2511f8446369a88ec1cd0a61446e03c8075094e122288cd0b709c5445e3b68424a22b01cc00f801100ea042c0b051138bca19fa6eacddb1baa04ec6b8511185261c8c3e18f06a21f01cc03b824504821784876510d8f2e1c7a885c4a303554426283852aa20f) (ReplayFast.packedGroup 6 0xf9e3218f250cf90dae18483ab07290d262ae915e8583170c1d142a183823bf2146c0d71fe900de01b83670a4a0cba11fc3dd090213620f4c14d221604d2088c603017a1812083c213048502de315862f014b3c74046c26303ed01fe12880cd1d8101762eb8528809f191428291430c9500762ab91628037015c00e805900364674669886f115900ce09f807e8037469c00e805900ae334c8ca808d2322006c8b68cc68037016400e805719a60d7c3f7808d23223dbc6a291950cb2006c1608ccb00b633240fc87eb08a6209200ec01d00360d7c02b8805023200cc02784fd09da33cc8dc805709fa303427b404f8036007440281190066017402c8cbb09e2340402b808d003a006c4028119006632ec278804f1a960d846ac404f803600744028119006632ec27c84ff0cee02341e681750036201408c801d19760d243f7803308a602dc05a80571d8a013c12780a5020e01ac062808d02ea006c07283cd0d450296656835f014a015c00780910bc208f411f886b0b32352468f8cff0a9e0334037816e816f0d7c02b86590a7e0f9c8cc81e906c633b2019c0f506be02dc05980a50542119c207843b095a06ac2008cba803b1fbc00d831f006600742ba8659022204643a6880a822300cc088835f0fde00748b691990cb215d4019831f016a016c02b836b1a2a34143a587bf1d8a194469581f910710756248840d084904461af805709d633c200ec03306be1fbc046801b016e029402b811103aa07a400e8457051a139c8c78cf089cf0d7c02d8057233234542aa8830851b0d7c00e80e500ae153c14684fb09d6349c6788d55078e0c2c229805723420bb41a98d410e8a05cc3ea428d816e029402b84e7108e0a3227dc35f1ede007421a8676851b101c678401d803a003c1a091710519139e27d84ff19e10a3602d805703d20a342aa8d1523323392146c89901f621620f4c0571ab6466467a41d58fce0d7c00e800f067a0444019843508a61ff46ae87c10f16139c27484b10936123c3f490610ff10446088801b023207546ae87c10f16136c1af8467085e00cc02e80590fe2126427084b108a107561af801d001e115c19e4111803604643fe845b003604643fe835f02d20c7c072808d003a003c405845306821fd408886cb0f0607a40ea8f07079a12ec3dc8491081a33420f4c64522e220020eac35f0036046440584530fea007400783411a8a00cc18f808d00ba016c78387b90f7e1edc3b3874b1d4a0754406867d0bca15c4400855106d5075602e8059099245c4228913508161fe424884248067006c00e800f00660464437828d0ff905be0da8fce806702341b2835f1ede006c3f780570dda20fc6529193192e19640b782c119ce015c02d8ce5049e029400e800f067e024428f85410436338c01981b503f2075437786f103d132967b780a500ae00740078847067a0cfc21a86770a7a17840488caa907f0074007828c8ddb023400d87ef005a33046528453086a0d7c7b7801d001e20fc8d0884705ee19dc19f80c706ca016c02b853d0a8634646ab8d2d1a120eb4376483f886a0d7c00e800f2326196419f853d107d32961af8d27194a1fbc66084351ede115c33b883f108f0bec8d0483f801e0d7c00e833f00f63dbc02b91930a820b04671824919ce088c42383ed107d349e05b801d001e461c19f4d25a35e0ab2376c1b5049e07e4376808299830d7c6604d21a16e13a2688c481026934063168450999f05a466747298d921ca48164cef887a18c21a4c05b00ae0d246884cdb80d601c46d04cd18ece1092667c0c91e6932961af8453198113de27d84f70ced1bb67fc86b480ff088c03f4197895a333a0b7c01d001e10d419e408d80ba015c00d835f1a6605bc677808d237a136c02b805d00b233440b480e50232044436286ed014a003c0658197026e04fc0478ca4811b015c02e805919a2006c699816f19de05a4072811902221b14376835f22d6353c065886f032e04dc09f8ca500ae017402c8cd102d2039408c81110d921a94052800f011a086c6808cdb1a41340602b805d00b233440b480e5023204443618f4d00b6344c12a90b299b70294007808d0436016c02e80571a26336c11a8d011a4e07e412780c904f10fae09f83ea99b70294007823901190fae061808082df017402b805919a203941af8d2502de45ac6a7416fa342015c02e805919a20bb469f817300b6344c17b8d27049e3b4c06683eb0d4605bc0358cdb029632921f5c3eb1159349627e8d251da606941564ed380b6016405980a503520bb41544d45803a003c254833c9a4b0d7c32c8461198232b204dc62f0875006e1af80b7014a006c203809a999f103c21d409ba2fe017402b809b197f34cc69883611a6d026e8bf809b195932ee02e8057197333b4678836119dd32b602e8057195314fc6a28d4f06ce354229fd1811a9a0d846ad409b813612c402c917f197e006c1af805d23623b4a1a4c3611a29041e65483611945013e69283611a55006e8bf809b016a017402c8057009e136c8db8cad237e006c6a28cef19a232ec27e81751a9e1f341e18ca500d6031c1da8ec51a4e093c353401b820e46ec1af805900ae0d2465c8ccf19da05d427e8fc3230235243e6845b1a9a328c063801b005e33fc29f85a28693015c1a484fd22ea32ba8dcc4b123710d261838361079a))) (q (q (ReplayFast.packedGroup 6 0x2eda907c0fb2215483608f82b4a417008c10c51b983a246e2524c5d51491482624f91dc91fb03e447e52078c5615aa87fd0ff085948163ce8746a407427416282ab23d548060e789e0a3ff0aac1515045a08a16aa8fec31f1a4d41660c59058a3f70aec78551f98cba190c8e051f78b0a28428fac1951a4147ce39a8ed8a3e3120c31851ef817206a2871c63921c547b678387b90f261c6c4398423052d477e09791dea3d70a8415151e9a1fa0a528f3c07b028d479614b82930c52187421585250c95472e32291ca94cf197c5298a670ba6478a8d2d1a50cd1478e3e787a723c129662e88a58a3c314242f385aaa3bf121c316867696d30b141594a5b96d217642eb8a5a96d32a142ed8b6894b317542e98a58a3bb03f488549a1a3ba477c4c784991341477e24d84a11689477624e8497093e264a8edc043011d47664d484a1169d25fe57684a112fd475e0c98f4e8f371e643cd87230eda475c14a510ba272442a8ebc629085547562e985d116d9474e18e851ca3a3073c84a51cf87a60e8a8e6c07b0491472e2bb864aa3931c84391876d0cd2188421551c78bae013a8e2c2d90d19470e669842aa38318ec821508ba11610b27a5c31507b60e8a3f0cf4b0fc146fe09a82b6a37b0b5c15851bb8562060c09a51b98cbe141c2e891b79db614aa50ec5890afa28728dac193031e24aa8d8cfc31e0d469e0808028a343160c551519d8c363c228ccc193119d46563d2878d2275464e31a863715a94646348868ca31f1a7c2a6518781b6018a8c0c025002e042a8bfc0f5052545d60c582e6a2db18f434b86769ecf3d9c783464f81f6193a81ec5d1207945ae3148290a2c70b6434751538d2a1a2289bc76d0f31185689b86130c2a16c489fd14508e544de3e48d411e0621ba81fc31d061e15127d5c643207e3eaa89ac18101de04d2885cf0719db1ee438d876719d943f63148426a12f425c32850cd8f721942427c7570d421ee4780884f0c95430e1ef9155075143060c98146a16f03f414b50b38b2246d283ed08b085541d608f9070a0d73c0414b50618bce2cda825c5e717ad407e2f38b9e9ff303f407d88d49fb318f48aa4fcf8bce2b627e1d1a30f713eae206846c9f5300a47b7c41b0c613d6e20690390eca1092792c0fd135d3bfe20d811508a103ce317811501e53bf608a8ef9883603ca769c5851f553b1607c864e9d83005c0f04e3b82f20c0271cc2810491385e05c81ae9c23102432847d78fae3c1a2d9c5090bce16ca6aec1bd0a95353e0ec854a989b272c07e8ba8988f3c041494c41988e310433d8c4c9a8b18d431c8abe919703ec07e88ca9a83197c83e4d3f8cba1d5c3dc8f569a5b09841454d2b8f72192a694c0fd1a4f10b487e82969a3f18dc6684d1183260502681c193162933fe62a8c8f09ba3232679c5d11731334632f85d119a133b62138cd38c520a4a668c50720f9332632e8cc78c86410a660cf5b0ca132ee32e865f15c10b061ef82c0809f15dc0274033819200ca3d9c0cd04f91bb60ba87b283d30f3c80f41718ba21bb2083c17903d1020e2ef8106805f00bc041412582e20492656c641227d32962bb90c2992f031c7ec4c5f84ca433261bc48f20d51f1606587c48f7b03243de47b5878e1ed225fc177097d21ae253886a89d71294275436b877e0daa11fc185047d30c60c28d1087d700b41f548738ba221ca597c0d91f5122b6253906091331a543fa48478bba41d205bc55b016d20c60c290229003170477f470d8d221a2a382c48f093222020efc847112602420a1c85b0c76173c038806b00de20c42ef85dd109622d40e8822f0e1e20040a18c370cd1050e40088310bba22d442d888b00d601c42e7806f0bbe212c0e8822f0e1a1d6c1dd832710f20cac44d87051e06169403681df1c2e38e40a1804309620254238812f1145077e40088310bba22d442d806b00e2173c03785df10960744117870f0c76085c0ef8c5f0cd1200641885dd116a216c03585cf00de177c42581d1045e1c3c31d85bd100230c43344801906216f42ee88b510b6222c03580710b9e01bc2ef884b03a208bc386875b07760c9c43c832b11361c1478185a500da050c2588471114612047088ef903bd050e038806b0b9e222c037884b045e1c343ad83b90dca1c3c31d845f1002050c42c88a30cc219a20a1c06d00d601bc41080950286010c26e8e3a9127005400b8219017a0e8a437c62508e521ae097848890b304bc15b4847815202ac10c8027074520c645f883110b520fe1f2826d017d20e668181f91a5120c631d88310cbe173c42587cf00d601bc385822f039620d2418c65f0b9e178445a905b209520961578300901b19743e7480b8cba1984453480583a208ba400c88b0cea173c038806b00de22ac2ef85dd109222a40e8822f0e121c143868f011e061d6c1dd831f0656224c400843b01ea0a5a400c06d00e2102c2088473113d1ff60d2913689d704bc27547f98c76416a3fac2cf0d151fc62bd81cd0bb242523f5c023002607823f4c3a11fb91f9e28685dd0a8d1f561ef826d0b86181a3a6c3e503121a1c26c46f18372454a377c6930d19180e24886028ddb0cac43946058c0a2f9c2eb8b768c0b174c2e88b6a8c07127c24e89908a7f24d448c832b124113ee285856a89f3036414544f7966a430459744eb8822121a273c5170051) (ReplayFast.packedGroup 6 0x4bae2858548a56319840598b45250a047c93987d124321de418f92f909624ac248dc91b24e61034330863b0fa248643b68779063e109c07a80fb25f6047c8748eab1281246e939840d0cc218ec3e892190eda1de418f842701ea03ec97d811f21d2246a5b3cb6717b64a4c20686610c7602cc5a287d10ef22d8c9438eaaa14f0d642b54d4189621a325b3c0b3168a198431d92930fa21de45ed840d16ce0e4c755811f056e081c6a086190c4e311c00a863b0d421eec325871d0aea03d497a92e496cf47e45b34f219e42179c28490a6a427484c97f80b325ba19845a292852506047c10392eb17454bfe90980b325ba2d14981863b0cc21f443bc8393260a047c97f8eaaa60b18ec15b8207238218646a053038c7633245d3521381662d325a2d21316894c062068393064a0fb421283b70eb21daa93dc1c924f54bfe30d91c0a5fb0c940ea52fba57e3bdc623854b002a4bd633a92f4a5f310343ca52f796ca3d6c5da8eab17b94bd60ae816101a20242979d0e920722e041c98bfea5e30b1415152ef881a3aaa6aecd5d04324bb600a802706792ec6330865f17614bae1c98614a5d3102c8774b45968a4b9e24c848f16852d165a2849317054b9695f8ef70a8d43be31f90ee9f570e4c7d54bc98cbe2f22971d0550e460a44311861d208543a620690e8a5274a4c5b085db14f9425e939863b212d4b863118290a5bf134445652dd974617545354b878cc2197c5c352db9436162459552c989222eca95fc511188d4ab624b849117694aae08592d6a35309dc1724f5b976a10345c940b589223d6a059c45701660ce419984ad2352103c95392ab0c7e1a5416590f70cee1a2c26a853d016a45c496452aba59645dc964526d87ba4aaa8d4c0b306720ccc20791a916d20b1484e807505424a9c1548059259146a605984ad0c7e1a7433b85371959469e1ee83df24d902ce95f80b29587198432f8ac281674ab42078cad254e02cc03a8c46816712b4207843b02060404288850f234e3b7405984d923514b669398aaf158a2b749548ae4a5af4b0c159817d02b93cbe158830104c23cba96ac9e70b122a8a969c57f15b14b4631a8cc0a59f12642478aa8a59b0b2c159517180ea01dc15a40b5816a45c430352cb814602b40d78ffca59300a40958c46a58f14440e3471d8c761c72962c2cb05fd4b0e0ae816101a206ba960c6610cbe2f1a57fc6610cbe2bfa82ac7c320a9425e32887bb212e188c35052bf85b20ac495f82190a2232b295fc2d905624ae4136844522c54af61308218a57709b434552b985b2494c15452b7a2c60b6495ac2b1100218c2958d16305b20ac413692b0a5671f247818eaaa5631a34158866d1ab94abe16c82a4a55b104409792a7188d4aae18783a2a5530e4c92452a78c7e144431852a597fa175454b5273a4e6174c2ea8a5c99a7334c23752a387da2cea950c5090bce429c867529f891e47e294ed29d0ba6175452f529d9522176c5bc520d840e483294dd2732533174c5ac529783420c028bfc40b0c5245fa8c2d1850cfd469e256862f0a22143c8d3843aa52b072c14851618a22142c8b052938baa29fa948cf6d21394a3e2858caca51b06241595249891e197c3e48f030f9e1e9c2598c3708da047c312861b0b621a041039248a2ff45fc21d528b9dae076a835d06b0e112f2632e866117914a2607a818b02b94a1e08f928585b20aca941c2d9056148663309218a5031d5c93fc72f05d149f60c98147a4c2051a6f1c1ad1bc549ee2ba8548a4f3125c2478b86a4ef49840a251eba13a0b148f5527584460a5a939cb770bb62a3a938c49b0932265a937c191223149b63488688a2232f9c2c18b3a976f2edc30b8623222149ae7ab88899d6a1ee43138888905b187441652698ef2175c3e852679f861942932c1910281498e54985d917d5498631d86e10dce3c0433486230525344624d8d10a48f072c9234b558932123c5aa525f83a2073c4eb525da4ba124c2478b64a4bb2ed424c8b5aa4b73c0489e5259896619f292bc5170c6149560e881cf13bd26ce4d98bb5092a26ea4d9c48f093626ca7acc1951eb1494e15082b0988f0adc159826b04312ede31a8c4696bb2edc247849916b9494631a9042976f2d9c2498bb6a49f0fb4270524d96be124c5d7524b840e3502326c6350c99492615d82b4a48f190c8d84f599eb23c1a922c049067d490e2c18eb4988f4704350861d188d490678381c91f852dd6321864516e9285e0e58a16a47f187484b523d839a2792524c5d1149129468fc8e9f0ca207442c18a50a4770b5415849b5936a126424d8994a47312844a749b596be12844da5237a46e2d9c25089bca46f126424d899c92e348dc55584a112e148de24c849b12d548d625284110fbb012c023843a8eeb12cc3ba87dd186e48ce83a8f189e63179c8f08f31219d48c65c6849316a148be31e86309abb357410c522d8c761d5a355c6ab0c9522162e88885227548ae8f08f310cf9445e2ec87568f33445c3cc5229892212745aa5227892247e2911c0fb084d35762888d5c8d53488c31c8bc915c22a4c5ff86610bb2074435452258e464852911c491092e2ec2910c491093a2d7290fc78d0e6148762ea87d0a437047c10382b68cfb179c323867ca433103487152178656421290ac61d0521484e248849d092e2d4a908c491092e)) (q (ReplayFast.packedGroup 6 0x29ac9738b8714d218dc9429283023e081c3e487a1241a17949908abb24230744971520d8c6e1f443bc868f096248345c45195a32a4c82906d27b0f29480e25885e50d1d480650f8ba894d317642e88a68a213081c1164eb38c963acc884512fa52e02fa850c32b06522c72825c2070b612c3e89b8872943f287c0598bd3143e2c3c5ed4b9583a248f25c6d25305452c3e50f932f08ae29fc5d98acd1722074424886370cbe17443e7879710e60ca422e8b2a961348445ca4afda0962f8a50fd203143d2a160e88a84953b125c2478b8c950b48045234a1fa25e02cc9978bc914b242845aa8a9d177a2fbc5b58afd15a22a1431d87c91e061a041038a1f039609dc7584afda55218ec5694a9d96122c3c5778afd255218ec54e50a181662964897932f179218dc9969339241a4284954848f0c6e2f243e48f030cd21c3c54792d90d02081c99a8a2ca14312cc2478aaf21422462906d12f01662964997920ca67302cc897932d0c6e296458b8af325522c4a99ac1d104ee08b2996d32f225e02cc52c8bc926591a06259848f05620adc15d811f0d02186c3ca50a18c764cd2341c4b30c721d5c34187db21414cd60ca9118a65b29d456281d1125218dc22b932d266a2e22906c63717922f3454b8bfd091e1f3c3cb8ae503a221cc22b8bab065211745a050fd81f61a8438e876921f91a0e259848f0eae1f243ed8f030f421a0c87485ad0576483299bc497266b03ec8d253338f264cc618f852e8f0b1e1427153218a0e16b249ccb0f12722a2c5df9321144941ae0e8906b045d4cbe31e812f082e435e86b8c46a65b125c973532b892e123c5c247658eca3b82994c497091e2ad246cc1cd11b14c9e22b8b888f1f198432f8a728da71b4c3c75325a3e627da991c6610cbe2eea990c48f23e54c7e06b8162a63b198432f8bc4a6373c4484f8292a6331a44386931787ca1a32955d2ab188d4c5681c91450b5544be31e912ea6270cac1c980b4a6230e4c1db530f86524862986c12f25ad296e06b806694b3296452d4edb8656075489b853082e3197c31c8edb02e14c2e0ae815f0082042a97bc0fb1a4d02ce97b80b2a43b18fc753c4170c6119f632f921c836f3c1c753867e816702cc33e81b7159a2b745a28abd158a49cc557930108ba2a8a984c26d1fcd4c1e31a8cc8a3e706548f98668a5f70f741d252bf883218c2924c391207147d6781846ea3c30054011810a9e43198432f8b568cfb06dc901867c9abb0fb45904a67808a0582489c3ed23e919f633e81b70c7e44ba33ec67d025e06dc25380b3257e4784917467d94ce4c1c6ae8a67122618ec33e81b69def44b42a2467d81663bdc08f8bc924e62d143e487a10cfa2f345e08f2114e919f65e492730fa21de43ab87db25f6492425990e9072619f45a44d5d94ce244c6ae81b6a513109c9449118a60f06dc22e850b245e02cc83d866d0cb610fc2b7930585424bf614c82b09abb02cc31d92731dee047c93c8bc90fa21de45d18bc521d22ff2533cd5d14cd4bee9838baa94cf02cc5a292fb036e16442cb89130c764c1432f92730fa21de453392fd260f2dfc9778bcca5fb4bf45364a678cbe1f443bc8a67260e4c22533d2fd14ce294c1c98a62a613125c8748a74a60f197c24b87c90f421f443bc8f2121d22f0297ecbab0cbe1f243d08f21173d4bee97e8d5d825e4afc05981b70b2e48bc6ae8c47083e14f400a810b25f54bf60db859724e6244c31d80b317464bf4982c11f26094aae00a92aaa60b02cc6ae8c470cea005462392ab80464aaa97ecbc9092e1f443bc8bfd092e43a45e24913836e18fc8978912a5cb0cdc2a451e1883e311c00a92aaa25f1a4416c92b9250647143868801089618c2489c1b724062f8c94989130c7606dc32e8bdb23c24c143ab86a10e5e1da497e88ad094e2c1453f92e5225e062c76c8a1aa5fb02cc97e8b909def4afc77b8c470a920054013845d06794bf65d98b6308ba4bf459551e18cba4a4c0db8591260a1d5c3e487db0f42478445684b10cfa2f5a8f0cbb316c62f5c1c991e0a60b02cc981d3031721244e0978bb1023e18ec0599293168a1a843e887690ef22f6c5c88bb3081a3aac21380fb122544be946815f225e02ac15b81df1f654c0e24e8b62836f4bdc0db52ff8cba197c5ff52f7825e311c20b92a6a5eb0f741d14d5d856e0acc1358d5ca0ab12645a641b7836e415456252b199922b2282ac1b70166351482a8acd01664ac455e52f38a16429a82ac1b70166351496c8acc978733245704b6792861c0e07d8ee0836f06dc3818bca92372a4415982bb1e1218745e182908e071c0c20680b3168a18ec960929d0fa21db490c842701ea2d9c958831f0c764a740598b4525821f443bc891b25ed2f0e0e58a2e96cf1c0c0598b450c764b0494e87d10eda103421380f524320c7c3bc8be125e6246e08f92fa8e0702cc5d441b792362d9a006c1b7001a1c0c1044b6796ce4a6c31d80b3168a2f0c16c9283040e41543918bc50cbe1f2435090430f421eec30c861b0c3a19442d690e3052215d42f2831f03921a2c336854c97874a6c31d8bc9178649ee30d904297874a6c31d8bc90d421eec78090e3063e4bd497f861d0c8a2f0c285927aa5ff2f248e052f58c764a6c6645213837a4af25b3c0b31711246e9098b670c7602cc5a292b1123549ee328927b0521) (q (ReplayFast.packedGroup 6 0x11c4040909d09ca32b40e2821904960b8432f878f11e6190c2598f070f6e1f043dd8ea50f161dd478484b709c61384038816b01960afc39388b31f4523ce31a8ad7151628943349043039648923c7c63519922efa3c6c081016623cc3c746d5810202cc36a892b0f1a2d52495c081016623ce116932a8dab1b54238808101661e3c3c688f3149217545458a7111de190c2598f5891e7197c31a8cc70c6a24e23c7c6d508e20204059822d0f1e17545328a8b14e2103432188ed8966251a3c7c65f0c6a331c31a8ad715164b8c0e58a248dab139408d44718166020447643958b5645142384081872a2f6c1ca86d524be02043c7850701662964495861d0c860a4447987230b0646b2495ced31d6a160c22a89f49237197c24992b2905b20b429548f389ca115459648eb8c62139e28a84e68f1f0e5450f8be081031b541ca878f14fa07442ec808102362f7c321926b0b0a28623c7c22d0a0e174404086d5072a23ac3218ed3140e174432f8637208612443c748eb845a020408d86d5072a2a0c5848a808f1f2e0c53781d123d91e363208411025e435a36acacd072b23ac3c686d50166246c1ca8a590f1e12cc321848f1e0e23cc3128ed313b51e3e24786370f1d0e5648d88eb0f1a123c3308395081e12b438784e515251c3e2ec870e923723ac3c686d51256246a4a3c8f31e0d24ae2e8929e92370e542e888eb0f1a123c33086d50c6e246c3508f010f761154528491b89ca0e5247fc40d11e71ee43db87731d4a48cc23748eb8f1a123c33086d50c6e23ac52085d911e613946638ae091e7046c5e148eb8ba21e3424786610daa18dc66388eb09ca2b923ebc6430fad23ae2e8878d0daa18dc1ca848f199121ce8bb852a8f1f1764664478d8daa18dc3c78641095a103c86b812f10e613945e488eb0c8623cc53985d10f1a410a479c6430bb232b428181d1081e46c478380f50f724ccc21d48eb8f1e103c32090d7025e139436a8873195a140c94d8a7903a2115459392430b0648fa439c40f0c82435c09786371476176427292cf2561139632084e48f1f1b5408d8395045a21cc3c785d90c8618dc6649279092e141c7698a0490e718dc51d93290bb24ac23c7ca7314c6174424b91f88f1b126452a470f8c6e074438186a08dab020420786d5091e19842568a1f15c619f431b86a124aa1c0e3c68f01052e0a4407a8627266210ea36aca1f045a2f2a354c2d91719139695c840f088a4ada1cac0810236287c1ca8bc9153a139435485d10daa2bfc57246d594f22a0456446818b0a2782272ca9d0c6a29b45d38ac123ee46e21cac0810c6a046c0598bab092e0e54549926324222b821cac08102362eac24b812f056e081c25386350cbe17443508cd10ed20e44245886b081612c4944408191fe287c5f08a1f01022a52116c12f188e04bc01384a7115a105c090c4cf0746122a040c6812402125c50f867d0c6e046c97f86830e0602045e387c91e0643a408f8b688103287c33e870325fe04dc84e820715c623ac0e88637092e1f3c3cb8873065a0c8c19487c90f423c0c33487230e1e141c66885ad100a08b42f480c501021ac435b86d50e6e1d8c1ca83f5096643a42728121052d1c0e24b863725fe2b9c5e786a10ed21c0c4a34683825e2da2340d201092e287c33e863702364bfc3c78681148a23cc53b4681943e19f431b811b25fe480424b87c91e0619a439187570fb61e3c3408bff15be2f1c25990e9023e246a340c637143e046c97f867d2402125c3e487a11e061d5c3ed878f18024a844758b5b15622dcc34190e90d0246e42f2811f054215d42b681c5188d23ae24b8637255205c40e88ac68f1f04bc25392aa8cfb17642e88a9082371e3c059811b14f629a45c78acb17a2175432f863525be2ebc248840d05b24a14941811f040e24ac47586190c9d046e55d8a690f1e02cc08d84970cfa28fc88580fb11dd19f653480b30f1e046c24b92df0cfa2b4488580fb126519f699184970c6a17543ab87c90f721e8416c928525724a0c5c6811f053a081c82186510c32186c32285750b5a23ac2f28bb90d1e113c2b8411b82364b7c995411b94ca2e5c57c86350cfa1b4495c810f123a065408d4a698f1e23fe05988ed943e2fb23c7ca6911fe4b7c3c78bb10c6e2d9c53e8a3d14de174424887d10eae1a843b687b91e02479407d88ec96cf1e3c53488ff25be4b245668a818c6e17649084a698f1e2e4247fd2df0f1e2ec450f8b93176a3d6c95682d9143e2f7454085070ba218dc9429283023e081c475c67d0f921de43d0846f240616b23c7d2df016629a45b388ff0f1e125c521910b01f623ac52c8aff892e18dc9718757243214948664a9b819a0fd247fca6916ce125c31b85d905b22aec47f921125be4a14941811f040e46cc56e48ff8bb2125c96f863715fe23fc54f86a10ed21c0c48148ff8bb22a6c47f80fb176d2d9e534849725be18dc50f92c116ce29145488a770ba223ce35087690e0623ca5b3ca1f25be4b0453484970c6e176490686a10ed22d9c571520d943e4b7c5e551b38bb2125c31b865f0cfa1f243bc87a12642179434784b122324be40ca8928a2ef1e5c8d94f2f89aa1a22534d2df14d2480255dd0f709aa0b2c34a868b259a049c0958075213a45dc95c93091002112c10c80bf0c6200540d0867302163cbc0b14a6985b2) (ReplayFast.packedGroup 6 0x4c648c8870d0d2a43228e0c8312569432686491c0a01b1904806533b95a200a299cc1d1105942168428d2aa667083c15b53318bea15aa7e4c0151f914cbe0e7882ca65b1784791532b8bea2262994c5e10a8d4c8e06b81aa85a70f94169532189ae1a32946c18525194c5e20b8bb48fc71f8c68442ef8cae0bba0ccc4dd03314c3e0dd8f9e940f190c2ec8a06a61b19042528676a33712cc8cd51f1894612ac09a475386120e5c3a9832e812300e40484f8580863dda775d1f1056d383e023810502660aca6c7c3e51f0904fe09f8e0f1b1d031611180c51dd54c26256843a827f04fc6c7530382d6032c360530182224c5c30352f9a5f2391473c81f91cb54be697c81ff03f6393297cce3f03fa38d2973c69505a21a3296cc32700b94b3e31c849f0ead4b0e00b80629b1f363c09c8d889c1f04f470752bba5864aec51852c9944627a40e889dea58b072c0e68ad4a5874b0c510857714514b0e2bf858517c94aee5f6857b17e94ae62c38beca56f3c740fb52b3892626c2958c3dd22b14ab60e0855f03ed4aae23481348807029c05d8402a5533e5484e4ccb999632ca0f1c53b03c53cae1298f2b0f654a7e08c8d70a013036c8045289807a07840ed927f8bc2151293dc5df15ad2c1e06b817b035d26f628585910a8d261601d810a9263035c0d7479f8aa6459437d879f0b19241681b834d0017001400581e491ab235458389050322261246ac8d5137a063c49848d5832a064c46a527984ce3e1c75f526d8baa17c2901c31d0916121c936854891131774901482d9112186441648899112192a93ac3bf07e9078e02581e2a4d707cc0ed435b8a2a0d6c2b750e18c6e438430c8617236d0c76317848709160c7497a526387ba0e82660c63509423302929c059056603bc01452438aae154c744523f945a48f62e98a00a467175c5bc5231842a08340405227829e04d201bc3ab006d48861e3830b069548660738167024548460ba8112a41b170c7c152038a1a17226a0c2bb1a8148062899056a3ef125c88551f589321d5a8f6c4a72619479608c8cf48d5b1ab4325409b8bc2026c2a550578bbe415a019c569164d00b601680328f67094c3d951c18d2a4b124edc5d113b527d625389f4a373174499047fd8d361ff289dc5d1227500be062802e99a3128c6684a77894e29da7acc5e11eb1464e31d9192917b014445e46f98aae0f2c37c81ec845346e4113c663044e08a493f51b98eae1a843978f0124ea0ba288bc637222d422e31c908aa3670a0413f80bea35b124c35051a19df62be28bbc03b00c545ae024833ca28b083415a50c985fa0b4e13390c885a30b4c16880bea267064c24d84e2a23f2fec2e98b7c9c73022471c50d7807e019282fc0450092056a778c0a91de1415603a80790915410e08a82a6952301d403980a3015a2a42048c0cf012140c62a685470a1e0cf27f6c4912431332e08c8cca9fcb06948134fc7881a10aa5cbc4ad172e00a27acc51103ae151a759c0a91c2d35160b1815f01d642e269fc02902560aca668c4c120bd332619984130875331e03a8077056d325e732911f1c6d2ffe26c823f25192f7615682a294ef04b453b4bd19f6612225e3c26104ce17225adc50d0a8e2d6c5e1c04b0a892efe0188c969777008c8184bb98c6a34fa5dac31b07412ec631d8d44953b09bc0fb4121894e107c0968121094e2a7424383a3025a3b725d7c129090d2e5e080812b25ad2e4e2ed8230922712644894aff95fe33f25c1c27704552dce1b28d3296cf10f476b4b5b8a1a17347b58546965b11043184aff95fe348a593c27103ed06de32181b6963f0654587c499161d2aee55d92c2961f0fb42744b098ba64c0257fc1f91a1d2be6024810a95c3045c2284adf96820fb45bf4ad7895645b2568c0ed0c6129c65388d22957705fc0ae4a9d894e1212548c1af02b52a06981849720a929f6044815e94ef107c2434a7183fa343a537c21310b22952536caaf07da2a8a52ac50d0bbe084c2e485cd07be18fc1d0831b14a929a622c85a094ab084c94190ad1f8e0ac2528c2c71fc929262ef8a41895640ea51fd221246128ee7698a0c944b103424884e0943f141c8994a0783a249aa4fac12f091508b61168453010122ce4598a5e93b7141c2d549398af22fd2495c4931e9d23ce2c1858513ed1dd600a810b204d19f6248849d16ad08b633e808114b208b44958bc90eea23cc49c8add17fa489c5e248f3952e190c47949398c6e24e40e892e3092247b44a3c643179924e65728ac50c861244326845923411dd60408bab174629ac55e864303a21dd4759492ba2960202479ca4314ea12448e047758b06116459046d58cba197c5d341c58656071233ec6d50cfa02043c78ba908b21dd45e38b3d09224c3a3bac0810f1e11643ba48ed85963fb2459c1cd14051e3e26088ac87ef3d741fb477597962cfc19487750f1b2a540e88ae28eeb2c3c0ea46d588b60202272c72322d513868fa87c8896f12dc2488493169d12de5c5849d16b511c616e8127056507161948b1e82370c9c2c3911c81670b6c95d82b08103020408d80b317a5046e04080b3038a046c247822d1775046e0598081038a287c5f4863502362fac52c8cc8823713940598a1f010207145f4811b172e2fac321822d1776103447641c5810202cc1168b5501661e3436a8a59045a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7e05380150efa3252087d385192a1e7c0538ff503e6043c6bf83091ade07fc7e08d688f3f029c05c936d03ed1cee12f83968b1b00146b683530a9e437a1cbd1791ae50c2606c826303ee1df46b180071ace07a46bf8017005600f401f936b1ae20a646b990091aea35fc6bd8367000e359c065805101b2019c1bc8d7707820c1c85587410e8a1d0c39d877f04ae0cbc6b68e0522d24bd41d38d7d08d23e72146c3bf06120e5a003c0070f3e35dc1468d7f1d9e35a42c687d9a01235ea3cfc0d706f2019a01bcd6b051a35fc06b80371b021f646b78faf00ce1df46b4835f007e07ec9b5879e806f35ac01b8d6f0fb30a346bf81fd000f0a346bf80d72012019c7678d7b06f235a40038d76806f099c06b858b0515001e01b9388800705cc02880010d761a8c37a800703dd000600080030fb13ba6066824b04de09ac6b58d6d184e30ac6b48f471dd23eda0f4c16902d607a27bec3c31ef94e2e1bd856121520d729c3c05701b202fa12bc06f04ae1aea7ccc24f04aa35bc7cc8d6ca1630c4c85850ab869a42ac2a785551b0235ac593936d802a1df2956c0cd06c21d8467e52059d924812766c1691d9948160658055077e01c47fb8d6f22ce4db435d816d02d23b346be51678496093412782531ada35ac9568d809d930d846ba803f06be0192074c1f9036a093c1e08055019a02ac1f283df1afa35e403880e91ace05b48b386bb0aaa1d0c6bf922106c23b246ba40e9a716488407487469d870d342aa8d7e8f3b30a40e18c608b170bdc6b84037860e4e2c1e0834b0a4a0c1c3a0873b006e162c6bc458d83fe32547618d6e8b171d1c3ce938b192a162c76183df1ade16342a88d810aaa35ac138805b0e86331c1e08055019a4e1c64a80d7017e05940be86bb04a235ca7b4d20506993b0e6b8858b04ce035c761458b80c235d4183938b1b0201fc2a890ab1ade1d1c7d7879d26d6162c3248f691ae14e3606683f8a7170d8464a938980c235d29c3c54f00e235e40378d6d00fe1f546c04fb7843a3eda9c2cd6327070a746b8526d879e0d42902d2050b1945e614c8d709e3301bc8bc4ecd888a358a615c1fd03f235fc6b48c95184e3b346bd4c2780fe35fc3898c948f674e0c3b0472b819205b40f242bd857a35b47a386fb0e5617c42d285a91af2120477742bd87c2062402b90b501ae359c0b482bc8f630f3c1e88d770b1f110c6be41e58aa607f40f2806f00da35b41578d6483cb093c02981e50d7e1abc0d981b90f02086c6b685f1055e1694623444f8be216941d142bd889e358a0f4cd73053e358a03fc253019a0f0402a8365270a0af43d981fd03fe32546b88d6b1ad23b3c14c8d671ae605ac2c790ab060a001418586c100fe35e439584dd03d235f42d292f48b1f4e1415e87b303fe35a464a8d711d9e359c0fe8d6b053235cc0b580cd04a609ec10d83c100aa1d1c3a187810d7607a403785a5054235b215ec2bd03fa07fc64a8d711ad635a476782991ace0b8c6b942bda70a15441b28253019a0f0402a8c27185609e43d8834d0e8e1d0c3ce87810ec216342c781e90be649b454d83f90932445c3e487db0f42421c35d82bd096a3c623d8c253019a4e1413c855106ca0f0402a800506a21d1c3a1879d0f021d8435d858f0be649b454d83f9057a12d424c87b0a70b15441b283c10e2a4e0e3a18350a52b11146be52758aae0c1c1e7835286df0dbc1a4509f8112058a7fcd1a9213e4a52712c4dd1c4937562ec85d714c104fe09f8dd498c310fc3184c5d98c231741da8c2c924b23f44924baf894e2eba6ffd0bf1bfd38167fc8e05076235ea7fcc3b5075635e27aec9151e6b03ec55646bd8c7e1af2686c01706b90d0e025834299fb0eac93a4cfb9eba0fd267bd0df21ba091a672c2ad054932ce31e82ad182d002679a88bd00120d2a64fcd3b1a1e07ec67e4a719956327c0fe8c9a93df29c469d48fd9ff223f44bd494983f6342a464c8db119123760fd8ce491b7236c0ca81911291236e4f7818f129d232646e88db0326232203ac4d900ea02fa658ccb3198607f465847e38fc6343467b8d0d19f54e0606d91769a1b1f8c0ff81fb1a1933de0fe8cf6a6ff176c117537d81b24dee01f8062a6f303640335377881a246e2e9891a86db0db42a2537581ee2eda7dec4ab1f792f4631a9280815b01cc03b870080eb02c4056807900ea2f429b9c07300ee19b41234de78442087c6f351d78936475a9b8cfe30b954dbe2ba9122a6db1d0c9104d538aaa354a9b5cd690a4a35d215cc07700ea0b6415c536980ea0ada9b3c74306994cc628993309f8716140e78fc31ead4d9632f85d309421d5a9b1c23504ca0adc0c180bea6c3199c997c585265d20964128244a6bf1434012821320ae3f7415b83df02660e829aec07700f23f726a7c5e10672353a9adc21301064d6612380d3011d4d5e2688688a6ab126c3ab513b865644ea7e9cfd3157d497e06b8fa49fa70cac5584acb8bae20b251ec9e51596073451e4a7b80963f4c1a04a17a4be285c53d53538c4e0a429a8c63f0c7a168a897d1b3225d4ce62ec9338a69f084c84e534d849e07aa9a5c0dd04914d264d480fb12f14d1e5cc8577173d4d160698162a6870d649a0c63f0c7a4aea795c0cd1e5544fe1ca83930b5e189489f43958ba60e4c2498394a67f43dc1698898a67b05fc87b50c98596) (ReplayFast.packedGroup 6 0xf341e38d811afa35e424083a90b7e18c2000c10f003e002c6c08f99000235f412b80191ad6106c6bb86d71ac6014404f801302d21aec64a874306fd002e009800b1ade3bcc64a400b883635dc00c8d6b0aae00046be801f04ae1b5c6b1809f1856002c0b4810e803f00646b5841b1aee1b5c6b1809f003e025c1348d810aae000c6b9826504d635bc6b68c2b1dd23d1c6bd86fb0e920f2c93a8d791d7235d204bc0191ad6106c6bb86d71ac6038c04b82c31ade099c13081131b0235b43648557006d09a636b8d63013e038c139826d1ae635b40b98f9a803f00046be8ef91aca1b5c6b1809f01c612046bc8071003e09a46c082731ae605cc3514269803e3be46b280011afa12046bc8469003235ac20d8d770dae358c04f855700063e5c6b985a904d635b200fc0011afa1b5c6b180e3012e0b0c6b7826704c2044c6c08d6d0d861d4477c8d65083635dc23484810f6a35e200cc01904c635bc16186d71ac609bc6b9817304d235b40378ec2803300046be86d71ac6027c0718257003236047cc86a302e60e5a00cc019192a3be46b280f1083635dc36b8023185207dc318855b1afe0c2403f8d6e803300046be8019003e00cc6bd83d7017e036c64a42578032007c01980c1089202fc1eb8d7a800300046b5825704de1b5c6b181751df2359404f80e30b1a1a8c0378ecc8b1b008c376854f03ed095e6b9841b1aee038c36b8d6324221b2c3a486c5000235ac0ba8051013e1b1c35182570b191b1e77c8d6501e230a41618d6f04c64adc2a786ec80031ca46b7841b1aee1b6c6c085570d8e1b5c6b18175013e038c37680010d451b1e36b8d6301c609846b686c724211b6e3948d6f0dae358c0ba809f01c6099c36d86a31f333be46b280251f311ca636b8d6302ea106c6bb8051013e004c1618c95000e359c39486c10e920dfe1bf80648e5301bc6b68ef91aca1b5c6b180e3055e35cc39492109f3301bc0388d6d1af20f7c2e181330751002e81b800b06a53be636b811f1df11bb620d8d770dae358c0718019003e00cc0608449017e35ec1eb83d31afa1bb46bc4f7d81b6110c6bd83c31af93b361578d6c88371b5c6b1809f01c6106c1de83e107b60f546be8d791af605d403884490d45106e0098ecd083635ec8c38c948837163c22480251d9a0d742a7841b0dae358c04f80e3185205d41e186a30002092c6b54ecd86f23252363c6c70de13b0e04f80e30d451b5e36b87559ae60a6c6b8473b806607f47668d6e8db7006400f80330182112405f83d91af51b5e07790708497159c318409f813e092c39d8d8084ab3b2464a424b8496027c0118c29083607dc092c5650c61027e125801f006635ac1278d6f1d9a35ac12e8d8107be35e41f18d7706160f946be80191efa35ec12a8d6d049e35bc12d8d73013e038c1578d6508d6049436b86db0e861d541b58d75192a40747648ec29efb09746c0803307b23e627b4c16d1ef93d4e13380bf05160f9487b4f33878a097c35d4eef9aee3bbc2a8838d1afd3bbe6bb830707820d7c1a687430ec21f122c5cd751aee0c1c1e0805500f20d7c224803307ba3bbc6c0858b1ace325402b80d9270e3e2c7ca82651ad635b46b9855702d64d9c12b458b80660374278858b035d3bbe01983dd04ce3b369c38c94897712ec75e47d387c600cc1338cc7270d1c9612780c902d206d40f586f71e661dfc2218d7d0786455c26e8f1900e235b46bc85c31dde12ee23484ba8d7f153c2aa8d7f071a1f4a00ecd6b036a35dc00e86fb0dea3ccc3a483cf04ba155c02980071ace49d41a98d75000a00fc3928d7d201235ec2248ecd0d7d1c960038d6702da1aec060806283db099c7a94187917a0d2a0b7c0330496094c9c38d6e813307ec0fe8d691d9635ba01bcf330de100ce0f68d7b00660f0c6be8037088635da019c187192a02640f68d7b089200dc6bb80331ad6059405383791f4a4de46b4816f1add02660f68d7b089200cc6b5806d013235940c081831ac6000c6b944498196043a0c3c54f006e35dc64a8379006e35dc05d80a725860d7201bcc95006e11220bdc3611fc100de0f68d7b078200dc6b181811aca01b40b280331ad6014c0bd8d670196061c6b9825b0d761d0c1bfc35f071a0e0c6bf8fbf1ae900de0f68d7b006e359c06583c1006635ac0298165014e32543928d7303063594036837f1ed21aec3a1835106be019a7b4c37f03da35ec01b8d670e4a35cc0c48d7d09ba0f040658c95006635ac0b280bb04ba09541278d811ada35bc7b4835f07060d446ba87450e861dfc3b084bd07e619e49068e049ed34de464a437f992a00cc6b580a706fd1c960f68d7b006e359c1e080cb192a00cc6b580a704b6000c1bfc5551fea35fa01bc033006e32520f6c1ed1ade402c64a41ed8e4a35fc64a80071ace00cc6b5816503fa093c064840306be0ddc1bf8d771aea15541838905069e07b2392cc9507161126053806683db027c0198d6b0aaa07b2161c0c9021f359c0038c9480674e0c64a80a71fea00cc6c0810f014e35fc1618d770aa23da2161c03301721e740fb83090ace35bc6b88d8104a6001c6b3810f02ca30a414c8d730c620b8c3de87110e4a0b0c33d84491af91e7e2b081f68067043c05380b90f3e07dc019854f0abe35dc64a8f699afe1df4033803d007e0d7c6ba936b20120c1c6bd83c11ed1)) (q (ReplayFast.packedGroup 6 0x1c6b3873b049e06cc00440e980fe35dc0018d7f198e001c6b3816f1ad6155407480a90156030406c80db0e7635bc6bd8009049e0f041b281b384ae467c48240e980fe35dc0018d7f02de35ac2aa801f1b02331c0038d6700ae00cc07181b31add038e6b5807f003e36040018d7f198e015c01981fd01c602fc1ec80e91af5038e0018d7f03fa01fc6bb8555003e36040038d6704da09cc6b68d7301c63d1a0dcc07f1aee007c6c080031afe331c0038d6700ae00cc0d9c00b04ce09a46bd80bf1af211241e0836507ca0c2c6be834d09ba1d0c3b083f3217e061e01f877c82df007c6c080071ace09c486f8b2721a607a46b680151ad21df4037807f1aee01540018d7f0182036406d8d6f1af6093410e81ff07821aba03fc01f1b0205bc03f8d6b0f3a2c9a03fc0031afe007c6c087d31ade061c6b481ff00fe1d8437a824f2355061e01e837900c901fe0b780031afe007c6c087d31ade01fc06d8d7b05860f8c0c3837906b905be0018d7f003e36043e98d6f00fe036c6bd82c3198e015c000854f0ad235ac12781fd02de1c5438c86f50ec607ac0d981b51ad200f40148187861a0c546ba8d7906ce33f20b7c16f1ada007c6c087d31ade000c6bf85691ad607f4127854f00fe036c6bd82c3000e359c0c382791ac6086c0dc87251ad106e601e8f6a82df007c6c087d31ade000c6bf85691ad607f4127854f00fe0b0c0038d671e8e1bd438a81871ac605a47be8f1880ff007c6c083e3198e015c019807f017d038e37a87150f7901fe0038d67003e36041398d7304da35b43e98d6f000635fc1388d6b03fa1ef438a86f51e59007e0018d7f00fe15446bb85531ad6153c07180a9003d038e0018d7f00fe153c2a88d770aa635ac1bc809d80c642a4686407f80fe1f6204cc2530d7501fe04c8d77000635fc03f8d6f26f202646bb80031afe01fc6b783650892001c6b383831aea082c77787431afa1d842c58cfd1af102660018d7f013a02ac1ea83db1af635e40718d6f01320d5c765937b1aea42fc975936b06ce2c6a04cc09d000635fc0718d6f02de0de404c90a91ad505be51483db1af20f546bd80ab000635fc1ab8ecb26f64dac85f92eb13f9038e04e83db1af201c40038d6707c235f40b683d51af6137422483bd0156094c0718a2910660d5c353937b217d038e13a80ab017a000c6bf81fd03fe35ac6b480e306ae3e9204ec0031afe331c02b8001013a05bc6b781fd03fe35ac6b4803d037600a41868319251105be04e80031afe331c0b780071ace015c01980d91f2a4e1c7c58d6d04ca35ac03781b91ae6014c04c816b06ee35ec0f784490dea3cca04eccc7006602746b581c11ade03647c541c1813a35ac0038d6722f235cc0b582e3201235ec1e28d7b106a20cc795409d998e05bc0038d67013a35f40b681c11ae607946b782c303da1ef20f2c09d1afa07046b9867b000e359c0b683d1198e05bc02b803301b23e546b68f471e321bdc224877f1af60ddc7c4840683830f440018d7f198e001c6b380330e5635bc1329386813b331c0b780071ace070404e816b02ce35cc15e8d648383000c6bf8cc702de001c6b381c11ade0b0c0f687bd1ae61ec40f241ed80a6331c02b80010e2a1c4437a903503d645946bc81b31ad20c5401e80288383331c0b78057006603647ca93871ada09946b98f470dee1c9c15f82e11e8e1bcc7a681b90412086c1424187800e359c3de87548013093c1e083650aaa4e343b087430dea3f7a001c0031b0200246bb837b0692005c0324009800636047fb8d6f22ce40246bd8449000e359c12a8d6302d201441e0838d00124a7c86b87131aea35a41b081870d761d0c0f6820b0d7e35aa0c3c06f105235b40fc8d6b003b157c86f4009800e359c12a8d63201235ec2248ff71ade459c1c683c102d2061c00e8008830f3fdc6b7916704aa358c8048d7b0782001c6b3816908920e340028187003b0d8486b8d7480073fdc6b780031aee40246bd81c11ad630ac00e4003a01235ec1e28ff71ade459c22482551ac60dec1a58d6b06de01bc038806d1ada35e46b290910a9e000c1578d7286df163c8048d7b08920f1412a8d6300a23fdc6b79167000e359c0b486c10f060dec26e86a706de12ec6bc436fa01235ec86b90be869730a418b938a84ab09546bd838b0613036c0334255a52a111c1e182551ade40746ba8257089235dc1b083070e7e0d2a134c3df04ce4e1a12acc2904aa35dc1bd806700ca02ac22680170f8d095612a8d75007e3f5212bc0071ace137494a425587820d841838d71000e359c14d8d7306961d14393902c84170f041b08fb883830e340038d67240a35e41e08ff700ce01940f68d6f015202ac00a80170e8e094c0fb87810a9e113a00ecd7700fe35fc1c681c1184e00746b441c180fe35fc1c681c10e2a1d0c0f6c3c100ce3f5c03280a91aea00541b0830703ee153c1a641c1800e359c3de8396821f001c6b383c107ca35f476484dd271903a66bb8d6b021e35a40748d8100fe32546bf838d0039043e127805508920ef46138d8107be0f946bc8d7d00e20c2c12a8f3902da043a074c0e91929038e6b782c307c60f6c6c08d7903ee06ec0e08d691ada07fc105409f8a1a152a04bc30d06dd007e3ce81f68033177c124400b81c207b2000cc29004a106c6bb8ef91aca03c400083bd079e) (ReplayFast.packedGroup 6 0x15e428292d89d73191c2598f089d6b1c6c1df4ead861a35bc1ae484f8c6a213a733c2ad1bb521861748f670e5e18744304e418bea40a271ec6450afe192a719c5930fc938465d185d316990efe3c3872f032a0efc7884dd38b421f9a6a0c50b03d90efe6a084e2818f031c1df4db787be0e824bac2e712ea3d5a492c5d3155d23f647e8925135603dc56049238bf240a21bacf591ded0db61ba836c8f973cf415243bf875a0efc3e54141892a050437086dd1e023c0c66948fba21603ec46847b3893e03f493087b291a7127c98340f991a64d2407c80f7157d234e49188d301fa23ea13ec27d1285363e24c84a11371360624d92d0869703dc24f834b0c521c726bfc59d0cb535f64ce920916a135ee368811c9af32c2c2e88b12960724d42e8893e925b115c2d1490192022c0c4db818f125935de497890303262342681cbe11a06272a6bad149090935ce4e08ad3173247745f64d71823e41da6b7c4d521791f1e2eb87c68383037c0e04baf82ee2eba54dc3c5153504860118120845b147c1164d6d893e4172146c3ab051913de02b84f682f70f040bd4d6b89b60d220f1c1bf03c535a61e990929acf0f7c906413982724862265c6930995359625290629ac70e249c0441b8292106a694c5dd1fd51856330861497ff0f745ff4d178c764b8a0b8c5d702e11be631c91c884bb097437c41218026048268ac5d71db520162ec88049a0f17648354d058ba2465267ec50f22c12c262488b0899c712448744ca5894e477a64ac0d1205d30ae31a863b158d30a60238f12984f0114187833e975f097c7ba4005830a03ac0a8800485e70bcc33b4a2589023b52480c901032206544c04901a332240250ec499065642124a4ce111e35251e25884ea9273147c2cd490583ee4374288854691bb1934325861f228522f671986591c591fc63f8921f1db120d6285916f1f1e15aa419c1f3038d20a631c90e48fb31e4c28185288fa7351412447c7893a485a1a5c63906951ef607c86ac8f6b18fc8c541c187b207023d9c0fd093e05023d8cbf50bce2fea062c1f901891e762698bae8f0b01f42508ead04611dfe0e581cd15a51d5631e93170c611cfe2e685c704da182a39dc4390b1d1cae06e81ae8e53085c0e34725893649ba137c2a5054e09bc95b47198a0a0dba388c63920d11bee78e8b268def0b2c169c2d321ed027e2ee809e8de7073c36d43f587820fd236dc63b0f9e19a43cb87230db51bb62ec81d10f261c6c36dd3530a551b5e281861922261722365c63b266d1b1e24b863b21f91afe25681628d474284590832716991a1e24c924e82170e1c1ff400f8d7e057c097812b02c61d34343800f08a6042a343cfdb0d461a1c3638671204233ba363c6bf02be04bc1f28163055e1b1c2898cad0b9a1b268c083a08d8f1a1c6c746bf894e12ac3a646a383120f9476890b526d1132e26585ff0d110b4e34a82ff05fa0b4c34545a99a920eb46a3458f809246041a0458d80f6087c64b458b815247ba2c1c0d1012514b624f8d2889ef035c89844bd87a60e8225dc15f00820572237c04700860582227c6a10c3e14a2224c0eb0269106e075817902690f8625987848797123c25990d508dd03a607483cb0b0628721e5c93917d90d3e0e7834f052d0f1e01e8064875341942a443978bbe084c123438b8f261c6c89e852a86ff35844a48d1a86ef0ddc1bf8ce31a0e1374682437f91ba07ec68b84dd1a290dde6ad8cf509ba357a077cb69213a0b1407790df05510dbe195805c86cb187c75a43578a16164c972434fa21a14b21a4c349128d0d2e24f834a869b0a84154434b81f241a21a4d14b17650c1626b8ae08587009400b8104857f0afc07c80fb12ed0afe4d380f715790af603c83dd218d06ce0d98db71b3208746d8427d939603dc571427980a201546e942698cda0bf212bcb590bae2ef212acbd709662fda104cb270b9107be34d9072816f18f434c912323fe0a9417e80b7165907b62f0854a83d7177410b912d1fd507a62ef82130b99079633086391449070613990ca837303ac9134099819202620d9c1b31cce088472041b38446087c71e416f8cde058a087c0cb1fdd03a627b8ca5167d038e088860b07be173203fc0010067034c11a90c4803f2ed4318400988ba0ab2003c4dd0979001623b813480070bac1584001992a03a42a78001000606e46b74003800203a42a7807f1aee007c6c080031afe331c02b8033000a35ec1ec8ebb017e35d4138826d06c60c1c6b58d6d03fa0d3c7a34005800203a42a7807f1aee007c6c080031afe331c02b803307820d940718271017e0f7c0878d790ec20c2c9b3400181d2153c03f8d77003e36040018d7f198e015c0008c2901b2036c6b78d7b07820d940048d6b000a07fc6b4803d037600a409290b1060a0c6c6ba834d1af21d0c956400581d2000c6bf80d91ade036c6bd807f1aee0d941e0854f000a358c12b8006800b000c6bf80d91ade036c6bd807f1aee0d941e080e90a9e0014003c7b327190016074801f1b0200246b5856501b635ec06c8d6f0182153c03f8d77000635fc0038d671852136c26e8d7d000a09446b98ea70e9900160b48365078201540b78f3b0d7200141a6416f82d20d941e0871104fa065445e8350801301fc6bb80031afe036c6bd8365078203646b780c1015602a4074854f198e))) (q (q (ReplayFast.packedGroup 6 0x36e63248ad31b7223ca705c3e5206536e649a8d7308aa2e62300c6010bfe02fa6b9c497241d329e24c8497168d2f460c98d110dc21b3c08e4b3d8cba3c7a594c65d0cbe2faa591c0f712692c6e3248d72883310644754a4d85761b5a4abc9570942293258ccb3b0a0e287676989f68bf31a6c0d283008bef17dc2fc80be87b717dc8ad83db2051262689a82a8930f18dc879483f859643dc8e08898886345042394177943a115c0bb8431131a128458e4431886205dc59f898d15464dd448747cda6021a2a3c8c7910f4246e2332c6650942126c58c4665931212644c345e38bea1a3a0d4c0ab017606a2218c665167a2c6a0bbc177059645c450e84ad0c821a5433b883f0bc61f3459181630202040c2188b3096470b2c8b886950342066c87b8feb112b135405f47cd8f9a382c76447cd83421f3486d8196907f05dc50e84ad0c821a5433b883f1d9208dc941483f82ee0b2c0d0819b21ee3f9c357c83f25050ec61d883ab8d5e0eb41d58db88d5f3a041da8dba8b5316a444a83ab076a329a1d8cdbd1d1a0ec474143f1849a392a0bbca1d08ae28740bb8b3315d6243c5278b2908a62cac1f8849916390fc631b8b2287d3144c656417795d6086c50e8b33167e243c55184531656065431b887510f213ac59e8b1d265e12645e88f4f1a42446412883f107d205dc3574f8b9f5a090a705c0331c1500260048f8a907f002441f4f2d80123cb21bdc00906f51bde00486f69e73002479c4c29801230a21bac00906e9415e00490c8838300240e042d380120b4a0f5c00903d50ea600483a8857b002415e44e78012139a475c00911d51c5e0048716a06f0024858400b8012002a7a9c0091ea540d60049362a067002489750218012419203ac00900e93f8600492a89fbf002499f4fa180124b9a7a6c00923650b4600482d09a7f002469f4b9780122e5a528c00914a13b8e004912c9da300248984ec3801242d262fc00918bd3ad60049032833b00240ce4d2b80123b8a664c0091da132960048fa0817f002405f43fd80120ff2014c00900511056004841495d3047c7614a1d964213ac50e8b33167a2ba250ec45b14392ede16c92830b6e1c32483c32b120d28768a58b33143a2cfa59ec5d716392cd62e88b3a965317645274b2389d64c92574cb2b121e1b1c5514a1d963a2cac47987988c37438c30d92508f3312741958a1d0c32186c3cc805c95771f1c695498b8ba24b42486c7c7219919962eb8b328b7f0ce48a6843a812b02548948043013d13ae32e8b4109d6197c59d44eb9fbe13444868fdf0d2216fc2758b21154619943118621131a03f488041c59646071459a490d921a13ac233490d9fbe184634984c5238916fe4358ca50b7a2162275cfdf082212945db843b0c220ce427584d11aca32b42df91628c2333242758fdf176e2ca2275c65f121a3f7c5db84a51fc22b7422986110d222ba407b898b025e2aec27546118cbe185c59e86111e0d33267ef84110c823324286863099933f7c20884a5176e10ec19f830f09a23592598cfbb0c61184632f8b311fbe10442528bb708760c7c33286630c221ee43dd87931e9a113a594c0090822129421d90fb0c82332419c92a7005218c4099831c95d33f84332865f0c462ba44868b291d6a2b725dbc457176d3eee0048fba976f03d47ef84110c8213446b29021176e40b62898630976f199432f866315ba2edc59e502189a2458c3ea9282a01717d49004fef898a42ba7f5c2db0bfa1a2a7f0c6611fb62c927efc66116493f6e26890f69fab13448c84eb59d6a0a4a7dfc5df0ced3ee6004885920da083c1bd4d2d81ba34b2651c1f30ad916a62d48ca28d5b185c31086ac80b7175c7cc40598ba6441a004c00900b601647dbc2c505513ea60fc8c109f4b33a469c84dd1a6d21de2ef85c88fdf0b14180401b894a4202004c7ef0036002443b4f9d88d20e827cdc5e120193e6633091ac9f2b178456b4a1d8bae28727c7c43915f129f60d08a7c9f170dec7c4c217056d299e0248a668def0b2c8b886f69efb437c15146f98df20a4c311862920f9349e3338d269eeb143c79183330a9528f628881bb0a8d285e50b8a3c9e9b44445fd4f4991e631fa795c3c51e5523ce7a488f3166616245104f49967e4ae45184d97843a365a718c09d078d362e03580711b1511f623e83dd1769364e71883b51b252a5e54b8277162d17ce1e282530be53d1e13b8a949e7b01bc03580711b553cce1838f329e734afc7d44f3380aa0f3c7a44f2d8c620dee20f841d0051027601e877d0152434c1c181bb013a157c2b29288813b0dec04e8f2c86f700f43be80a921a606ec1bd81e09e5b00f43be80a921a60e0c0dd856725113c6e4e285d313310fe61e283f89e333fcc05e840692471434491873e9e2707a41ef90569df3010c0f04ef7893248e2777c4ed07fd3ba633d88c68e03084c3804edb8c76127c07e91a495fb2bf45ed4d8f9b1e266424d8b6286f7164c27d409d86f64e2c2b08027013a02a40fb483f80ee20fa705c2cb05612a1602880531c15015e02b803b267527ae54289eb039a073c5234ed5a3b2127c24e899a91a30afc46880fd11f116e631785b90915379e6f380009d9b128c26184889d970a1473b440781c2101a3d8c7b1180136a6037806b1b513b2634a917c9d87344424d906e9d7717642eb8a5c8af3) (ReplayFast.packedGroup 6 0x17fc0f98ee325d6448404e866d0cea17847c28f05080a45347a880a701be0e8c6a2857f055a04d409f897691a74b542bec57d08aa15f422c88d317ae35cc506920f11c5234e2be82551b7218fc66385750a160d6422c8f6f22de4cc40f98ee325d6448404e81c9229a173c33a91cf0afe441a2c4cbf10ba62dc22bec57d1b7218fc663850b1ede16242079257106b43f4285857525d61514996905c8b1309542c4883501f647dc8a592da8b1328342c48b20906b238c2c4890e8aff134481243fb8bc240ea1bac93f0baa23c21b6c65d0cbe2fca12ac25508a609546dc836d0afe0fec5cf8ad917ee0dd42e785e116e22a3424e81cb1a2d0dd6321857f15b236e42ba893b01f6193c904837523622f044e1862f0a1a0724251812f24050fee1b6858904aa36e446985dd0bc220d41fd8aa2906b162412a8db918a20fee2ba8359106a13ec8b783fb1f193146590890f1682293c07d924691a70db46dc858904aa234c6288aa291a736e42ba850b06da162412a88d318a315d43f28359106a13ec8b783fb04e2437430448d39642243c5a080fb0c860dd6920854686db0db42be845904a90db612a845906ea0954324836d055a31442e7867511a606949488d4498a30dd46dc850b0c7e15d42a2804b20f642b419e436da5aa36e4285857518a20db42a24c5186ea36e4285863f18a1424e18890ac98a3331c02585750c623144831c1f31e71314683182a686eb36e41ba835718a128ae975837d14553146285863f198e15d41ac8f3903e645ba076c0ed15f128ae3f286750cda1f9c891850086db173c1b648d3946628344698952929b27e4250894c899b12744a543759b7215d43f285cf25aa0db65008a33141a12748fc425586da15f422a836d17ae192462883750afe2fdc56c8b9f20ce48244e18255178221f416282ac84ab2fdc12a88fe86eb331c2668a2b007a0db42be8db921260dc42a1853b0efa02ac053863f0aea3a9c86e84d9215e3bfc1ba5093899a28ac718836d1b7215d4694909298a30db46b984cd06da15f41c1836d099a28ac7188db90aea34a462882bb054528ae1b6857d099a0e0c6dc85750a9a173c1b68bd7228236e42ba854d0b9e1f9c1b68bd7145a197c51550e5804e4532842c5e106e913361b6857d08aa13341b6857d1b7242142ee90dca10b0db46b984cd210a0db4849d09306da15f46dc8cc70aea43947ac81d9229a494c15450e586da42ba849c2bb18a113362ba8db90fce42141b68649099a0ab484982bb05d61f8c6285093899a19241568db90aea0db42be87e7210a4274849833721ca0204857857f13862b649048b9ea1cb15d42f08f5901de4392857cbd7215d424e2ba87e7198e15242a6850f0a22178415480810432494c08480a9212531465198f93036d13361b685751b721f9c2be908517ae327c6288337099a42be04090ae899b17847ac90e5022a1332628cdb90aea0db43f3854d0546173c2f08081058a23240d68c5122794216894836d210a06ec54e8db90afa44b41b6908503762a74889857d0aea0e3c1b68db90c7e442c223826ea29b009400b8f230bc24392894c36d21be44a28a1c1f704c6090a8a0c57f260e2fda89ed30724a244c63228bf6a10b15d46dc87e706da437c31f9131153a008c2888f590c6246f420b9084a2630db4897d0df056128ae98392510c8a28aa896ccc71dc6045415251298c92427415650afa25a28325ebd0af0afe2e7c24b8bd6a227444c1b6837d0af9444e1b68db90aea44a40dd91129ae715fc49d8ad9173e35cc5eb512d93ce47744a951298a921444889c1f7200702a4801457d8afa27dc2bf8b368afb16242be8a2886db36e41b69113106b142c663857506b245bc0f9809d1dc643a441a8efe813b02742a45123888620d282ec63f198e15d42a2867520b9444e6dc850b222332b4886c64908cd442e22682a4a15f42bc5065107968a345a87ec50b067241da7b0c1f50c110db66dc850b198e15d48838f610bc20ffc1ba836d080a13ec8748ef09ec315d46dc910707fe43f42ee84051de24bca782c40501be43447b08f04a20f0f541ec84fa9e0b43447828404a1fb0ffc28585750fca15141b6833724d645ba874c63f0a1a3dba104d0df0411439666385751dc640842a250dd8c7e331c2ba850d1a523dbc1ba8631066e2d6c7b5931707be172286dc5d315b943560c98b0e885f10bc31850cda3b60912865c339204143261e390d70a99133615382a5147a2a7216fc2df099a1a32863c0f51f5943162e9839323c542fe07e87109f5b3eb443e50bd894619da85ac4a1168d11462078450971f12745c7479d882e1e7217fc19b05fd42c63178484a15f125c24e89faa157029c05584d8869b0b14040834ca1530b141a6cb69213a44d41a6509381260132842c081237d420632084110c6141f65598499159d41de32084150c61027604e838ea0e7121433986309afb35f4559506fa2a20e3a835c041049141a616a82d7017d1a063408a8aa0cb4d947cc899e8acf18bc2b38450a0c718bc226856ea0bb30a421d5059893e483a6dcc6491b7211644794db98c9236e42c288f314361154506909b1ae6238a7f5c2bb10fa2c923f0c7e10cfd3eb682c88709e3f43dc1f288989b73192447984591b711e162ed87849d1b0b1417f4db99b722f4a740c1f30add22b625988ad1779)) (q (ReplayFast.packedGroup 6 0x47de623918b1d45001615980050d19403e76b900ea3df17f42fd80bea3cf2d342ed8a6aa3ab475451048c9919238ba8f2c1cd2361478e2eb8b4ca3bf18bc2e351d58bae28028e6c9dd0bb628028e4c3a1108d46665ec8a94a17747245e94fc9a3aa2fea742d0bb1d093de613a91cc968f028c03141c5968e07126f2c6371ef137568cc8b7c97431f443e7876d0f2e14bc312850508562e826a9c3930c29339e7e483130a39332e2e485cb0a320e82225c44b05361a325ecc5db16f92dd67c68041072d2ce66658ce693b7354c4874603994e180c3dc87bb13b52c466f38de4927b18d45dc864d0c8a2dd449e8b111672244c5ec4b6f9baa2dba766c09d25a1298e3018ecc92b7256c24f849514c5256e4ad849112b947762eb8668a3b747549194b6f96de176c5454bcf8cba19845e751d9988e11248c5c0b9043246f266ad18b1529242666a8cc2920f2424483890aa393176453f45b58a363eec2da807722ad470609784a7083a0e7c245501f9756407c5d151ada36e2fb22e0c0a90156182a2dac1111f7617042da80af235946e67188b7294cb29942eb85d914a546de2eb8b7c97374d641214b47a36e46e45cd4a6594ca176c5a351bfa68e2ea28dcc32506522db28dbc32706522d3a8d9c9190bae24d25a9c49509362d4a8d8c637236d3cbe2fd8f2ea35b14648ab8edd0c15467e048815e90531984414519986562ea28cacebb150e176c5b5518b8bb22fb212ece9b1cc23a6412e8e94a30f1134153486d80f201cc1d8886ca2fb088454a4e0588863d2c6b24b9380fa2e4a50aca15145d31862ac8c609aaf11ac6ab4dff98c215ba20ccf6f083200a26fece051bfe37f21a0c025068145e650d83ed140133568f28cd49aa7354c497516780960cfa8a0d1411675354e1f689189a3712a481d4d139aa6344c2a88d1a81c7038c2e4516587fe32a28b0d1571d7e038c28c8edca2af17242e580791f75454602483409aa7154c6a941ab815202e40d5514d97722842203c23324250f561ea8406a02b038480a51439a6e34ec1b38d3096e72dcc69d4a1594060e4c50a5141a0c22d0289fc3ed16f9037e06f84049d27099c3034e8b9d1639742aa8e92a27b2a7415346d38da60472766cb89092a269a750c4a70f692d0e8108cac935b126424984a11359276e4ed8b43131d2aa64ad84a114a527d609784ab13ea3b341bd819d833a12ea4b7c96f09422aa24c9c4950926264a552c1771549102658784091d4143c603b807321e144ce312842aa25b0c94275431d894e04bc18e506580ee01cc12349db8ba6419212cce110ead003684389db207a096400651298c92168280ed14f203a09224b7c96b092625ba6b8c5a11eb134468998d711a21449e222868ca2470e4c1dd511b9dc607b2889c65122171efc37f827703960812439c5070ba2073c4395107915e410441050ff831e260a090c121025e4c2a875c8d11bb54376033914f211e4c7a866c1030202408285fc65f25a1234646882bf1241292e2ea8a4a912b135c44a50bba70234ea707c5d31231162e2c58eb49373047c68849919c1e26424c1c983032a26e26b7cd6f217542d631d93649f73446c7dc43f9819a0fe21b2c61706c9001e1e180068333032c0cc50af8b264bca219c593224d03b621980ec9947145c651507f894e41fa2dcc6750b710486012812085bf1a4c16f4d8b80da362a82ec2af238108a631d8228818b093c06250358cbe43aa05bc2ab016d113e31b844ea04b19747a743e1891e0f827f2c07320692416131890483d701dc0f543658cc60d922c6c2750b19043e0b6810e800f05b40034f8d8bbe4d6a7c2c493227d06660b6819896b717745ad4e898bb24cd20b8c49d02e12aa624a8aa89d0b3a1474483611d211ab604e92d10d5a2e1a5aacb5524992446194832712213d9e31883131eab10cc8b549418a2a4afa3dec6210cbe1b544e487bd12810b7616e9320929b25344d78493132d253624a84a116ad1356938894d09422d82168cfe709aa0b42668c2cb0f991ff645f9087116904b60968cd086fb0df43fe4cf399e62e8a7a8cf071ece1ee413a86df23ce0922782c20f038d3bde5ac85d317893b465ed85d316c52d0e24a8b429c1f123c4c9496d9c1e25b424e896a9c1f127c2508aa6994f329c4d2849d132d329e24f84a1169520d641a8ca69b734bcc89382711ea935d625089c0994f2d3425089a6971f383c00d4b85825600a25afd229168e124c5c249a39ae6268a541cca7171e2d7a4d1d0b5134529860998c4693f7298424c8a82935727ec4d5849d133927ee24f84a116a125fe4bf849f093a25f24a5cef713f6126c4a54d73893e12744ca4beb8baa2faa4a6d271136d13364a6849f09990bd60958d3f02c20adc0ae808909fe0bd48ae8ed097e717845f944c589461312628d0cd04852fde24f80fd21fd2fce124808b2061251e4a38a1297af2f5c959899897af128424a8b5896e72dcc69b461b808a3f922ffc5ff0c35234e24f90be906b127c24e89988bff1884212457d834a0202217c63f0a7610ba262c62f098a35d47f744fba1be450a12ac92515b904fe021804702c502766dc809d04aa15f409f4255881e18fc663850b24ae3dbc41a41f38052408495f409d8afa027409fd2d313cd0276469857d04aa36e431f8649198e15d4285835908b23dbc27d916f2662) (q (ReplayFast.packedGroup 6 0x2745e49273228e4b42332c5db16b111f623e866517ee24f4229809d161e264423e8455013a11f41368b0f127a114c46a4bf7894a13442bf8cad17bf45248b148d591aa06b41ff84d512024b449518c5293233c8431a865125a226443dc4b0f88fa115404e86510f821e2c33385cf08fa24f4229826d24e609542c48b0f0c8a3c6c5b18af31232064c07b8f50927b4d7404f90e91ea5235632f92708ccb11f422a8cbb04da2fdc04e847d0cca192434e86510f7223546c7924e91ab19443db8ea50b9e16249868b7f16ee179c5b1919b16b1199665d826d17ee027432887c10f162c3c332893d11aa2f7c908493d8cba363c49e4b0f8ba62cec5ed8901161d32ee229847c97bf197c5878bde96a7045447d499196a6264247dc2ad11f52fde2868cad08f929e63308a7894570b647be928288fb02745158bf708f928ae92b8a2a97ef199c67b4a2ba4660274939847d88fa268496886170c46197c56e891f1e2d11f641a86ad08b2184423e46038c6a194430186ad8d5a4b44330865f15863c945c3447d97724b4430b86230cbe32ec36a847d17ee2722264d2d10c2e11f632587b90c9a493c89686d487532f24968437d8b8e11f4347426da44e0ea41368d650a16164c994808124de164c0d2837d099228aa849c62f219a4c226b2c2c51ac940be34a87cc9acb40bc85485e104da0ea431f8cc7213a2da41078d65212600cc19891af0a9a05447fb804ca1530ea4136902f0bc2090c88782490116424e1078d3f0662143c0f6502f84da0ea49138459010123ee317826e8f7b1ee42c1c64b1eae44c2136c3a908aa0ea4913863f04da142c2c993290b0509b691387bd11323c7c303826d21391ef68179227013a23ec3de4d659efa427247dc9a11c22095490488fa8f7b1ef430b8d64a05f11641d4501581fa3c6a3dec8351aca2ee43de4f5386722d0a746cf1f16d2049c7f0461b91da02021d4c61b07524a9c30d8e8d244e020277dc83321f93a3622983a899db03d49688e1119da09521d4c6490c360ea48ac84668a6f2a0432887b90ece1dcc2128ba3169a3aac5c443a98c36489c04083a90c36405429b850b0c7e0694255869b192a18c24c4d2bd2139186e1d4861b0a1626242f0828103da40bc12380771df63a3444c90f7251a3d4a77dc5e1048e01dc2858d4f20613a364c485e1244e027431f864908ce20d485e8bc925a233de70882551fde23ea4c4c61b0a16489c746461b8752192430d89890bc20a048c785a1205e0ce4994824700ee03bc8104989a44e47ac91389890c370ea431f86490a6e178430d8cf7058a486485e84669acb20d496845378752489c324909d257a4bb42889212875318fc1d4850b1aca14dc2f0824903da022c9538efa8a6f489c29b8d658752142c31f8d650bc2090c12481ed221e011477d9031841e41da77dd09306793a3631f85829acb18fc91383a90a16160a64ac43d0a01160e75390a887530ea42c192a70b06489c29bc5370101160e3248c950bc2160c1244c95a44e47ac91383a913130b14663909d16d2485c4c48133195a40841548893088a359230dc5a1231e011481843a9875244322c1d09d041e17840778cc7058a18fc27d92191c2a01148c743a9875214de16285f88753192429b861b0212178434d82c5198e0c042c181a70b42019c02680ef0751186e29b91290a9914de31f8efb0a6e2be430d90048a6f1a6c31f85370bc24ab464a4537a5da489c31f8e8d0a6e3a9c8fb86309d1b3bec31f8e8d0c7e4ab685e92172559489e2868cad013e1f9c1c0922683e307c40715227a44e44326e9c6491ba5489e91392b98a1a32b264ac249192a0c0a746c69b20762da4746819f23e14ace16782d2a44f177431f869b0cee42f404f8a410fce19241628b69226a4acc7199226a567143404f87e70bba168477d90ef055247c42af80bb262e171a956c2c513122da28fad1f513c54a9e2f084ad0c7e4a9a954c69520190cc619b83311a7d4a9e806937301360ccc19c82f5041e090c17982b0a5474a8c5ed42f5895a00a421c82f4a47f4a7c91f864ca53f286c24c8a00a52b176c5dc5291a2722b147cc8aae813712b40f690cd01353bde70881d51ded49d62e98bfca2b3178431f8a40a273290c2ed8aae9fdf03f4676d13919da192a720c62125a1132e26585f51c823fbc8ac52719b1e4b42492c92525a149be2c992eaa4d703641245257a482027a929c453143549462f082489dcb1a5416583011dca4cf475a4b539e422d4c3ab524f8c6a1d5c5dc924d8cbe2dea474c8e901ee28da923c4530d3949067c6914d808a0e5a332c4eb0cca4b422ffc6510f721d9c8e684cd0bfe453291cc42523ce2ee45d55233813e48a63f38649244f0e042d0521fa1be07c47c5521993120aca5d3c6510f721d9c3d1842d203e38442d687ad174d485e86f92fca42716842a45211a46e24f285ec69b21793aee95e800293b33aec4ec51178c8619747ab864d0f72276488b85d713a527664ec85db13f94836654838f02ed481694182d902de480c22592b49e8f3d1c51850038386408405781f69c2b4084796444b8546112c15441c7838e18c241cc8391c29071e0e384149f5f3ed47d782449fe7400c7f95127a24e0aa2901c16f02b60abc345515fa122457c2e551ff846e17e28fcc955140601f44ef4f479e8e2c523c8c7910f11) (ReplayFast.packedGroup 6 0x4947ed92188bff175c557401d8136007443691950bfe4cbc456d33913b917fe4b889e7232a17fa436c8ed023517fe5218579839a438200ec11b013600721dbc1cb150d007687b8899059e42745b4905d0c8204244668c49088a007415441218bea3d1208dc09d0242046c2bc838b265e28ca1c5c5d716fd048608d809b17dd046e43683b71eae1ee43c985790236026c4c8860502420e2c4f286430cba17fc2838ed3247d17fe7ab87c10f161efc3a587b90e9e1e4c5ed836908aa2cea1c5cb6b1eae1f043c58bd3115a1a1c22a8b328243026c08d83b7132218144368f570f721e4c2bc812107163d5c3dc86430cba14dc2ff8507147504864c8809b16d63d5c3e0878b17322f9c5418bd3115a3eac2718bbd0316129c09048ad896222b45e949918bbe0e5c71c80730116414452889179e263eec095907890db0edc08d8991076e3d5c3dc87930af2046c04d886d0c0a27444f0838b9402073c3c4838b122e03ec5a549e18af20edc08d84ab034a21b409089d1013618147ab87bb0f7219744f049e59402073c3c48b7693c314dc31a932f1f3228124e8c09b02360edc4368605034a12ac321865d02422d7c326486d949218ac4364537893a27821dbc3b70236026c29b89d093af084c7c6924116ea004c00d91bb20f127461db86430cba026c4da864d0236026c4e8453793a214da4e9c1e91e260e8229bcbb90a6e252a4e8d34f0c090ede2bc811b0136274c32083b70c0a27444eb932f1401275e9978bb90942254a4e8cb6b0c820edc6ba89d093a715e404d89d713a623447e149e18bae48b24ebc09b1346190c32e864d2366483c5cc49d3a3aa26524e8c6430cba18143264995a65e13345dc49918d3640344adc2c523fe427246ac32b158121b62ef8e3901060e5c7898fe520a115e62bc8ae48bff2f6c5bb8799174515e604d864921362abc2ff857910da3d5c3e0878b0f7e1d2c3dc874f0f262b341b489908bff15e455784530c8617fa436cacd0f322af22ffcabb157915e604d8ad2876f177c68d411b81360edc08d857916de027499c932f13c115e6572811b876e027404d864312b6046c50391950af2274c7698503195915e604d8453013a281c2bc85ff13ad15e604d8579232a02747ab87b90f26073c1c5853101ea0c7c0cb457988a60274503886d0af225644748fc28af302742eb85368237256c1db8a430af22abc2ec809d1eae1ee432e863511aa02747ab87b90f26046c4c8c455154515e61db895b155e279c521809d1eae1ee43c9811b08be2a8a1b4c5d70af20da24adc09d1eae1ee432e83b701362644503895b13b227424adc09d140e46544ad4991932a02744fe8f570f721e4c4c84995813a190c51b8abb1471132e2eb8a651f8603f44ac43b781362fbc04e809b0cba190c1db91950c9a282404d8453013a26521dbca87013a3d5c3dc865d0c6a0edc8ca845309950ede1db89e494131a0c5aa4995a32a2ee43418b5e876f3d5c3dc871b0c8619744d1864d14ca176c5568995039642da1b4c4990d0e0fb41938a1f09660edc7cb836893fb276432e8f570f7227944e88a0713cd27464e989d113aa127491649e593fa282424e91169323447455e832b155d25fe1958abc92b74cbc5dc8a39093a28da47dd36112d923568fa89e490db252c88b45ff8932445a29bcbb9265e25c2265c9b50ead1326139830088fb2b740e78a2681370134947809a884b142c0f68d4f20623bea04dc04d0a16026c0f685e11c664ca4136809d0c7e43bc8028f67008a0e5c1238249041a34b414580a7084a4a1475382d921de3a8c0b792030abe112a212c40b200a011418f842520fe417c813811f0a6d109632887b90ece20d42128e110daa4b4217accbf10d9026e026928f0c9209b4156804d05ea164c3f386a901350bd6026809b0c9209b415686a90bba027c26584668137013404d926f04da027432482ad0b260e0c69d409b813a013404d847d0c7e142c7539146813709b402685dd1c66027c18f8649013a026c17a863f2342132424690050cee011434e84ff02dd1326136804d013e0c7c285809d0c7e17fc04d82f51d4e25fc4b6911312b511f693984c905eb19443dc87671c8248e204dc31f0cce479c32887b90ece4ba4212404d88fa09b446a82f516a6013419a92cb013501361368649009a03ce1568a2a809b2d4c663847d14de192413688d5013a178417a863f0d3a3a845a28bc901e607b42a688fb071a0454810808b19da0132079c8d516a611f413686490d3a3a845a28cc714de0bd404e831f1322008c0958331056e0aec10383812652140c5d380f501e5314e0e58e3e96a723545a9809f18a52d4e46a847d2452020217ac8d508fa09b43248cbb05ea4b2c04d83390c7e16849948b5320410bd665d85e10c92463c23e8cbb0bc2374c17a88d504da18fc16c928306264014918916b01161f341248d2d02dd32ee6e988d518a7020423e4bf7822a09ba17ac64908fa23545fb8dd3095a0bd40404bf78c922354136809d08fa374c34e80811d422d1432887b90ece2f242f092d11dee0c7c8c748d5a296235217ac5e10c7e331c33b809b06720ccc6b882f491ab114c46a4b0fa43e13ea4c8c5e1066e3b8c810921f1e09235622c88d50bc219248c7826d0bc211f4255863f062640148b5808b048e09240b1820d1ebd235623e878f2466)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9224d1d0df153a0ac24d0c63f0c5e143c4cfcbf700511f2e08a90430f9607da4cac5e103b20ce48c749938bc214440eb854a931718bc6a7841492ff12cc7878ee092f725ec844497d82f21caa4bdcf0d1dc125ce31a86510f721c6c3b3875723ce44e446891e892e32fd46008bcb16fa1abc5fd496f8a1a038a4b5c509206925a62088641246a4a2a4b0d0cb2125257e0dd820892bb292c58949598a8a151c0258f3892af18e431d8abc929f18e431d8ab6929b2f1c8b045318f3614c24a5ca350af62fe2499c9c701fa2e921e5c40d07951b2e0e886ca91cb09dc52141cd839a3cfc4ee41cd839a07444f348d98002379c1118df091af236446b81cf11c91aae3c691b70c6e1aac5d08ba906563bb205bc2c5016d0c0e8aa83a685ff19b418142cd859a0bfa48ec8e901660b643e6491597020cac5d6491197c244fc59f48fba1b22e6a474c2d920a11aae31b87cf0f2e42543558ada91b3074446c46ab8c6e1aaa46ecfcf15b90a261448ec72689235603b80730489206e10782b08fb30b6415146eb85ce2bea356c0c30dd51aae350925b2361185e20a8b308c071a541658471016643dc705868a8b0b149c61445798cda0c02293c0271d8113560e482bb0dae14aa004c12f094e41b425d8008875f0ebc69f44cd83ba0072265c5d923c913166d185571b85117e324851f213510ae76288f8875307241d443af842e0ac2193c2cb20a1074e47f8bb3093626c20a3c2131499013e027814701362daa0a3c04f013610ac0a3809d03a60c9c22989b5109e0ebc07b845f0cbe24ca22fc42b064e114c04d809d009e26d496843af809e026c4da809d217e26fa193c14708bd074e0a3804f013625cc48a8add0cbe027466041478856132c26281d313ae0c9c027809b136a0ebc2668147150d13361d7804f013646d20a3c07d1646051a0e9c1d30855132e229842a898b026c0278ad288bf026c302442b809e026c4d18b1a875f013c04d89c0864f007404d804f161500361c8800c83070cac215404f8306013c1d7845f098a4cbc193894b013a2374427831f01ea006c79092d0864f027402783af098a4ce422f818313ae0c9c52b849b11d2213a262c04f155d117e04d86050306074e04d81d2875f114c0c141d393ae46520c1c04f013a060c4d081d308be0ebc32f898a875f0ebc4cb445f92d62b74555865f0ba236021d7d2091695074e0c189a1009e027404d81d31afa0b6482883ae83a7060c4d081d2830702740c1845f098a199c4d586110c05131622f8183009e027404d84c50996452c4ce44cb8c0a4cbc42780fd13f1131604e8ab315ba18442e886ac88bf060c027809d08be199c4ca896c88bf3d5c3dc87670e362ee42e88add16960d244cb4183813a117c4b693390306264a22fc04f013a026c0c183afa32a0c9c1d79339109e03f452943af8af2278a193c91112d5060e1cb8f8d20f24144041811b0026060c09a91f11e26130c1ce90b083a7013c04e801d0136190c5dc8f570bb21f0c39a81d3064e0ea44ec84cb146d0ea682891fb01050d2607e82970a4e470a193caed153203f47e189ec83a700744be895920a2020c15d82750d55013e0e9804f05b2175c193849909420ea41a48971265e253a1a4c4930932175c04e8693098a35ac345894d0692192c2f28507075e41121d4c09d13ae0ea44b8933912bd0ea62628bd6800b19bc0024327809e026c2eb809d11ba0c9c0bb845503a7013c0e984a1092612744d08611133d074e0e9809d0bae4ce4997804f05b2237419589d520a2282c32f8ecc83a725b42eb809d12fe2372027c5d7013a0ea424c84a1092613342c2933903a6013c22f834911aa13521a4c94d0692221226ac09d13923d5c3dc87d92101117e4eb895d12c20c86289908083a702742eb882d03a64ce42508499063e0c9c19083af0c2e275c22f9237135a135440d86431eae006c3dc80f50f463c5c147800c88bf117c4c6461792be117c4ab45858942175c04e897b12e225bc7ab87b90f261614294850321011616193845f12d1133647d84cc8753027400e809b0b0a185c04e85d7109e237407a831f003624744eb83a8923b237418f884f01ea006c99c8bb914f24b4230bc5d7177225ec55088dd063e0c9c55292d10cc2185c564864b094a104400d87b90f82117c07a86df0f1634445674585813a161404e85d717724cbc46e832b14212356442864308a648da262c6410822131431845858bae25b45dc88d511b915e62c28a3713a215e246ec63511ba186430b90f2922b436c5564911a6722562485c915123a0c9448549079222241a4e8c5d90bae28da4c9caa9093a127c4ac484f909e185c3118f169323147c8ed49238c7a4afa394c51b0e510a062ee82809067145c41948ff891e264a41fc49111fd1abe32f90c4892b164c6dc4431892a10c230dc0cb1ed1089e333822685a720fc5b44281817a248a08dc0d31fc9007608d86af013a0074169861b05023a3230dc8990bea186a169c11b11321abc1338f1f013a007474982d30bbe26447ef819b1d6a01dc12349918502226413390f71ffa2252169c11b0d5e0b3c87382d30d2a0b3c90b91268d5f046c34a82cf013a007487b889906024a5c0cd86ae90db1a54797401d8236007443688cd9e3e43dc44c82cf0d2a4d3c663909d16d24a3410688311e9a3b9498082490ce2) (ReplayFast.packedGroup 6 0x2da416280b70d06420409981311ace30c424190ef0c62077402780f902120cc661e8c4113d609b2098c41716d204c428990810d06041c84e8215198e4d3c16280b7090a43bc31886710cd6077481485f702120cc41808033194a013c07c8c3d18863114000826d075a22ca198c10901ae013c07c8c08820f2da4198847708f211ec083851320e5041e083934f06621a0c252848d016e166c95d81dd0212013c07c8deb18961aac13641078ce64d3c198868305a62da423d813308f219bc33a82c50a1a43bc423873f0b823e44083830086630b145b4934f0cde19cc33a909d042e331c05b846d02a629048068151029a0c047c883770a1a19cc33a83311e46076c1d0804b09d6268c902873e89d744842334331813e0cc423343778cde0b145b4846d029a0c0484e8215269e0a1c06c86750ce629047c890d1201a02dc10b81dd232a007423383770a264cac3188bcf08162ed481484eb0abe2cb415444eb816e12348928569071e0c7c8718ba886ef2da40a881dd0cde0b140a6830101b2054c33980b71346166c90290ab14620ddc5f0446d858a2da49a7866f07a219cc09a8ea3205a03ba1e8cf811c7509b651192c5151107ce5f58a8a82e3007450a40c983123b0a004c4eb00122d040bb8171167e026c0048b41121e26340648aeb02e22cfc0e492df164a4a0c0de8207250a04ac0bb863510f6051c0ec8a4f13ee09dc7588b1c828f18fc0f940c980122d040bb8171167e243c4c6826d10f61a5431f9285250602cc09581bd206e180c8268d2926561682004c171167e051c0048aeb02e22cfc7ab87bb121e263431a863f163a032452085cf1f321a0c59240c9963a05c459f890f131a2cac24c80c914de4a5452740c996562c740048aeb02e22cfc59d83d101922c921e8c5d31eae1ee43d1877309660e4c882846d186e0aec312811f20960ad2064c90f0d062632004c171167e3d5c3e1873514f22994004809b121e263415d82b302560ac431f84ab10f606f406481d903e5032615d890f131a0ac40de82b3025618fc43d81f3027e062c524400994ca243c4c68a7909b605c459f8f570f861cd43dc871b0c8621e443d88750f5a44144ba82e504a60f44258818b02da032479b8a5716762a8c0048b250c9e114c5904a5782e22cfc43d906113ee46a45278aa321de026c0e481d703b20a5c20a8a56950717940db4a7982e22cfc7ab87c30e6a2cac5328aa313ee05c417086790d3a243c4c68b3f14f2293c2f08ea1164a12cc806883f164129e60b88b3f121e263431a81cb04ee46a415d887d05622c7459282071d6129960b88147167d243e551813702e22cfc02781c909d6243c07b92668d5f19a4912864c89d705c404e8b3e884b127c7f74171816e2c7422d8b2b121e2bac0ca8499084a2ccc2eb81710c6e13ac7a74171857610945998aa313ee073c22b8b210d5e414459d817116391abe05b842516662a8c4fb81cf121e115c59080fb052e1c7c3858aeb149e428c7444425921e2a8c2128b4108b62cac05b8aeb032a1abc15d8f110e5a3a9453c850b0a1a2cdc8a090ce8d5f116c59580b715d6065435784251682115c59080fb12f62c9443e8109140f06b46ed44978f6a125a357c6af0a16243c1558aeb1546116c595819514f11abe55182ab14ca281c5958aeb084a2d044fb8a4f04ee072c59b86470c7613ac58e8785131a2b5c2ee8b3b22821abc7f59184940f0aac57589f7149e072c487819514921cbc38d8a07052d2996532845b165529961558aeb121e065432c8a6494f310945a0863d195a3a9c5908b2501f625ea532c5e10c7a21ec7ac8a650a1a2562532c5e121923d642128b41166e0aac57589f70c7a21ec0889141242e25641bf850f1472045415482bb05ce460c8674a0781f629924fec09f14de4902212c425154526e64be8e928def41443e644978bba0202212c49715d6452c212449785561bda212c90f16561a4416c868b02ee0efc590842501ee26349418f9b100232b2212c69102ee27dc1df8b21084a065414b87210e361b9439789fd140e4a144dc898c884b0b640bb887b0392072c52788e9084a41221dfc49701f60efc529c71b0ece294a532c4571641295e07d8b20943b0aac9594a078d223e6a0a3caa314ae2c7459981771682281c52785df013a190c32587b71d4a28740a39050943b175c50e4a5782ee2d043218b3315462cd458c43498ece1c6c967849f0691294e14986292445281e04e8a0694a318fc87e9004949b429475749bf937e2c2a525ca7504ee284a524c9fd13ed28ee0088b46947307640eb8028927309c409292b683f3093c0fc91aa8e7b0d8435a873d0e860c1c105832f0a9e24e20dac1fb23f103160da80c503f24d3251bc16302be03ac4c249839306064487f8b04944f16449944a1f9a6a34e42358cd694230274321864c8d5f124c3574a0b8c76072c8d242098c7646920f8d0df03e20822504c1091bb50fd61b083f491cf282450588e68c1745742e08e170c15282e13b88f0941309dc48149fd9db2293a4bec0bd1f0d1cae0b1897d02c102e639580b91ebd0d06009834093f345541d049ed9f6a49ac03349e5a31604d462349e381523dca4f0cfb5263e019a4ecc66f02de05840bc893093ab0f6430549d188ba35fa4e4c5910cb526fe5108277150d20ce1078832936b1f2c77149ad9d6a)) (q (ReplayFast.packedGroup 6 0x3040b68e3519f600ba0b6cd0f000e319c1c1803f087a0c4c318853b067d04ee1fa87610e8605ea050cf3b02f5021622180078d56395c72c800709ba0c32003ce590142394c0678d9d061a01ac02a86ab1cae025c30d80070d56395c1e180971a1e03647268251049a393c725816d0ec21d7c3a186b3010a488472a40858d56395c06080a90b8603740178e35209a086c157813b010903761da82c1061e3942003ce5d0756393406e8e2300aa025c3558e5707d61f143b0875d07e606c42f7800687e7025c3a1926c87d7388c03586ab1cae025c30d43ab80d601543558e57012e094c30d830d9c46035c68740a19cb202841868e55062a343c06c8e4d04a6093472e82c11c9504ee09d8e12861b1aac72b83c307561d7c3a886b3061a393406c8d0e861b1aac72b8c6704a2094c1268e4f1cba392c0678d9d075a00bc71a81bd07e639440258d0f01ae0c341f58e2287e70dac235864e861b02ac051830d06e200a41ae856315a10eae04b86ab1cae03041f983ad1b3a034c9c68e4c814302846ce80cf819e343a0b6c0970d564e3472b40a18d56395c72c83c3012e030403584471c1201440ba86b901421d7423483f3075a0eaa04bc35f0d56395c0558c670df2025c72d83671a1e394406c80cf01ae0c342218e4d1b3a388c1ae8447087e396426e816d1c1201441fb8253202239721fbc6ab1cae0f0c03580c10d4e02841d6846907573af472a40978df20d7c3558e5701560fdc04b855d1ca2111c2218d0f2122382472c80d9019e035c72a83ab19b601447268d9d1c461b2435887370362043c1468007049a169433c8fa71c950fde37c80ab18ce39741fb8e5118c23fc21fbc7171cb21aac72b83c50182343c06c80cf01ae39346ce8e23076a1b2426e83f68e2f110c37cc35f0d56395c6878e5306c2435c72846c9805e1c4c71a46ab81b6343a327c2af1c250fae1f58dec8b77312433b45698c3a4612298c21310b113ae4c98f590b2e4bb2242c1d703b23852240c56d0ade0f8c7c1446d86fe26e43f14449930635da214c1930e6a1b9c1748f79218110565e38c5087a31d345ff85ca879f19bc33680892696427a1bbc6390df10a5614a879b0e4214bc198c76d22650bee31d865f206a189c38e42bd8e361dcc669428781f6349c214426d8a820cea12ec1cf1db504f607e85308247120493140e7827a039c0368055079e094c7d186d91f3a048a10ac637129d041e46c8b10810f007c040404d834202fa00fc087213a085c00f8107042a18fc28685dd0cee18fc4d18cc716d20b1407792f1055218c417d8181028e3a9c751813f00990856043934f0999021e00f934f016e021c31f92bb0b3606960ee8c6302830ddc9644131827e076a043d09d042e007c4d182c50552021c2dd8b2c810f0b1484e8217003e268c15480870b8a2cb2076c7e31461021e84e8217003e268c97881070cee1a548d7903b058a0aa40438b2d16d20b1484e8217003e268c154913501de041c663934f016e14347dd88012576166c0ee846d08aa040c4f0891107fe111c3f1825c810f0b1484e8217003e268c15481071d4e105c2e284450909007e9a78087003e18fc266401fa69e021c00f8131020e13349a78513213a085c6638b69058a17744238b5b0cee157c15492f1226a0bec20c813f0039021e05b932b02622f3c2898107213a085c663934f16d20504335869b0c62021c07a841b01da08540a7919924ba09b46a2809f08da426c0d2820884db040c20a4215995a0422043cb690a2605043358631003e19b4814869b016e4cac0988bcf269e0b14043913513660aa42af8b5b232633543508769195a26cc20580f9084e2ea2043cb690a2619ac00f866d2052041c84e8217198e049c2fb81a102c6021c79c4141803e144c083909d269e02dc0a0857516b623cc10a86770b6e429a10ac0b7269e007c0a0857516b6426c0d281dd058a2da41e88107198e42743388641205217dc10a80eb130a303a10ac641187a03e494b81a10066058a0d2d25504d905061628b69269e0f4400f81310a26427410b8cc7016e050489a813508923a8c15480130c6241dc33880f92052157c6244141858a2da49a78513020e427410a8217016e04ac0a085f9034a00cc14380e1204e114c3d78af9013e116464a81c50b4632143184141a65602dc9a78131020e42740a085b70cee403431f846c82834cac05b801f0262144c9a78847195a11b200fc1312656041c84e8215198e4d3c5b482c5016e16f46b3801f050e050433b83d10602190431f80bf08360af40ee83db003a15d419885f908d911e69309264828304c4289866b0c622da423c932b0d360e4408f80b709d63004571827d1396250c5e58be1032212cc0a044eb8816144c04e8cad03a6234432887b90ece1dcc2138473171111e65b485130cd618c4078909d042e331c8aa8029265608549a7801f0b7a04c408380b7024e02fc38b83db195a15d475e8d6708f207747b68d450a8200f485782fb08f732fc00444798d360074236835708cd11b65e79199168a28c41bb846d0de62fb2236cab1157e2b1c68a8ad486ef09b496292551489007e84e85bd0262144c08380ab06ee19ac00f4377a13a2da416286770c820ddc0559297034200cc364816286ef02ac0538135004a0e82198c63f03ba190407c833082634cac289909d269e) (ReplayFast.packedGroup 6 0x2bc058860c86db12841b4c5db0d410d5e7918f6b0fd10d561648300867b008c53040c191ae0302197c44520350c360a08e4485ff17dc90042f9a29e28da168c4831d4509563dd8650846b4c8481941db84aa2b1411a81db157a0b4456e82f914de25dc17f8ae50c8610aa17fc2f905a223a456e42f984aa18d40d887bb25210b460ed809d157a095456284910cc22492134c63f07f509561348add0cbe095404e81db157a2abc24e92d084d308d4286921c84a314340f481d703b24d7c1cf8028848b083416382b4846b2b4c84c81db157a19443dc87c7155d076e0ed8453159a2abc11a897713ce10240c888f8846b027411a8ad3048a093622992b901010916122823515a6026c229864110ba075c0ec898b172e143c3184245846a2b4c229824d15ca09145378453155e2b3424c823515a609345729139177109362568695092e4aa2122c65d155e114c566849904aa284211ac235013a114c5668aaf0ca21ee43df87c10f261d3c3a5878b08aa2a8c3438369096243dc5724235955e114c5668a9f11f2117c32887c10f162c7c0edc455001106d656e809d110906c604e8650830f0104075814f020905b6317853b0875059e045824482770f1c4f6413980963f2a083c1c9137903b60eb80d383b2051a060c8ef11ea072c46f40a583ba02945438ad3055a034a052c0ed018207340528a43232a20b2052c0c101da041c0e681dd050a04e454f88e5014904e606080ed2671041e45689e681db027406040d3850a26fc6298a2081830a147a381dd028202961568e3e8123024406980a50182041c65040a5814a410c0508cc7086603b48728a39037a26d46948ef50545041e05290430142331c048843301da439451c809d08ba277c0038bf50aaa154c31f8d331a3a34f41aa8107043e26d46918d291d25041e8c38ed681db024469d40d3814a028466390430c7e010c8108b2d054d03060529043014202444f780c103d6101a060c0c1014218fc06981bf1659034e66380a5208610cc05080d303b2268484240d3814a02444f7909d0509030615380a5998e18fc052850b014206ec0488f6f06b23b8c694838f165a4abc24a40a581423ca489740a18136117451880a108660d5c31f850b198e418a050c0c10136024422e80a101da115425b40a18fce18fc20b80d3014204441bf80a50271028620b84d102760a14050810722a504ee3f186fb0271034e3f385e50f624d5c268866d0d1e151c0698511153a1f8a076c0c101361f9c22e813b0bca1ec407687e708ba026c09d87b10bca030404887e302ce1a2c14c82cf1e8e348a0b3c7e708ba026c3d88cc70cda1a542a68a3d055a26d209dc7e7012204ec3f1813904e22c9c0888607147a0f9433691c48277026c3f3845d01820a147c88e93113211544ab8970827334bc6b081ff1a15041e34a8271059e4c02076c8990509034e14289051fce0bac64f40c188ba026c66387e701223d6499485e10a1613ec06080ed0486034c5188c9f014217943d881230559028664f837f08da044413380a081db08d407640c18bc23d64994850b09f6026c3f39251048e09845188c9f018217943d880d90d2a0ab206cc2d90d15030664f837f08da0444050c2f919a1024666383830182117415680a10a9a19d422a917308ba19b42a4851101821f9c048877d01b20bb41588013112604e206cc7ef1f023e447f040918a22143c04d80a90156036c06c80d704320e8c0488a37021203e46fe810714bd04e68c5857d13ca406499140c18142026c3f3845d027204ec2a4854d24de45cc288866d164e023454e82690d16030209dc1391f6a028404d87e708ba0cdc0c380d901ae4944150813b05fe3d1c71f8e6522fa36ca09dc5470fca28f44d041399f6a028404d87e708ba10cc00381390efa061c2a691730cea115401d813b146e059c97c8a3082cf15f4142413b81f200046f481b51bf504e65fa80a90156036c06c860725f2033c50183711e960ec2091c2d122a502860508e31086600f431f877d014602a40559021210a0e0c69485450c0e19b4091868916ce076a091c123014200f43be80a320420e0c2a2867508aa42140548d2924e638c421980ab0c0e036c7678fb508ba0de422c90b902c604e43d8813b01ba3a6a09dc7b116fa2f844e58d930322250a09cca810c8a027409c809d0a8a19d40b188d11c06155c6f7413999261932091c0a1007a1df405190210706151433a8455210a34a471884331d9e3ed40e4845d17ea1164540809d06da28dc4b940cf819e001a073ce611d36155c74a40dd9cc6155474b40cfa4863a2a050ce310142410a060c7b11e8e39ea050c1151c621174042cfb7055901565e28bdb09662ff2003cd0f000e0152018c19708cd001e0038fb51a1d00be8768584800f001c0178e51030e343a017c007005e0d7c0338d0e805f343c6ce8085007a38d40608e5b0a4a00bc01883791ca500c61da8031060e0cbc05087388183001c7fa40978d9a0472042c0070ef901568048e56805f019c003c6ab1cae03040428e53019e36740038e51076a04ea003cd0f01ae388c06c8e4d019e367403586ab1cae021472983c100aa001c06080ab007e0e0c01783ad1caa0c3c9588123067a11a4709843902ce37b409c80e70db239747d180dd07e100be68780d91c9a033c6ce86ab1cae021472983c1012e))) (q (q (ReplayFast.packedGroup 6 0x22056c01d26f224441ff8d5a805f32b4286851b07d2177c20786410e9602b422a845308ae10dc3a691af05e600bc27d82a28e9b1464286851b0bbe0b0c023803b0082040c1238739835a167c39c42c380524b2c08240ad881e19040568b3102060b0a3a5c3e908ae19042078cad086e0fdc08a850d0a36177c3a582a9261e13ea3a5cfcd04dd0f462ef840f0c82331c83c821307a204bc099801b1662012c4eb4739855a437c0748c9f11910b0e2ef80ad058630a483581048e6f073454346ab96e600222a6c1f70fc5150687783f6892f125c34543f7822a008c1fb8ce481430ae42a682cf0d2a02842a0809f24de1aaa2a6c0a10a8249bc04f845d055a0b645c685e1161e0a8a2a0c2d908aa1504286850b08ba153434a86aba08e43da2a6c50d03921aac3438bb1150202040d681090a9a4a7407c82970e4619a432f89011875153604e87170a9a213c32f88f68e2f4b7490783748d57142c28881d9055a26822a0c54121ee18fc677454188ba18fc15681bb965a0a92050c45d03760e04050444b9036020219bc3370c7e0d642c9850b0d5610620ddc63f0a86150429d89590c6206ec04882ad0d2a0b3c22544cb8a0a15ec265412390da3e8409185fd11291bf60cd83008df730fc33b46f9825e467a36cc1bb1df107ee65581fb193113ce0848fb51dbe28da06fc4f301bd1b360338065015634320c8c19102390a5624e81cf0bae0cac14a4699a1ba19d409d464d9f6a3f04124461d8fd642e2306c023020247622fbc29315b917064f88951032628622cbc7e302190a1e1948286885f1c8c9a9437781f60dda20ac50d10ee25bc2e0841487eb174c32f8493072616bc645905a840b09dc0ca82050dfa3b620d4c3f5029606a21a7c0fd0663073c14b834f06621c82214c31111f1109e2c885848623073c08642bd8bae126437942ab81a21832086c10701a202dc306410781a227cc15588e281a3041c15e86910c7a043494f80d101ea279c16c92df25064a143868427040e05442f2867705f62edc51642bd820e043494f80d101ea279c518809d25be109c42741079466041c15e8a3123aa043494f9306857b28cc08391d514421974086929f1402034407a89e70c7602dc4f9871d0fa218a43b68183057a2832083ca330cba043494f80d101ea279c31d8107239a020428687570d421ee47809067052e28c40e4922f0fce027c18885971ea9041e5378a2d247a1784519865d021a4a7c06880f513ce18ec50887cf0f921a8451887a71d4a3c049508297020e28a215ec10d14360344471819513ce03d415e82bb1e224c6c39687330c3a3a943c58f092112251a15ec0d101ea279c0868a1b10fa0acc509811f091e12cc84482bd0f0d034650080d10852103c22b8cad08aa4c2451885030012027432887b90f264b64510842f013510a6068864d11c50aae4a985f713cd03460868a8113ce03445188a0d055627cc90489530c76027432887c30f761cd47d68a130cc21a84213d1d5247a473452a8a2c8557279c0688a31141a48244a9809d0ca21ee43b9868316d2007c509811f145a4bbc50040d188ba28340868a1b001218f454089e711c603ec0688195032227cc4a98699085228cc1558a1322f225fa155c65d084e279a068c8e3141a279c0868a1b05560342214ca0d13ce043450d82ab8d220efc4f98837143903460868a1b141a279c47180fb146625ec50982ab1502034405b81ac81a3197431e89e70f3a034434c8427a2f6173c21440d1821a06bc068907e8557238c50689e701f6043450d8ddb0d9a28cc4bd8a13055627cc43884268d9b1a444f38a0d01f6043450d83bf1bb60aac4f9445fa6ba117a1fac17907e9060e24e81828d93142c80145b5892616d235cc6411a351ac600f91ea8127035404946af89223fea355c5171d011a9e2858a268d1312447e3468783b62b8a303c35f1d090e161c2901c8b6b174c988458b8a2616d21a6c01f0699043647189e7021a254c2c589f30bef03dc213410d8bee114c50688e3229628cc343810d0c0d1a1e07d89e68c9f1174004458b8b1617dc327849d1401193e04e864f177223b4519460d8c1a238a192c3250011193e91e8a2d269e4732214c63b0eae1ee483380b71461109e213845b0c19109e4a9818f05c2286c0d6849b0c9a28340848c3b0696173c6bd87210e660a5c14982e90392089431489dd084e10a43b7464d88ae1832112c49b0446089493e460d92a628c44f380f7013a18344f9818f0c9a286c24d8651109e499c43087c30b9e08940e4842913b91936518864d0f723d5c8a58a328c9b279c518871b0c370a5c0e4804e8c1b28c44a989e70c1a283430d8a3320ce1ee436f8b69023e494c321c0f70936499230dca3112a61834506809d21ee12c44a492528c1b254c4f390591461181e3c78a128bef116c518458b88a628322c2c50b0c7e17847ac837f083109461288a548a9b18d43574549998e2e1462345478fd604d202cc50900b113162e99102896f1a4448e449785b24ad48119284851319bc14444958c7e4632236c8310c61117e12889fc88672a5c519442b92120a6c6a14031806206b2208c8e711c510262a380a487f713146e843f7855a44f21fac14b0b150fce07b89ba87e3007c1f5c2ad0fb10f0e15680908757104483d438f81fa0dda1bfcbc30a8d07ee0fd8c9a86e3) (ReplayFast.packedGroup 6 0x18f446388a30256022c034806d00e201bc61b84b30eee39c43d38239055e083c3fe8d3f20420c4c0f643038ba6185217fc30305de1a4411f866d01160bfc53b839d0b161d5217fc027011601a40958fd90051020e044808b0a62049c095821301060bfc013858b12990c0e09782f59fb20e9a177c14b029e054c31e8fbf0f6a19dc11e82f50606309c17793090036104c1d3430387fe01c40378e271cde050c26f88ae85eb118c177ca8102850b1e22d88c4858740e43b88d6c858302dc4624241917201ac03782410582366c6cf87d50aa23692120c8b9048201ac0378db10faa0fea160c06b0aa615546e285c31b510906038806b1b963682108c49b093220520dfc1cb105d06ae0ca9088830f192405241718c92027499c868682db0b1c0d5830081631904233407780ee01e405780b126e103be8c48cf081d71a747cd40e18022038201fcf710491009e013803e81c300849ae8738818b0a5c343403f8bbe146c01f40ad8bbe07840df803f84221722018d3330051000e22a8641081e00bc0678003006200fa031c003019e00bc2078641007f149c80740318006033c22b8031007e114c025803d00c60ffc2d180091952111c7db4063855a168c070403f881e19040678fd1000500c62078641215a000c0679167081e00bc06780030c8232b42ad8031095203ac718816c80631904001840f1dae033c3ee81e0800711540678457005e103c320800308a6018c0778031007e4c2421d801b0cea32b4027832f0606013c09d80c507fe23cc48880ad1d321f8c0b840c5853a23cc48880c4807f00c4077806308a6033c22b90d7007e007465688f3122203141ff829d1d2103162b38eef1ab500fe03180ef0062153c067845708a60d6c00e833f008a0ffc4798911015a39847248e7d018a373a018c0ef00c6033c22b8003081e19040188675215a10ec19f803f055a03864798d3a806303bc06784570006464c229802f081e0384984801b0062013c7e492c11a061d341568e291c5e149471040e1886a018c067840f0c8203841248045030d03860708063019e01142078641030f42b419f40e1881e000c83280ef00c6114c0678457005e19041238cad215a19dc070869d250a28945ef40e184c2061c120824b055a3f5c14580e10d3a2dcc0bb42418ae2111c1b882a6830f158c2b280850d3a0c1430092850afe0f3c09a4085822a3bf415782a880c7033c22b859f0006114c0678457005e103c32080e907fe32b40318ce702ee450498481111d36013c48840638006033c017840f0c8232b467393090876018c33a83170ebd018e6568003019e00bc2078641261210ec654867500c6005c3af4003819e115c017840f0c8232b400180851e3a09042cc851d0626061a120c085000632b4067840f0c8242b42ad9245030f114c847816d87fe0bca042c003019e00bc2078641010a42b4922845307fe05b407785711de245dc179416d819e103c32090ad08a60ffc922800308ae423c2d1920c810b033c22b80030b32423c00484530e764592001c641081e00bc0678085195a03ac001823d030e0ada075c3171e3a092c28e4003881e00bc22b80cf010a173c65684530c820c5c223866d1ade381407582a7055205b428b90d906ba090405e80ab00060a2a0b6d19317920b141618101009e074c488875d17c103ae5e48641062e0054081851d2326013c0e9824b12222f8415482c50eb902160678457005e103c320816d01d6005400b8cad0a3a0b041258085054d0b0607580410492091c106803b009205b4832845708a24a34652869f05e503ae83280cf08ae00bc2078641087232b416082ef1e3a00a428e80eb0ab6092c47982b305320bd2177c16d05520a9c320843705de19da160ccad02da19040138515086e19dc1608401054d0b066568515004e13ea0b6c43902da03bc1608453019e115c027832f87fe1462160ccad019e00bc2078641053a0a6c90c82b1094a0cbc86c844722aa474c160857082db03bc229811520ca033c22b802f081e1904081844711d605b217ac607001105b603180e907fe4834654811122823582077c92d019f115407785e120ca033c08a8f5302d9033e2f08cad01de033c288840f21de0bd421a87b5080313ec1b8c2ef05510bd622a80ef0bc205b622b918e81df32b429d84530a6a076422a80cf0a1e144420790ef08ae0ab41e380ef14723b7467e80a308020bca067c455195a143c288840f21de115c320826f022a033c254816d132a267a0b6c5e10022028c0588a3b20ca33f4200853b05e9033e320840f21de09bc08a8cad0bc2033c21d816d20ca3d4a067c641081e43bc65685110a1e178422b8995019e267c13490f0819f190420790ef04de045465685110a1e178422b802f0b4226544cf86c919fa0b0c87a88bb06e2033a3afc51d201e005447d475d9a0634823a6c009161a2f545b68913126d146647985188e7319d40f090648b9317246db85cc80c7453c93580628a33244474843d187fe11ea017c5df081e32b41f4851b0a3200bc22984550e72331c83c88e9042641448de915f0e9600a41e88efe8e97004c0259235261204d239cc457003e0fa42ef840f0c82419439c83f716611ce622b8455003e00bc2298cad07d2177c207914d261200c44f6804f0012340c2ef85190e72457c1ff8cb88e73143439c42f39952)) (q (ReplayFast.packedGroup 6 0x212a013c02710b6072c086402790b6009c020c2770219009e056806b00de08ac3848f01052e03dc4034001918a115c163804100020b04036807100d6009c42a884d10222b34429840d032610c2013c2c7118a009c34880410c7a0004160807100de015c0d68109024e2e4443187f7032603dc6eb8ddd0426430c06c4127824e227c43283bf0ff5049e036807100d60b0a02bc2c700820004160806d00e2204c40c881720721dec3739106804f009c16388ae804f02b41608041118a01b4038806b004e229c43481930862103422b889c804f01b4038802720821b747818c371146010602088c7118a0b647ea40418582219c02b80410cba02b424d90410dce222c060845f1169030631b91dc815b000441040578082177c32e88c50002117c02488831152175c40e84a10c6e01b4038806b0f9e19a43ac86e70776051418f832b01ea006c5c84049894645b2020c027117e010444588c500920004038806f104222bc25084a31a3e1ed445a40498d2e22ba020c65d0002084444588210ba601c403790410dc61b9c3d381268073174c44540278582219a000c8c50582116c31e8041004e020400085c500720abc0dd863d0082115c0a88027010200042e28039055e2a040a189f90c7a2cb432c82a907b6485a020c00100720abc22b8a810286219c013863d00e201ac0208dbb1b7e01246c8814d20250126038806b018101060008039055e115c5408143008248c443380270c7a01c40a9814b0cee0a2432b8e7f1c560b8c73a403980da01c401c80491b1500e602081510c7a00e40ad915d13f100e602b863d22aa054401380810002085c034802900720114056806d19ad015e020812b1df90106013800102a20104433807100d6015c6c582af083636fc6c880c185c60a146da405780da01c40a780499f6a3372020c0270102000410b863d00d201b403591550b8a2b4401480410092362415781ba8093009c0408001042e01a431e91550b8a2b44014804900ae0544056c63d22aa3af425e865908ba0bca000c151004e020431e82b7237a0ac40568299000206e479e865913f23af48ad82408003009c0a8808100023c8c0ee85dd0a1a1722000c2b1004e05440568299056e04ac040863d00d21ca40008fbb0052071c8aa8a8102861732000c2b1004e0544056829b237a0adc040863d00d601bc0df8d831b2a00044988c9c80033cf4035800100de36344fc811907be222406041bf82a63ed4022809f0c7a06fc3828143202506fe0378a1719f102b615b9283010218f4038806b00de39a46d3915517fe053c0a58e6d03f638dc0df8045097a027c05688a9172a21220dfc06f1c6e01ac6d38f77015a21240df8acc83f701bc6f9806b1b4e010c7bb80ad159a115c3ff818981f62e420a8c12f004e020431e81510d2245ec2dc814321022a020a8c12f004e0204433863d10fa062415b82bb05ae0a6410b91ed0f5e08fc0a88823104e20bc3f6882b107618ec0ca85db093240920a8c63d00da01c403581510caa45ec14285bd107105463f1815103f508fe25389310df10626034806d00e201ac253887d025e0b5c16a8e1b1b120adc1ce8eb5042e171425d8f2c82a309847b241278b62184c33440ad9c4a39aa013c2ef0c7a02b401391a713f1009e056802705de062431e806b00de049c0a8823f1b5e27e40c4806b000201bc1e9915d1b5a058c6c684dd095a2e443ff80fb159908fe157821302b645741d2415185de02b482882f4824f01b4035806f25f608fc1098d86815b0624035802700020bbc036807100de36ac6c582af042636fc0a8812722ba058c6c8848d095a0bfc1818dc9015a1fec3f987f71006174c0f2430380da01c4035806f0cf637341ec8dc709ba220c44f83031155049e0c4806b00e2362c0378dab055e36fc093821305de0c120a8cd8b0c7a01b4038806b00de1a448c8870d08ae12c42f28a81028619dc0a68d91015a1fec3f98f85100502b6038806b023211146c2402785de062431e807100d601bc0138dab1b160abc109820d024e36fc0568151060a1a444a087cc860b01ac038806f1b563e0c26c8dcd1dd237220a8c027015a06246c5815100e201ac177841b1b2201bc6d582af1b7e049c10782130c7a01a469f81031502050c33b87d30d223fcc7c184d91b8e37346e484dd0cf622c2056c1891b160544038806b05de106c0378dab055e04ac106820f042601a498c80ad1a7e040c540814312fa1f4a056c06b00e201a400b892309ce0c6445c81111b8207dc6d0402785de062401382f5072e29bc1cd80470159009e1d28397004e29bc7cf42ef8312129c097853102be457422b8a8100d241fc0978d8b0286460497a84a7025e057c83f8a772172092462f82b283130624177928485ff202c540806d00e2229c447889d0c7240e478187c90ba6175c4608a6f116d0626177818900da01c445788c7114630dc3bb87790f4e1f7c15982b720f20aec11c87fd1d721a9c45c418985de22bc445845d00120fb483884a705fe0224045806d00e201bc70f8e191c3a09ac7dc83dd031201d217fcd691f610bbe09782ff05de1a44336808b00e2049c095832f060a12c426c83e508ae22bc445833f118e22fc451889b0ba62c24915800911721654853433f80d2139c81088b90c0a231c038922b117d0cbe2c581e8860b0bfc1778691115e) (q (ReplayFast.packedGroup 6 0x3b415885e10237090c123897d023504d62f082c10026076412c91bd056e091c045813484b30b040ec809b008a1dcc0a182590c4a0b4c94284b7023e2d3c5d28eab17150b4e10382c103b2026c0a18017074e01141718111203e0b4c7ca8b4f174a0fd45c542d39c222e1c1724259840e0b040ec809b02862e1c3d182d305ea18ec1718f9515020962160c2d7198e0b04810850302862e1c3d182e302560adc10382d31f2a2a0417a82ff8c76096217acaa715ba131455a42e382862e1c2f082ef1c220b948b6848d05c50bbe5a78ba517624d944d442e595020b8e4ab875685af331c1609021008a19241fb42c18286331c31f82c10136075c79c42c1808a1e8c3b98cc70bc218fc31882c10c760b8c5a78ba50cbe0b5c5c5841f06f61074242820f006204bc5cd42e3998e18fc2758f3885af174c79342c18c7e18c42058abf154e2ae456e84eb0a123cb455a8eab24361312022ccc704a201142138abe808b094428585e10c7e18ec16081d90d4e35044fe8e331c222d3c5d28f67008a197c9b2824704921d5c4d4820d1ebe409c54042c18582142c663863f08310b4e5a78ba5098a2e2a128c2c10a16331c31f82511e710b1e38e86290e210b0e1bf8f6a83c70b044c541c78c92071c0f142c183ae20ca0cfcb6920761a6c07891f1033e2092157ce11084a3c6a14ac3c721ae152a144c5f50bba142c16c837d21dd09860d887b9013a18d43ab8bb90cc22f3212ac36916fd09460ec809a84830cdc89042318cce0ba4172823102d61ab211fd235168508be34a90f7259a0b2c7ed80810166135c09a920b056100060008f3684570004799409980020262087c001021d08860009302843f000479542118002333a100c0010d8107ee00086ba8123164c04841e385460aec04e850b0d620a140f185931cf215b4541843283c7026c358828505460aec15390ef0a1611342b98433078e348a0e3c1c703c6168c04d81c683c7079c2ba81c90ca21efc37f82010219071e54a86b10d0e3d1c14282ab039638fc7188d22837f03ec8d141bb8ade3d842b541838656073c2eb82950c4e18a42979137030506e64e4866d1379054e32c8d5082a302dc5808bcd158a1a44494845b17660efc993414f869e0432080ca4b160102b65e680ad0c9e2f2a056c0ad02020022093d20917110406562809d2296007c5e28a13014221cc5de40d9971248244d840ad815a00240c3809b03920b6453a8b591602176c0508d6b1e0e1ee43838a4b22120ac2056c009015a452c04e8bbd17662d643cc8003171102b68a580a080e3452c04382d280df03ec529406d80da08841118c6a80db315c10f8c5880d7325c2c682211c7d01a61b0800880b7027407c40579a3235442ab8d6080732b740e78be8803715ec8e840018002006c3dc81b08037015c00d8039000201a40e4805b11d2419c017889c80d3015c00d871b0072000447490671e0e485442f405b80e201b43b9903900ae1d3c01c8001009e06e4093815080af015c02d884b10b6074445a405b80ae1c1c035806f00b608bc2ec88b480af1c1c000809b0392015a02dc01b0e36000474f883c80af02b4035806f10962e0c086401b90b6015c3b9871b0e0e01b4038806b00de06fc0e3805b03920a5c14880f50c52006c034814f045e054c440406980da01c442080d91089016e0e381bf0002015c3dd87730e361c1c31a806b00de026c02784ad22fe01a40dd88051082016c4224069807201a400d812f2382040c0808f890051071e0df800100ae1eec38380390c6a01ac037831f038e026c45a88051082175c8e38f9911720c8442241c783c632b20dfc00300ad06ee0368071110e0364450414388be295202bc14300ae21fa0a9c66708e5015e0a1805700e201b43b990390dbe00e4035888110a235b4298881482a314c4440405782a2015c42081c90e0e02b4000864900d601bc11582770555054645a8707015a01ac0378841100a44ac41341438f861cd4000814302a2054c0dd809b116906ee038806d0ee640e438d87070dbe02b403581c9029e211441e8d6d052e431c407415380e201b43b981512072054c0dcc0390002026c02785311141054e0a9803900d2094442b415382a201c4036877320721b7c01c806b1ada054c4508531103d054e01c806904a105463838039000201a444b809b0392053c1288842829f01ac037937e82871d3c0938039000202740a18853113a4ce447488428287000404e874f024e175c3e18735007202b4035806f02862ee425088170a623eb442180f51a0e214a0a1c0010bae1eec31a8f99112103662498472807300e4000809d117e421c12a87a4807322fc01c800101b21e943dd9067118d0366000803901b222e40368071116a231c83387b90ee643bc20b88a320724a3c44d40d980e201bc2d988c68073050c45c80d90f721e8c038806f117e142401c414381b21ee445a82d9250a43bc205877300da01c40a184b108fe11d44514145841e262a0a1d0ef00d21dcc36f86ef028a0204225898b0285051688380ac828701b4038806b1136216c81c8d6d114621f441040d983620002056c0010362219c3dc87a3015a0362093c07100d6175c84140d9803e1ff2056c7b90f461c6c00f885b117e015c0e4807100de0a443138039807216c202bc09b0001009e109841480030b0443380270002) (ReplayFast.packedGroup 6 0x18fc315866b0c7a19043388c7f198e027484d88f317520d64853894301f61bec0849181059a002c279906e818718f4061826504c62f72061c4f91965006e31f863d0b3618fc31e92bb04ce31fc17b8c5505d6320c0b5863d00362fd4315866b0ce2069413f82c101764c841198ebf01c61cfc64890df006631a461c80530aae030c6438315058617b460042c384be02ec1008783074211a426984bf191d0b06133801b034a31fc1758cc70cd63d3401090510465069631f863d0349099e31f863d25760ab463f42338c7a04443d88c908037006c9a08233180a1904070863d0b061ee43438b9f0a6e2dc2119c01b0c7e2f9200dc63f0c7a4aec315864101c2006c3388bc701c608cc6b38c9121be31a42ab8c87212219040708d671922155c6438379184508ce31f864101c208cc322862b0ce2006c5e385a50e7e32242e383bd13aa0f8c6468c870616099c32587410f721d443b38399051a07545cc4267990e3234910817b06be308c9be8c84846718ac32080e1003619c45e380e304ce190431e91cb0f7215dc34386ed046629aa133c5770c8a2aec2bb864101c21ef42bb86710c5619040708bc701c6099c119c23318c618f4188868684cf15dc31e86870dda297200dc64101c218fc04e81111922407c00d840718c6099c14481b10f721e4c38c82c115ba073c7c942c18bce2dfa144cbe70bce2fba133c63f17ca02742038c630c8203840888c91203e06c43dc879304ce11f200dc64101c202740888c91203e006c5f8863f17ca1904070901f013a06c43dc879304cf44ec5b8401b813a31b432080e10c7e18f413385e70b4e2fbc57281b10f721e4c00d82aa84cf0274602863f15ba2f9c0d887b90a6e2dda121c141187908d62ec86ca845f02240459051122e41a20d9ca6d1599069e22980e082ef127c1c7414f8d260b648e282df092d00e60d38ba30a3e06cc0bb803915024dbc1948add029e254448f8330829f053c56e40398a3e05dc19480e1138e2b7451780390a5906ce56e80e108ba24cc5d18a2f15ba060c5bc41a79746069c0708bfa834f1a4456e81a7136e26041df88ce834f069c0d6890111ee042461d8add036614b42908eda8367073c291834b11c1069e0d3851f01c23f240d38add0a3e1a446bc8bdb077e2c0a0d3cadd1502069c0d981cf25c21bca0d9cadd12a2170494387b2834f2b7431b871f0e463c043cb8669089e187c195852b039e27fa0d0c2bb17b9048e2ee850d0c9248cc2d082c281e71d5c331865f1a2e2b72070c6492296004407080e782120ab40d6844921d5038607080110c9223a405280e12506452c91882d90022192404d828921a62f72070d14b0102004432480e104a203ca070d14b150206c43dc876725be039c04e80e125a1039e33086210cbe2e1c5619223124d038632486871606483c67940df8956445206ecec9003323b400c80dd000608ba06ec0b70022250c165801903161a5433c822f20a643dc96084b101ba03e425784951f92119c1af80ad1502037c56689bb17223d6c46940df9762138c3c387671dc21c944d440dd80320b2c8b88603045d006634a80190bea1fd2038c3f3159901ae33084e0807f325c0358d971b65006603880b7003200fc95d82cb00221a5417e8c7f01ba3efc0708fde81bb0774186403f816e01c42cd4019816e01c42cd82ed1fce17ec87b80df0bfa17ec87b817f1d6a0bdc038801903ba43b429387eb1d9e177c01f8029009608d200cc5fd0bf602dc87b817f1d6a01c495d82f700220064663814123de366406b81a123f22a543f190df036501c69ae80710a1a17741939057059619643f3837f1ed60ac2038c07102460ffc28685dd00221a545fa89110b421f9c2a2895f1d5a03742fd80e70006119a073c50d0bba0dfc3f3863f1d4e0d5a06ec0dd01cd048e0508071a6ba069c091401180e2004434a82cf0166094437b42118a1645bc7e5854481db03941084071802218fc03840218d1a0f943454011a296090c13382c101da00840088739222903b612190f701da066c44c81a104ce3c7c32486010b36007420285271f820d0c11ac443241903b6160824311320b3c78f86951ffa03b411a42c1810e090a133c24304b3000c0434243a1ee135c7ed804f0a8e2da209ac9c103b610945cc40ed84ce132202bcd1300ad037606e85530aa2397a048c6611fd1012602287b903621f6c0a185e1250a0acc15b82bb040e012404880ed091a2a048b68ed481230acc0a19285056e01143dc81b10bc202448774049808a012487782b705664a143dc81b102861784048c0910b222ea2048c50b090241ec14c809080930adc10382b305764a1402287b903621f6c0a18049150203b6708901f175619fc867860f0c3240d45ce40499f2a407c5fa90cf175901160a185e10c7e011409a80ed040e090c94282b30576012418e8ea680931b5412c82c10092384480f8bb105de1d5c0db89aa85832bec5408b910582174c3ab861305a50b065a48b51131e191c2f381930fc1096636a8add194e0bfa121c0ed040e04d402281430bc204bc121809b04b2140c16086d505de01245408b9105ae2b744d2863b1c224d5216bc6d51c220b4e3d187570b5a18ec55c85e715810b06121809b026a04bc0228143096e0bba12cd21d0269090e09a813301da083c66380d281db04d466382b70266))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2a036c0b701b22f2a030c06f0f0d017e3328a7480b717449504053813a4a645dc403780164a0c0a2863080371434849850f0a220ce42a4400f811a0054779400b8c7e18f400585a30126002e00d805b001e18fc31586710706002c944805303b9002e00783830712002c01b800f06f20702005c00f00be318c6428c8d001631dc338824918720ed41118a5c80b7006c01b800f0ce618fc335863d0c8219c48a78447240e03a464380e31ac6096c2dd816311a1006e02d8037001e18fc31e806d0162481c065806106be006c26d84f1257600dc0058c91189e31dc6468c8718aa01440b4825307f203341e087630401006e058806d006e481c007805b0016032c03083830036035c0bf81af268232446278c77191a321c6428c7f00a2094c06683c102f60bb43a180c31905006e01b92070c7e18f495d8037001632446278c77191a321c6428c5504a60f1402880cd02f605a400d4061806e481c00586710cd6003c339863f0c7a190400480e91922313c63b8c8d190e094c1e28361190a0d040308f8f18aa16ec08c80ec8197036c2768ffe8163079c007406d8886016e0079009001e18fc31e805b034a003c339866b0c7a1904036846714b61402036c037001e18fc31e8379190e481c95d405b868e340201bc00f0ce200dc31f81dd007a40ac029c1bd1f5d00de02d8037001e002c31f863d0ce20e241c18fb50492050462e805280b7016c01b800f001619cc31f863d0c8219c41e3914f05f2092407c80d50485016e52d800e806f00dc007805b01ae002c31f863d0ce2193426682ac80b7190407085e500b612c4058809d07ce01b447e40b18162003c3398641078e0be402740b1801e19041c680b100da0422058c66b0ce219cc094405b80b601b6320800f0ce6032a02dc00f00da0e2406a806d0162003c339866b0ce20e3402d8129813a16ea02dc63d0c82016c67f8b9111962b3206ac641021101b603680b1801e19cc33590090a0100de007803701260de463f800b18de003c31f862b0c7a4aec086856f03fe38c462d4093871a003a036c63d016100de31f863d0b4618f431f8f48801f18f4155806d0252024c00780d5006e307c6088c13049e033431f81dd0436153c65982e10de21bd438a827a806f01b4005863f012604a4007863d18ea31ac63281fd18ee168c01b838118e100de2a7800b06b231cc10580370e8d01b60058c15001e05ac7b6806d037a40ac025802b0c7e077410d8129012618f460f8c11180e306c0fe9017076a308c35b873d0b461d8c60e835f15361574612416b8c7a024c15580d581aa3ea460741298c7e18f409440938c7e18f404981298b364aec61140938c7e18f4049812903ba303c343810d039a0eda049c0930ac2308a094c21b01aa024c2a7800f0c7e18f4611855f0b4630941c08c1f04a60d7c60e83c1019a300c3198c1b041608ac3a387430d4a1e043b0827b0be617c454d83f90ba60ecc25a818d223103560058c14818705cc0fd4093801630540078c1f0c7e04340ff8c0f0d7a1b640258c0718360ed404e805280db18f4155400f846618fc31e88f3198e07d4005867106e6030c007826507b209c4036824901aa024c05f406d86e6030c0078221046615d4315862d00da0a848b49073025218fc31e834d014904a61b980c304ca09c41198cc70aea07d4005862b0cd618f433884fd07fa0d5420440938c5a2b82036c3730186099413883d90bca331c0fa86730ce205ac7f1821d00da03540498d691eee02fc27e8017097604a425e421d846618fc10e8681036e099e15d82b0843b18f454a416b83ea18fc31e864101c205aa036c00b00da30cc616821d185d09961b982330aea070631f862b0c7a0702007c373046615d431f862b0c7a003c0e0c56b2575003e1b980c304e2003a061c2330aea18fc315863d0185003e119800f07ae331c695928d0c7a002c33583010466331c2ba81f50c5619c405f80d504921022007ccc70c7a190466481c101aa003c02d81091811096e31e864109fa119a0fec00b03fa3052110d341046507d660b8233044207d42ba863f0c56096c60441f5998e15d4005863f0c5619ac31e86412576016c903856f07b20a640fa82ad252e1bf405f425ba61e15bc9a0422184664d0c110423384420e1c6114221a6a2308c31f863d11e5080e507832b1405038e004863f0c8232341b0833b1909032e7da8a36818715bc95d40538c7a2df200dc7490401002e00580cb003618ac02984470add014e061800b01c60a8c17b80cb0036153c31f863d088e11147fb8c211822303460e8c19079a014c12d85a306be0e1c1a88c1f0e920882071c0cb0016030c00d862b05d6305c2238ff70add032e00580c31ec60a9a005c0c30036002c2af85610406038c7fb8c1705d6006c7fb854f0c7e18f46058c0d184a307460c816904be168c1af8381070e306c60f80cb0455080e005863f0c7a168c14f80c3053a006c005856118f6157c6408c7905c2153c1af926d0e8a1c9c5d7844518f9079e31f863d034b0e342d140e385ee0bc4152400b83ce030c13a863d00160bdc14e80e318aa313c0d28943021a06c43df86ff04050696339866b0ce204646118ea90b75038e31e800b013a0a7400d863f0c5623cc1ac90a71a020f9407181dd165e05ae0a08c0e81c7331c061928d1e99002e00d80c30ce6) (ReplayFast.packedGroup 6 0x1ee43b9809d0716036483c811f011a4b3c4ce853102ce4924029408d815a0ea41b2400d81c2016c046800d0cba4932006c05b033e124402981b10f721e4c28f8605013a038400e81730a52108c540848d015a14ac0e4804f06460cb404687a30e36037c00680ad03621f0c39a87b90f4604bc43e82b705760b54103820f0fae27d425883911f7240f425d917515e1003610d8b7b111a2acc097887d05260adc16a828f041e00344fa419f8a3e18147664173811a147c30281b10f861cd43dc871b0c3e189c2838b7b15e24b3c4cb8a110cfa3eb407a85f6811b06c43dc8793013a0dbc30c861f0119007602d809d121a02b400e8173047642720b9c0e1013a06c43dc879300b6007c28f86050ee602b40e483650f1214ac5bd850316d24274068811f0472101c0cf8b6119c6014c34189971db62b7206cc0e100b602744868af6811b06c43dc832b0a6e06d202dcb4d23c603840d887c30e6a1edc75287b90f461e4c3dd809d015a18d40e6808d17462eac3c4805b03922e7c41981ff198e129c341812f10fa0c740b98afb057645d425d408d815a331c8f180e103621edc75287b90ee61e4c04e85df003e41e406c808d0a62047c0b381c9147e014c1c8886f0a55073602781c9013a0d940d887b90c6a175c565823282e3000c05640918122014a056c171015a06c43dc8793013a07343c4801f151d08d6349868a846725b43ab423188420384234849104c108ae0819308845303845f7422782fa317c4d6422597522fec9898b7c8407072400e8bed1fa6073c1014223844608a493e42238cce089c86086e10dca3c043998297044a0ba2110c69b0956256c06a421d8a6241e41178053023e1c04785872f0e5a1dcc752919d0f29059e0958213065e07a42e581670a2649e2102c11f040e1852024c04500062e62022c205019e0874024845b175206c402287b880930814067821d0cbe331c110842717222bec5cf84b71756044480f8647124206541f0822300a604bc0244223821223446f1422195022ea404e8e1125a1087606780b7175206c412880110f721edc5cf8bab0f463a9470892a084230b143418b8e841748ec7c542018bc20802102cbe7019e2e8a100c1d7041e4b1c84e8b0e83c7331c0f190ee83ff3e6402941fd81f638020fdd1511f1e143408041f599b211ac6a341ef8c22014a005c00b2515053e005814e833f002c0cf41e7801637fa0e8c00b0c2d0706005846c837b002c69241af80163efa0d2c00b12710646005917a831b002c8aa418780163ef20bdc00b148105ce0058f2c82d7002c79c4169801609ba0b1c00b04950496005812482a3002c775414580164ada0a0c00b1edd04a600592be824f002c802410780163a9a080c00b15a103fe005903a81db002c18b40e380160c4a06dc00b1dcd035e0058ed681ab002c33b40d1801618c2066c12f00a5017e004821107fe3f2c8dc405380be02dc02940cb852a296c33a82f880a72c040298ac4811b177c1099051045e135412340538196034410d8053011a136c06a863b1252033432e82350bb2035c1f4808081af136c32e8a8123e6281206ac0d11252032c046819517821fc41708106811b032c068892900be07445d980d517120a1c04640d181ae2ecc4948a7500060334068865d1712095c36340d9845e0e5a06bc45b00bd0356230805e81a3147c06540cd82a2017a065c05f08b62ef402f864f00a6032c53a8b59019a174c5378bc4819b017c5d98b5902a2197431d89131251032e0668bb3019615d408681cb040a24a2065cbbd114a03340658bcd04360b840298101021a02042ee850d1a522d6c3f3837f061e3dac1d78889057617942b48ff8819b032c5e6865d00be014c0868ad70b9e030c23091468197017c33c81508187072c13b863b149a3a7202fc05f178a2f2c06181b10f7218d432f8b590ba61d5c001914681872b1402f8053010229d402980c303960342061cbcb0186017c0d887b90e362c0453a829709b64c7431a929b0eae1f0c39a870700a604dc2298b8901f603fc24e81010461017e0658bbd00a629bc53a80c3014a14342ee8101179606c43dc87070136072479185c900be4422065cac50186147c5e5810704ae4cba061c01f1796030c0d887b90f26027400e81c90f122f12061c01f177a030c01980528187014c5378bcb00222f3404e8bc516b2174c7ab87b90f461edc75292a11782002c5e5809b114a07640eb850b083103062eb865d1bca10bc06040b18b261612019c2c5010207bc2fc857d213a2da475d80330256114c3ba406d8a1a17747ee85c9061e0e6c00b8357013d014e029806d1795014e562805301b102b628f8186811b1194004405388a6014a036c45b00a7023453a806d16022ecc4d88193158a014c5e5810d03963b64397871b08ae0a5c07e8b88811b01b45808bb313622b1404682bb0566047c49480f717a102360368b011362064c17387310d9e000c49488d10321014e0298679015a06c43e0878b00da2c045d989b121aa2d62029c05303a6095c13040538c9202340a1806d0d3a1ed42468bcd00a62f12046cac5179a26c40938bb30cba06c43dc863526aa4ae494d406d811a169403680b71796024e027909d037a2eec4f2408d803e01b405b8bcb00222f3432e81b10f7630ac53989af06da2d5a036c08d000601b2046c0b703b6)) (q (ReplayFast.packedGroup 6 0x24e0068b80811b00345d6406d801a2b9a02dc00d139d01560068978809f00344f44049801a2ea201ec2d9046a0b7c3498611056602cc90c8ea3024a1f3201bd145017d00d6006911e805f00345fd4027801a2a5200eca7700a500461448be4801b0044006845501c1004601b800d0022012432488e9014a048c941400d804e00dc027809b001a177425580d514de0234036821709fe04c2006c01d001a014a00ec037009e026c0138a6f011900360d887b90ece003477084690c92009c01b804f14de177400f869d01aa403424691e704c1003600e8049004e00dc0278a6f03621ee43b385dd005e026c286835f0b4a003402d81d507220c7c01a8fdd108e0a0439f8f6d1ed627541de803d0b521d4a00ec0f500aa009c01b8661009e29bc04d801d091a12b48f38ecc80ab01543248027006e013c53785dd029a0354043869c80ab0154013812b0cc211a401b802f009e026c537806d042e07ac0988575091a12b48f392d080ab00dc027809b004e29bc7c4805480b703d42348027006e013c537809b009202742c187b90ee640e408f805b00da024c7b6815a812729bc791860b22ba472202dc027006e013c537808680ab3d040ad404f806e013c2ef8054809f00dc024802700b6331c00f804e812312cc5c8402f804e012401b801f198e00bc2ef804f8a62084c117870124f225f4665402f806e016c0138049006e1774537812312de222413982b0804f012401b804f005e23a4013402f806e013c0178090804f177c013404f83b60154027810d039606c43dc871b052e024c14886230f76027431a80ad106a09545dc836923ce03f44cc40ada57200da049c0370bba1434024923312be19241f8404f809e0724024810d151a258c71e87b90e360a5c07b88f081230274006813480c7034478981e9176a07a4109815080b7192400f80a4809300dc28981070252274c02480558c9213340524049806e144c324935d0bba43a412080490242026c656812901a228e483d81c7003e0ab2024c0370bba4d741208513222100de02d80910092015401b40498092018c02d80030101018e0248091019e018c027804921f602445dd823e80c701240318093006d01562858251020e0d32024c049009e192446881b10f721c6c0e480c48093024402d8037010242745b48cc7041e04ac069809a8047008c3e540378c9200dc02d80910d3a02b402485e1013607240d887b90c6a03cc24680d4809302b402d8091006e1924343869d03621edc752800d04a2012402a80d90842027415740d98ba63a842c48b7f16c64964029405597fa48244e28ea100a6015441f40ad8c92016c06f8687015a4b74904808112c617544e240ad81be257402d929301b206c43e0878b015a014c0d5837481bf027406c805b17722a04056808103a5036602d8037012210cc95281b10f7218d404d81c901e6026c0e489fb20fa2d740a38b7e80b702440968251012200dc32480df094604b42f081b10f72026c06c8b7f08b216841d5905517fa2b9485a805b139904b606c803701be024404d81c90c922dfc097812d08661a1c0a3c1b10f721c1c5c987c30e6a1c6c14b80f5162e3eb44e6412f806e024406c80df16fe06c43dc809b1526291c85a808d12cd04b6324868703621ee438d80df0122026c0e480d9006e0a5c34d8453020e23f429c819081bf024406f80d9006e033c51f8b7f01b200dc93a826081bf00dc06c81b10f764a9402986351f322dfa06cc0df01b204b4029864908a604bc24882310e2e1a1a097c09d25ba298c5dc412d81b2013c048812d0a6a041a096c12d012219240978017009600f41e1812d0c92002480c82ad239e450a097c0df012243e45dd9021020d04b606c809d1eae1ee438d81db0c3604b424680d9012223440278bd701fe150c108412d81be02749398bb881bf036404e8f570f721c6c04885e1025a026c0e480ff0d72123409780df177104be04e8e11177104b6048800d008a076c06c809d04a208044d18649241227144e185e703421eb206fc649018a405434340d98122192404d80d90bc208840eb81d921e209441fb814681b3076c04e8f570f76043431a927301b2014c06f8f9914b9037e0299273013a3d5c3dd86351f32442c0198af281b30244046809a815b024406789690135024604880ad001a2702048c12d01b2024401b80de825b024404e80d914b22ee206cc49b01b200342298bd281bf06c43dd800d165218d40f986a081b3027400680d901be04b45dc8228825b02b40068d7281bf00345cc40d981222962056c09d001a02b406c8f570f721dcc06f812d16d21a0c08f805317a6338c024412d806602b206fc2210065036601b800d17dd02b632480a5012300dc0068bef0c0a02740068b6b17721274024403781c200dc32480110006029201bc0e10006038401b804f039202444b48053034e027456688ff212d00de07080110c920b6415c82b30256258401b82ad0d51024607080030022192405281b10f76038431a809b24e625a4048408d894e04bc00e405b8bc204b4260886b147229a481f401d88de3f12006c171013a016c486800d00b6007432e80ad0bbe06c43db8ea50f721dcc3c9809d20a2084c83c82bb023e06dc36b85e50b960e4481c80530a62013c0e4852b0bfe0d244cc401d801a038405685df003a016c0d887c30e6a) (ReplayFast.packedGroup 6 0x114c06f9377009100de004845320a200040e980b3003100c648d80de8043177c6638083072d0066159800908a60aec00c86610012088400081d30c6e056c010818b006200dc083892b15f500de004800102b60064330822103a618dc1958491036900c60048221004207340c58001057600640e982b720f2081c017850700621e943d587690e6a00dc3448048806f1a1c07d86ea80430024255815f02ba03d4010807b0002056c00c81d304020adc01782070a0e00c43d287a90ed21d6c34481070926448a018c4c501bd0086004800108b2064200cc0090956006400ec22900a5006600484ab003a057c15981a3003100760048cc70956022c044801d049e00841258036804300242558cc7011600740448018803b0074029823900610066004824f01920152004c0190466033400480190466033434e80d50566008400c8233019a015411e815f02fa0164036915d1f6501660c6915d0745015606682b68043006406690788033006483c800103a600bc283817301b2006431b80df0726492c15b4019813a00040e980df0032026c32e848f0c6e49a200cc0df023e026c61b8019072200bc2ef801f02cd00661c98c3725de000c5c84009848a29f4114807500a500065378035003200846638079000203ac04d802f0012071c097807301bd002606f802f00920e4c05881a1012212cc04e400180f2008466386870c7629bc017865f006a04dc26d80590126037c24986690fa21cd43ad80af0bd617a4091812108a602c40248055064a19ec25c83770b6a0b9c0048000815f006404d40938d0e178406f8493072618ec32f8f990fa21f2478087790f4216ac2d786250c4e081c7558291023e072408d82b480b301e400c868714de00bc01a81c7025e024c32f805909261fe2049c5090c7602bc103845304ce024a057d0350922114c08340938c76024c083864709222cf203cc0190042331c066823300f21ed434e824b049e13d40af8089017e083415b40218032088401080cd046601e41228a7d00eb0904121807481230c94357904f0b69008684e8b6914de00bc01a802101bd01ce1c981eb012248aa010c207023e038200cc5e10042036c119801921ed00862f081870d0e29bc01a80d30032008403991c52506458c2388207015e071c6a086011c66078c071916b079d02be2f280d90c7625ac01740738bc2061c0399231247501ce0ec81d701a6006401080730147142c0b5407383ae07dc1f540218bc2028c05788d521ee0a2a00cc5e1030e07fc9658019004212c4343863b14de00bc06f80559d6e0122010c1ff0bc2061c537900d06720ccc342844b172d006653780730d2a0b2c06e801922e200843458f4d1d2601546a040738bc203fc0398089030e225491882db056103fe06f8a6f051e17840c382ad0bc20ec41ff91211455034e066928480f308cc066806d003a014c03c862f063617840188a3914ce152a036c0cd0466096a01cc04921364aec0e981cd007203ec06980a500da402c059928480db2a0402481d302b6037c036832b0cba422a069c1d3003e02cc5b4403983a601240e6909b2576031407380d3265600e4092865f0695034e00f812d024a0d2a059c11f001a033202ac2c9030a0d5420382b4809f013c11780ff0b9e07bc019801f16d204b406681b701a602cc5058054809f013c00f802e809f08bc07f85cf0066197c5b4811f053e013c34381cb004d013e09b81b7009e071493b429f8d0e04dc14ac1b704110a4e24e8325085907ce0f9890a8067114c019845b01f100ce1108032851f0f7413040f7872a037a079c0f301ee033a144cd5f1aae338208cce0d023238b2143c1d3039e1a1a140c33507fd09fe13d810c81b3123c24980d884fb0ee422a80ac80130fbc004427b8b02002213ac587001109ce1b3800884e30d8c004426f88d212ba132c46909b1098623483a480a7121c029425b8912014a12bc48b00a509561ce805284a7120c0294251873e014a127c4c300a5092e2638052848f11dc0294243899e014a120c4d300a508fe2608052826704cc0294239883a014a11ac41f00a508ce253805284631294029422f8946014a114c41700a500f6474803c8067007c01942258c764d52111c01f1311084619e860c8407452c466420180e608ba023c0470e9507fe663860283e7147c48341eb8a120e4c98a90751e6103862498d52811b038406c80cf15d24a141599079025a0aec04641b783d6114c0db41eb8092127c06241b7813a126c062418389a2014a056c3ed0011023607080d923ae033a036c0ad012601b40c1808c836b3d3c070413d820e03cc36380d880b701b404981b700b606d404685d7027907a60e98791040634120edc19304450036006822483a700345f64071801a01c20e6c00d1285071e0068bf4838b00348fc41b7801a252a0dac00d122906c6006878c8357003462641a7801a2f620d0c00d1221067e0068dd4832300340e24173801a26420b8c00d2331056e00691ac82a3003466a4147801a3d1a09ac00d1a0503e600680f88263003413e412f801a1ec2096c00d25fd04a6006929c824b00347e44123801a230a090c00d1629041e0068b4e81e7003455840e1801a2bd206fc00d16f903660068b6481a700344aa40cf801a266a062c00d139502ce0068964815b003451a409d801a2f8204dc00d1801))) (q (q (ReplayFast.packedGroup 6 0x6041548f7b006e01fc11b816500760734106820f0a164ca40f6911b0f3e0e14528840304f200ac0778cb7198a32f412f80c68073086c05b80210406009484e8037046e0b145b4800d2556060415281bd000609ba01bcb69043602dc0108203198e009400692ab0302059401d801f0006011c08480f9039a1a1c017909d040e0b14170804f06023ed434d8b3908ce02c41ac8053006e00e413c810b050e07a410f80ee801b086c05b8021003e000c0238203004a2da408f80f121de0032029c1cd009e0c047da869b00722422006c00d03a5013e2bc8248808f02dc162909d043600845b4804721be000c0848085055206049554047816e0b1484e820d003e40bc0124043802642741078cc70086028c0f040438392000434381d9006f049407c812d052900960098025045e013a01ac25725ea014a012c0130d0e00040db809b0cba007c01780c5013a00dc0e98035068a08943d387db254200940e340378d0e0004062802f0cba1744001804904ba0432012c22921dd004e03580130e02084c91d8397039241e48de85df00b2074c00081b7051625f49b882d101ae034428992bb0d0e011c02d815b0cba1b6a009c06b20f2084c91d85df00ee00040218013004a04cc04780ab006d010e10985df00c63eec021820a808f029c02381e080d70164092812d03a618dc00081b70d423c043b48687000606ac024819f238501663438003000218ec0db8143005e04b402480590eae1f243ed87a10002031404d8edb02ee4a840e4831f1a82071a02cc1430069013e004826900660004001810908b20cec0c888f30b463802004c68700060124027800900b2020433a806d092201ac0e6406d845208fc066805280d703ec02c802f0cbe00d4163404f8d0e06dc001806b003e2da435882c5260a047c0e680f90552045408b92ab009e03140948479013901ae3438131004e0314086814703960a5c38f870b1726037a02ec10701fa033a01dc179255500660bf8264802b35542358d588017174c589400388ae00642078003066a435c2298335050243bc0d081c70b4209fc6ad40038076005402e8003081e002c33a843b04220412005c019081e000c00a800b08aa463a02ec0190006103c005893c807700ec2298258802b006420783390456115422980190672005401d8003081e0174336866f0fba463a01dc06b08a601b401d8103035a04d41568ce880db01ac00c833908a6103c22a9309035a04d40368071055a4024716406d803201ac19c840f08a64c2409a81ad08aa0ffc0388cf080d70064207806b08a601b49848a910a823d4a036c06b08a611540d6813500d901c609a81ad039a399c07980ad00e101b61ff81a10262377a035c019081e43bc1fb8019020a000c126405da13a007c111816d0431006622b800303a6103c01380190136197403580190136114c04e8003004e074c31b8151091a12b411880c501be203403e875904fa0e4c017805d0d0d00669428453013a000c0a881d3081e047c34381b100da08c438181cd0dc2190c00c80c480db074c001806d0362047c229809d004e0544207848f0cc21a1c026870f096219bc8e2406d823e114c04e800302a2074c04d806d0966123c34381b1009901b604d865d0006009c0e9840f046201ae343870f003206da02ec0df0c76009c00f80a5021a0a140a385dd03960024062809500fa30d43c240458a3e050c0224059803217740044031807a053a00ec15b006a1434031817080370c947f640098042069c00480490c72006c2488661003a0acc15d800116d204840a38e9c803b002402480210062016400e868680b3007c0904031823e00bc00d80090092103431c803080130064000800916d2006c0bd80810a1a04ac66384ad081e16fc7ba8054809b198431d866909ca01aa004d00d0012491a00cc04d003e006202ac029042e455c2e683df1f390136000822d03a500de7ce937080430004013401d8036124433081a70186043200dc0cd198e08cc06a8021003a00dc7c4801b009a08d415982b7005209ac0ce404d846613bc0294037846600dc1148256806f008411980d5000200dc02984f502be077c15b40378042007411c83a2803b08cc127801c804308cc06a80090002020401b802104aa01b412b83e523bd00de91882b6804308cc000808100363e24010815d097600a415b823504ae171408040218d3a066c026401b8472094412b401980020292004c001030e020400483e90002061c9418cc70012020410b92850256074406681030cc2331c0008455195a140c00d819703a60544074831f01b2261a004c187001202842334009830e000416c80090102178c34381d300024a14066866117622a040b887cf0f2e073409e80190656012200cc1c703a6141402e8377237d00260009285019a047c0b884b103ca0122000c00103a6002400c92852506047c0668207004219bc25691c509620152010c00103a6002400c9285023e033494182070042035401b85e522c612c400180548043002494280cd023e0b6400081d30032141c3368021238901562e881e501c2041a01bc0090d2600040e980190ba2141c31b80cd01b240d2010c68b0962179407b4019801223a40174009801208842558cc7003204ac01b8055005e008416a82010e023d7c09f8fbb00c5015600081d300320024066811f0c6e) (ReplayFast.packedGroup 6 0x3c4144041800a000c28580410bc249fc1bf8126808300bc020850b010203442ee907a808300bc03a403f823e0f2c066402d80fe01045354025896602fa011c1950079008604280230c5e008416c912680470b64044843d01a100860008299034a021a00cc0910031005e00b88d1043604240868277005e01d403580591bb1005e03988d1007a00bc00b81cb052e1c84368809b0239005e017803d012e01fc540800c8027000403482f28003000416c8001011211141524001805e0002007c1f321420c9479a4001800a0ffc0004007887e15aa000c001001e001c355801302c6111c1534013800e000421f86aa800f001c009800113b632d4001805c8027003c03780010e7611ec21f806f0e7611ec2ac80d08003003c00980170002453c52d908f0d7d000600b80011fae4024847800713b601746fa80c300f602b45b14017810601b401f806480030274285806f000219b41bf805e801f000c002800f002e453c389925f00ca19bc03140178026005c65a80050042111c2219091199a34e469a805101ca05d408983c90d8a008c1ea900713c627546918ce9013234f2011c005001e005c01080231a6232d42238ccd01ca110c69c817502261b0c3598751212234d409b8007051a0dac5df85a5143e3284088814b0115008e00181388043003c0028003019211ec13686aa802f003c00180232171003e00280cf001e005c1ff86aa802f003c0678005002e00b41e84017801e033c002859d0042003c65a80050006005c012805d804e0ffc05d800701f600ca012c10d15fe02844ed8006802f003c65a90df004a34f44448f43004a34f400190df1112407c00b80fb15c9008629e83d0802f437c01288891a7a237407d901e801f004c00780c71fee18bc002914f1fae019c2ce80a924a2051404f400f8006003c8218985000a005c051859d01962342007c005229e000c00780a300ba02947eb90df03da0082051c005229e000c0328141130a028c00940cf887e111c0b440c9800a0ffa045cfa515fa34f202fc0650cda022c001805e8027000c00940bb87fe29b400340ad95020ffc00380ad13b606cc5a68195001900fe7da80bb014500861ff8007004200fc52e409f8102027c2ce92f90219031e7da80c70192028c03240c9800a423a063c003005e004a062c77f0e6d018e51b8012804302b401080c300c6043413b8e72804b04440128b2681870c940568b90817f2b7c5f1407b80fe4284192807a817719bc279403784c647840fb400b806e002a000c1b9000102e60a98000816f00dc75940b3806e1caa058c037035102be01b80b8815700dc4be40a7806e182a052c9d10001028e01b89d8814300dc78c409d9392000204dc0371305025e01b88da812b49ec0004093806e24c2048c03722b9023e01b92d6811b00dc965408ba1660002044d1910001021e3868000810b1a44000408388c6000203fc03715f501f601b8af280f700dc5774079806e2c2a03ac037035901ce01b890280e300dc589406f8b220002036c595000101ae01b828480d3196400040658cb60002031c03716090176329800080b7195c0004059806e112200fc01f134d014e159811f19c60332027c6d309d1002601b8008809300bc56640478002001c32c8d5a807b00dc54f4025838607c2003c00108ba001a008c0112142407a003c00714b634da003c007008e00946fc4007800e3f5c69b40078006011c7418d370002001c8a7816f0cb607cc3898ff724a200f2023d08f1a6d010e1ae8003230100b67c7873b0a660402003cd37000211747da8dbd008638b484790d7078e019c9bc8df91d06390c0548e77023200b422384450d6a3a1c74784410e861bd418383cd06a607e42a78145000d010e017803712622c1c0be82a4807b00dc2088eca807700041ff81b31179007e00f802f1501007e00f8b99006e000457d845d02122af449088d1031e00ec0178b91035a32bc61d865921ae0f1c0ed917314d500ee000803708b6281a00fc01f005e2e4200fc03b006e136c57d819317562af40d6810911a230ec0ed801f14d500ee8f1803a802700dc009403b957a197401d810c80272344009403b839e23441044017a1ae402403380651bea37e4055801700d20d746fb4039a1420cc201bc0b7000100ce6ae8b4c806309c40348e06805f116c000402b84fe2b62013c1891599009600188d0804302b453f401585120084012801519bd009613981f4804335641398d4a803b03341594013835a1124504400d81f601bc04b4009829206b2002c45d0003000c08680130d0e012406f849d0c720074000809b0cba19a43918005004e072c14b80f90066021a002c00d0011000600488e9000a000c000802f004203e4941820705b20004343801d036e0bec2f281830d1d0086343863b000200bc32f801d004200941c9805d01190096000801d036e4a1410292828043000401e401f80261a4425b928505b21a3434581c10aca449a009c005001b004c00080310006039a002c21b016e00845b4909d058a007c0238003001a08ec02180db21ee226434a82dd000a091c0e092ab0aca0212006c003016e086c010909d16d2080c01281cd02120034955803b030200dc11b80390056116447985a302762422015c0b7043600841018cc7004a007c5b4800d255602ec1308003008e042407c82c5213a)) (q (ReplayFast.packedGroup 5 0x14006805900222f4c009c27500710046017851f1da200bc5378bd280130b1c31086232201000600c8001021a001413d80030cf2002400a801111a20cec00f80fb00261a8c5cc401f926a24840e790a11c8d0046086827b003e153c086827b0052330c8f08011008602f4055854c8023043413d854f0052330c2f28d091a9a015c062801121be00dc7bf4029a11e00b43668e02802b2b4c55e90a1002a007c6a6908f1c01007e2c790d7198500565698abd2142234419d8013821a391c6a6869901890026000810d000a09ec00181c903ba18741e38009003e330c4688013035e2b4c55e82331a2a2aba009c01f00020014001810d04f607744688095002a009c07d80131731007e0008005000629ec30e810d04f6179c2a7867900222e8c46e81fd127d000600280030bce153c2f2801f1746237449f80fb0002072414b87210eda0a4c5bb4001821a24fc5d180fb04f6153c00086cd005200c46844001974624fc08680fb04f6153c000802d1a12015c018ccc3039600dc0848bf3151d00a636687e3198602ac021401f8bca211c2ee850d2119004e08680130cba000c54084cb0cf2073c15e86f30b9e01dc8d98029006229ac00f905105760872018c19500c2465a014c67b1e222d340df872e802b197449a88f9125e0af448c4013821a01cc00980050a9e1b340018005002609ec2f7854f0886357c33d8d43004a00540768a85005e0d748008091008e00a467a810f02121ba409b81988027000c03f800504f6179c2a78071007a01cc07d80010aae00bc0168d19198647848c081f703f6278c009402da1ae423c18480311c010006000908f1c05000605c8000805310ac00040258532000200cc0690001005614d80008013016c0004007800201a40038005200d001e017800700120104002802100ea08cc256818b0049001e000805b01aa001c00080090082077401780b7050601d42cb8fb51dbe024c0bc8160800f000414c8009005e01d404082b10a2603442db8006801f01fc01692808013000402d802f00ea003c0ab80091dbe035415982b7015e0a6411d8596801f00bc03a8021011a024405b8041001e19d42568233029a00641599079056e089c13084f70a4e0d0c00a400f800200bc03a80510042023402d8091016e01040d780d5011e02cc304811f02f204ac0668ca301260064130800300ba03b4014843f01a2058c281810d0fc6012c00287e30392003c2d48b4c80bb000401081bb0ae20a742b3405182aa02c40ac808e802b001400a400f8b9e32c4538800f1a92075405a876b075a1e5c2978f5c804b198410a8a81232a01446908025223101465408b911fda) (q (ReplayFast.packedGroup 4 0x2024003810900ea01644688de1000a161413f893a8013050c003c0030042000447c8945124224d421489190a7e12740604001805e000c003865d0002002407d807f0c762a040138195001a479c007400d80060024468800101f601fc0138195000e00340228b98801b000c0868a810cba01fc31d81cf001a3d3c15d82b3003a047c259804c801b000c8f140078006000400480fb00422eaa000c02f159a008c0018abd005e2b34003800105760084159803f15c9001e00182bf001100060018009005e2b34468803d021a06540028001000e003413a8ad30a16032c675802503cd0036017800500022b3401e81950075001e015803a800300845728007014e296c56c802b00023582004c00d001200f4009811d0da23c52009c009007a0654024400d8006002401e8abd00422b9415d82b3023e00bc566800d17a225da004c02f0011003600e876500a5002e1198229019a095c0c680348013000c006807f150204340048079000a004a004c003001a01fc5408009002a002c03e40159a521f9c18f81c925ed00462ee8d290fce14345ad80e300962eec068805504a63f12006c00500220654017800315020034019804e8023000c0178a811722043400a801114fe42ec94981cb23fa34a200ac00317222a040044011800600bc0868b911502) (ReplayFast.packedGroup 1 0x19005e000c003800110120014478801700220202002c00300022484004893f001a2464707800b000a006a006c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31579 : (runProg 6 (evenMask 217) (s31579,get4 s31579 0) p31579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h84 h90 h91 h93 h94 h102 h107 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31579 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4030 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R Z2078 u102 102),(R (R Z5872 u56 56) u120 120),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2869,Z7150,Z2869,Z2869⟩⟩,⟨⟨Z269,(R Z4523 u102 102),Z269,Z269⟩,⟨Z1222,Z5296,Z1222,Z1222⟩,⟨Z2336,(R Z6566 u28 28),Z2336,Z2336⟩,⟨(R Z3234 u64 64),(R Z7742 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z473,(R Z4834 u76 76),Z473,Z473⟩,⟨(R Z1656 u94 94),(R (R Z5629 u56 56) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2504,(R Z6799 u4 4),Z2504,Z2504⟩,Z3519⟩,⟨⟨(R u71 Z742 71),Z4987,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u108 Z1858 108),(R Z5752 u102 102),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2676,Z6900,Z2676,Z2676⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4111 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨Z2136,(R Z6018 u4 4),Z2136,Z2136⟩,⟨(R u57 Z2943 57),(R Z7401 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4627,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5351 u90 90),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u62 Z2368 62),(R (R Z6721 u4 4) u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3321⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1718,(R (R Z5669 u56 56) u120 120),Z1718,Z1718⟩,⟨Z2572,(R Z6822 u4 4),Z2572,Z2572⟩,Z3569⟩,⟨⟨Z798,Z5014,Z798,Z798⟩,⟨(R Z1919 u102 102),Z5781,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6965,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4211 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1123 u94 94),(R Z5204 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6134,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7520,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,Z4719,Z334,Z334⟩,⟨(R Z1577 u29 29),(R Z5381 u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u107 Z2428 107),(R Z6745 u4 4),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3390⟩,⟨⟨(R Z675 u30 30),(R Z4900 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1762,(R (R Z5706 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2602,(R Z6851 u4 4),Z2602,Z2602⟩,Z3644⟩,⟨⟨(R u65 Z849 65),(R (R Z5044 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2758,Z7016,Z2758,Z2758⟩,Z3863⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4422,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),(R Z5267 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2280 108),Z6382,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7625,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4764 u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1606,(R Z5414 u90 90),Z1606,Z1606⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6777 u4 4),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3454⟩,⟨⟨(R Z703 u94 94),Z4932,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1819,(R Z5734 u102 102),Z1819,Z1819⟩,⟨Z2649,(R Z6883 u4 4),Z2649,Z2649⟩,Z3691⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5072 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R (R Z5850 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2816 126),Z7080,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4040 u56 56) u76 76) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u29 29),(R Z5151 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5958 u4 4),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z2875 u120 120),(R Z7217 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z287,(R (R (R Z4542 u56 56) u102 102) u120 120),Z287,Z287⟩,⟨(R Z1232 u120 120),Z5301,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2345 u125 125),Z6666,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7752 u28 28),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4839 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),Z5639,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z6804 u4 4),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3530⟩,⟨⟨(R u71 Z751 71),Z4995,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z1862 108),(R (R Z5765 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2686,(R Z6922 u28 28),Z2686,Z2686⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4143 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1095,Z1095⟩,⟨(R Z2160 u44 44),Z6030,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2947 57),(R Z7445 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4651,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z5365 u90 90) u102 102),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u126 Z2386 126),(R Z6726 u4 4),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3331⟩,⟨⟨Z629,(R (R (R Z4880 u56 56) u76 76) u120 120),Z629,Z629⟩,⟨Z1726,Z5689,Z1726,Z1726⟩,⟨Z2581,(R Z6833 u4 4),Z2581,Z2581⟩,Z3611⟩,⟨⟨(R Z805 u76 76),Z5019,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1923,(R (R Z5786 u56 56) u120 120),Z1923,Z1923⟩,⟨Z2735,Z6975,Z2735,Z2735⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4227,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u94 94),Z5241,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2226 107),Z6162,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3071,Z7559,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4733 u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1582 93),(R Z5396 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2433 107),(R Z6751 u4 4),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3428⟩,⟨⟨Z679,(R Z4908 u84 84),Z679,Z679⟩,⟨Z1771,(R Z5712 u102 102),Z1771,Z1771⟩,⟨Z2610,(R Z6858 u4 4),Z2610,Z2610⟩,Z3651⟩,⟨⟨Z864,Z5053,Z864,Z864⟩,⟨(R u7 Z1992 7),Z5834,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2767 u125 125),Z7024,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3873⟩⟩,⟨⟨⟨Z194,Z4467,Z194,Z194⟩,⟨(R u71 Z1167 71),Z5273,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z6442,Z2295,Z2295⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7646 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4773 u76 76) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5594,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z6783 u4 4) u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3469⟩,⟨⟨(R u7 Z710 7),(R Z4940 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1839 u44 44),(R Z5739 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2658,Z6887,Z2658,Z2658⟩,Z3710⟩,⟨⟨(R Z938 u27 27),(R (R Z5086 u84 84) u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2032,Z5858,Z2032,Z2032⟩,⟨Z2839,(R Z7085 u28 28),Z2839,Z2839⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4059 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1056,(R Z5156 u84 84),Z1056,Z1056⟩,⟨(R u121 Z2115 121),(R Z5978 u4 4),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2934 57),Z7308,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4559,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5308,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z6710,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3291 126),(R Z7761 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4849 u76 76) u102 102),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1694 65),Z5646,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z6810 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3545⟩,⟨⟨Z771,(R Z5004 u102 102),Z771,Z771⟩,⟨Z1871,(R (R Z5771 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2694,Z6940,Z2694,Z2694⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4170 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 Z2166 108),Z6055,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),Z7467,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4671,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5371 u90 90) u102 102),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2401,(R Z6735 u4 4),Z2401,Z2401⟩,Z3372⟩,⟨⟨(R u93 Z641 93),(R Z4888 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1741,Z5694,Z1741,Z1741⟩,⟨Z2586,(R (R Z6840 u4 4) u28 28),Z2586,Z2586⟩,Z3616⟩,⟨⟨(R Z810 u76 76),(R (R Z5033 u56 56) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1931,Z5819,Z1931,Z1931⟩,⟨Z2744,Z6980,Z2744,Z2744⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4271 u90 90) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z5257,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6311 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7589 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1588,(R Z5404 u90 90),Z1588,Z1588⟩,⟨(R u107 Z2439 107),(R Z6757 u4 4),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3437⟩,⟨⟨Z685,(R Z4917 u84 84),Z685,Z685⟩,⟨(R Z1790 u43 43),(R Z5716 u102 102),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2619,(R Z6867 u4 4),Z2619,Z2619⟩,Z3663⟩,⟨⟨Z882,(R (R Z5057 u84 84) u90 90),Z882,Z882⟩,⟨(R u7 Z1997 7),Z5839,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2777 62),Z7036,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4486,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z5286,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2319,Z6502,Z2319,Z2319⟩,⟨(R u126 Z3204 126),Z7675,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1640,(R Z5604 u102 102),Z1640,Z1640⟩,⟨(R u108 Z2487 108),(R Z6788 u4 4),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3498⟩,⟨⟨(R u7 Z720 7),(R Z4945 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1848,(R (R (R Z5744 u56 56) u102 102) u120 120),Z1848,Z1848⟩,⟨(R Z2664 u123 123),(R Z6891 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3733⟩,⟨⟨(R u91 Z954 91),(R Z5123 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2045,(R (R Z5863 u56 56) u120 120),Z2045,Z2045⟩,⟨(R Z2848 u56 56),Z7107,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R Z5174 u84 84),Z1072,Z1072⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5994 u4 4),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2939 57),Z7338,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4570,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z1372 91),(R (R Z5341 u90 90) u102 102),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2362 62),(R Z6717 u4 4),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3303 126),Z7835,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z547,(R (R (R (R Z4856 u56 56) u76 76) u102 102) u120 120),Z547,Z547⟩,⟨(R u65 Z1701 65),(R Z5656 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),(R Z6816 u4 4),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3551⟩,⟨⟨Z782,(R (R (R Z5009 u56 56) u102 102) u120 120),Z782,Z782⟩,⟨Z1897,(R (R Z5776 u56 56) u120 120),Z1897,Z1897⟩,⟨(R Z2713 u120 120),Z6957,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R Z5198 u90 90),Z1108,Z1108⟩,⟨(R u108 Z2177 108),Z6094,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7506,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4699 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5377 u90 90),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2417,(R Z6740 u4 4),Z2417,Z2417⟩,Z3382⟩,⟨⟨Z653,(R Z4893 u76 76),Z653,Z653⟩,⟨Z1758,Z5701,Z1758,Z1758⟩,⟨Z2593,(R (R Z6845 u4 4) u28 28),Z2593,Z2593⟩,Z3632⟩,⟨⟨(R u1 Z823 1),(R (R Z5039 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1948,Z5823,Z1948,Z1948⟩,⟨Z2751,(R Z6993 u28 28),Z2751,Z2751⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5262 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6358,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u108 Z3117 108),(R Z7594 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2451,(R Z6771 u4 4),Z2451,Z2451⟩,Z3446⟩,⟨⟨Z693,(R Z4926 u102 102),Z693,Z693⟩,⟨(R u107 Z1799 107),(R (R (R Z5729 u56 56) u102 102) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2642,(R Z6875 u4 4),Z2642,Z2642⟩,Z3675⟩,⟨⟨Z909,(R Z5067 u84 84),Z909,Z909⟩,⟨(R u71 Z2013 71),Z5846,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2790 62),Z7071,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4503 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u56 56),Z5291,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2328,(R Z6534 u28 28),Z2328,Z2328⟩,⟨Z3211,(R Z7695 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z453,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z453,Z453⟩,⟨Z1650,Z5611,Z1650,Z1650⟩,⟨(R u108 Z2493 108),(R Z6794 u4 4),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3505⟩,⟨⟨(R u71 Z733 71),(R Z4950 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u108 Z1853 108),(R Z5748 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2669,Z6895,Z2669,Z2669⟩,Z3739⟩,⟨⟨Z971,(R (R Z5138 u84 84) u102 102),Z971,Z971⟩,⟨(R Z2055 u56 56),Z5868,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2864,(R Z7132 u28 28),Z2864,Z2864⟩,(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4035 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R Z5146 u84 84) u102 102),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5875 u4 4),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R Z2872 u120 120),Z7156,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z270,(R Z4527 u102 102),Z270,Z270⟩,⟨(R Z1229 u84 84),Z5297,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2339,Z6594,Z2339,Z2339⟩,⟨(R Z3235 u64 64),(R Z7743 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z484,(R (R (R Z4835 u56 56) u76 76) u120 120),Z484,Z484⟩,⟨(R Z1658 u94 94),Z5634,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2507,(R Z6800 u4 4),Z2507,Z2507⟩,Z3521⟩,⟨⟨(R u71 Z745 71),(R (R Z4988 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 Z1859 108),Z5761,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2680,Z6905,Z2680,Z2680⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4123 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5181 u84 84),Z1088,Z1088⟩,⟨Z2154,(R Z6022 u4 4),Z2154,Z2154⟩,⟨(R u57 Z2944 57),(R Z7413 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4639 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R u126 Z2377 126),(R Z6723 u4 4),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3322⟩,⟨⟨Z621,(R Z4866 u76 76),Z621,Z621⟩,⟨Z1720,Z5670,Z1720,Z1720⟩,⟨Z2573,(R (R Z6829 u4 4) u28 28),Z2573,Z2573⟩,Z3570⟩,⟨⟨Z799,Z5015,Z799,Z799⟩,⟨(R Z1920 u102 102),(R (R Z5783 u56 56) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6969,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4215,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6146,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u57 Z3019 57),(R Z7526 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4721 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1578 u27 27),(R Z5393 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2429,(R Z6746 u4 4),Z2429,Z2429⟩,Z3424⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4901 u56 56) u76 76) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1763 u102 102),(R Z5709 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2605,(R Z6854 u4 4),Z2605,Z2605⟩,Z3645⟩,⟨⟨(R u65 Z853 65),(R (R Z5048 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),Z5831,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,Z7020,Z2761,Z2761⟩,Z3864⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4431,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),Z5269,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2282 108),Z6394,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u62 Z3181 62),Z7626,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z387,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z387,Z387⟩,⟨Z1614,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1614,Z1614⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6779 u4 4),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3455⟩,⟨⟨(R Z704 u94 94),(R (R Z4934 u56 56) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1821,(R (R (R Z5735 u56 56) u102 102) u120 120),Z1821,Z1821⟩,⟨Z2651,Z6884,Z2651,Z2651⟩,Z3696⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5077 u84 84) u90 90) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2022 71),(R (R Z5851 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2821 u102 102) u120 120),Z7081,(R (R Z2821 u102 102) u120 120),(R (R Z2821 u102 102) u120 120)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4042 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,(R Z5153 u84 84),Z1046,Z1046⟩,⟨Z2083,(R Z5962 u4 4),Z2083,Z2083⟩,⟨(R Z2876 u120 120),Z7225,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z290,(R (R (R Z4543 u56 56) u102 102) u120 120),Z290,Z290⟩,⟨(R (R Z1233 u84 84) u120 120),Z5302,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2346 u125 125),Z6669,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z7753 u28 28),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4843 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R (R Z5640 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6805 u4 4),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3531⟩,⟨⟨Z758,Z4998,Z758,Z758⟩,⟨Z1863,Z5766,Z1863,Z1863⟩,⟨(R Z2687 u56 56),Z6926,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R (R Z4147 u84 84) u102 102),Z35,Z35⟩,⟨(R Z1097 u30 30),(R Z5186 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2161,Z6031,Z2161,Z2161⟩,⟨(R u121 Z2951 121),(R Z7447 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4659,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1427 91),(R (R Z5366 u90 90) u102 102),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2390 126),(R Z6729 u4 4),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3333⟩,⟨⟨(R u93 Z631 93),(R Z4883 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1729,(R (R Z5690 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2582,(R Z6834 u4 4),Z2582,Z2582⟩,Z3613⟩,⟨⟨(R Z806 u76 76),Z5020,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1925,(R (R Z5787 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2740,Z6976,Z2740,Z2740⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4243 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R (R Z5244 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u107 Z2228 107),Z6163,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7568 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4744 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1583 93),(R Z5397 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,(R Z6753 u4 4),Z2435,Z2435⟩,Z3430⟩,⟨⟨Z680,(R (R Z4910 u84 84) u102 102),Z680,Z680⟩,⟨(R Z1787 u43 43),(R Z5713 u102 102),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2611,(R Z6860 u4 4),Z2611,Z2611⟩,Z3656⟩,⟨⟨Z875,(R (R Z5054 u56 56) u120 120),Z875,Z875⟩,⟨(R u7 Z1993 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2769 u125 125),Z7025,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4470 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z6450,Z2310,Z2310⟩,⟨(R u126 Z3200 126),(R Z7647 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4776 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1637,(R (R Z5595 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u108 Z2481 108),(R Z6784 u4 4),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3470⟩,⟨⟨(R u7 Z713 7),(R (R Z4941 u90 90) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R (R Z5740 u56 56) u102 102) u120 120),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R Z2660 u123 123),Z6888,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3712⟩,⟨⟨Z940,(R (R Z5087 u84 84) u90 90),Z940,Z940⟩,⟨Z2035,Z5859,Z2035,Z2035⟩,⟨Z2840,Z7093,Z2840,Z2840⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1058 93),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2117 121),(R Z5982 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2935 57),(R Z7322 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4563,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5309,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),Z6711,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3293 126),(R Z7768 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4852 u76 76) u102 102),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u65 Z1695 65),(R (R Z5647 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R Z6811 u4 4),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3546⟩,⟨⟨Z774,(R Z5005 u102 102),Z774,Z774⟩,⟨Z1879,Z5772,Z1879,Z1879⟩,⟨Z2695,Z6945,Z2695,Z2695⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1103,Z1103⟩,⟨Z2171,Z6058,Z2171,Z2171⟩,⟨Z2965,Z7481,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4681 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5372 u90 90) u102 102),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2404,(R Z6737 u4 4),Z2404,Z2404⟩,Z3373⟩,⟨⟨(R u93 Z644 93),(R Z4890 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1746,(R (R Z5695 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2589,(R (R Z6841 u4 4) u28 28),Z2589,Z2589⟩,Z3618⟩,⟨⟨Z811,Z5034,Z811,Z811⟩,⟨Z1935,(R (R Z5820 u56 56) u120 120),Z1935,Z1935⟩,⟨Z2745,(R Z6982 u28 28),Z2745,Z2745⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5258 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6331,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u108 Z3114 108),(R Z7590 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4749 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1589,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1589,Z1589⟩,⟨(R u107 Z2440 107),(R Z6759 u4 4),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3439⟩,⟨⟨Z687,(R (R (R Z4918 u56 56) u84 84) u120 120),Z687,Z687⟩,⟨(R Z1791 u43 43),(R Z5725 u102 102),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2620,(R Z6868 u4 4),Z2620,Z2620⟩,Z3665⟩,⟨⟨Z884,(R (R Z5062 u84 84) u102 102),Z884,Z884⟩,⟨(R u71 Z2007 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2780 62),Z7046,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4490,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z5288,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2320,Z6506,Z2320,Z2320⟩,⟨(R u126 Z3205 126),(R Z7689 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4782 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1641,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1641,Z1641⟩,⟨Z2489,(R Z6790 u4 4),Z2489,Z2489⟩,Z3500⟩,⟨⟨(R u7 Z722 7),(R Z4946 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u108 Z1849 108),(R Z5745 u102 102),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2665 u123 123),Z6892,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3735⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2052,Z5865,Z2052,Z2052⟩,⟨(R Z2850 u56 56),(R Z7108 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4007 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5998 u4 4),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2940 57),(R Z7356 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4579 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u91 Z1373 91),(R Z5344 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2364 62),(R Z6718 u4 4),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3306 126),Z7848,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R Z4858 u76 76) u102 102),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R Z5657 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R Z6817 u4 4),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3564⟩,⟨⟨Z787,(R Z5010 u102 102),Z787,Z787⟩,⟨Z1909,Z5777,Z1909,Z1909⟩,⟨(R (R Z2714 u84 84) u120 120),Z6959,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4187 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,(R Z5200 u90 90),Z1109,Z1109⟩,⟨Z2187,Z6111,Z2187,Z2187⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7509,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4700 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,(R Z5378 u90 90),Z1553,Z1553⟩,⟨(R Z2423 u43 43),(R Z6741 u4 4),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3385⟩,⟨⟨Z654,(R (R (R Z4895 u56 56) u76 76) u120 120),Z654,Z654⟩,⟨(R Z1759 u102 102),(R (R Z5702 u56 56) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2596,(R (R Z6846 u4 4) u28 28),Z2596,Z2596⟩,Z3633⟩,⟨⟨(R u65 Z840 65),Z5040,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,Z5824,Z1949,Z1949⟩,⟨Z2752,(R Z6995 u28 28),Z2752,Z2752⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5264 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3119 u123 123),(R Z7595 u28 28),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4755 u76 76) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1594 93),(R Z5410 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2454,(R Z6772 u4 4),Z2454,Z2454⟩,Z3449⟩,⟨⟨(R Z699 u94 94),Z4927,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u107 Z1805 107),(R Z5730 u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2643,(R Z6876 u4 4),Z2643,Z2643⟩,Z3677⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5069 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R (R Z5847 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2792 62),(R Z7072 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3882⟩⟩,⟨⟨⟨Z247,(R (R Z4504 u56 56) u120 120),Z247,Z247⟩,⟨(R Z1206 u56 56),Z5292,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2330,(R Z6542 u28 28),Z2330,Z2330⟩,⟨Z3231,(R Z7696 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z456,(R (R Z4797 u76 76) u90 90),Z456,Z456⟩,⟨Z1651,(R (R Z5614 u56 56) u120 120),Z1651,Z1651⟩,⟨(R u108 Z2497 108),(R Z6795 u4 4),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3506⟩,⟨⟨(R u71 Z736 71),(R Z4951 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1854,(R Z5749 u102 102),Z1854,Z1854⟩,⟨Z2670,Z6896,Z2670,Z2670⟩,Z3741⟩,⟨⟨Z974,(R (R Z5141 u84 84) u102 102),Z974,Z974⟩,⟨Z2061,(R (R Z5869 u56 56) u120 120),Z2061,Z2061⟩,⟨Z2865,(R Z7135 u28 28),Z2865,Z2865⟩,(R Z4019 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z5149 u84 84),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5947,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z2873 u120 120),Z7158,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z271,(R Z4530 u102 102),Z271,Z271⟩,⟨(R (R Z1230 u84 84) u120 120),Z5299,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2342 u125 125),Z6622,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3247,(R Z7746 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4837 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1659,(R (R Z5635 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z6801 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3527⟩,⟨⟨(R u71 Z746 71),Z4990,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1860,Z5762,Z1860,Z1860⟩,⟨Z2681,Z6911,Z2681,Z2681⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4126 u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1089,(R Z5182 u84 84),Z1089,Z1089⟩,⟨(R Z2157 u44 44),(R Z6026 u4 4),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2945 57),(R Z7424 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4640 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z5362 u90 90),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R u126 Z2380 126),(R Z6724 u4 4),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3326⟩,⟨⟨(R Z625 u29 29),(R Z4867 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1723,(R (R Z5684 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2576,(R Z6831 u4 4),Z2576,Z2576⟩,Z3606⟩,⟨⟨Z800,Z5017,Z800,Z800⟩,⟨(R Z1921 u102 102),Z5784,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2719,Z6970,Z2719,Z2719⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4223,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R Z5206 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6150,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u57 Z3020 57),(R Z7529 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4723 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2430,(R Z6747 u4 4),Z2430,Z2430⟩,Z3425⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4902 u56 56) u76 76) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1764 u102 102),(R Z5710 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2607,(R Z6856 u4 4),Z2607,Z2607⟩,Z3647⟩,⟨⟨(R u65 Z856 65),(R (R Z5051 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R (R Z5832 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2764,Z7021,Z2764,Z2764⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4439,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5271,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2285 108),Z6406,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u62 Z3182 62),(R Z7633 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4768 u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5416 u56 56) u90 90) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),(R Z6780 u4 4),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3456⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨Z1824,(R Z5736 u102 102),Z1824,Z1824⟩,⟨Z2652,Z6885,Z2652,Z2652⟩,Z3707⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R (R Z5854 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,Z7083,Z2825,Z2825⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4046 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1051 93),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2089 57),(R Z5970 u4 4),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2877,(R Z7252 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z294,(R Z4549 u102 102),Z294,Z294⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5304 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2348,Z6682,Z2348,Z2348⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7754 u28 28),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4845 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),Z5641,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),(R Z6807 u4 4),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3533⟩,⟨⟨Z768,(R (R Z4999 u56 56) u120 120),Z768,Z768⟩,⟨(R u108 Z1864 108),Z5767,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2689 u56 56),Z6934,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4150 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2162 u44 44),Z6046,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z2952 121),(R Z7448 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4662 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5367 u90 90) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),(R Z6731 u4 4),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3337⟩,⟨⟨Z632,(R Z4885 u76 76),Z632,Z632⟩,⟨Z1732,Z5692,Z1732,Z1732⟩,⟨Z2584,(R Z6837 u4 4),Z2584,Z2584⟩,Z3614⟩,⟨⟨(R Z807 u76 76),Z5029,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1928,Z5788,Z1928,Z1928⟩,⟨Z2741,Z6977,Z2741,Z2741⟩,Z3823⟩⟩,⟨⟨⟨Z87,(R Z4263 u90 90),Z87,Z87⟩,⟨(R u7 Z1132 7),(R Z5247 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2230 107),Z6166,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7578 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4745 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1585 91),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2437,(R (R Z6754 u4 4) u28 28),Z2437,Z2437⟩,Z3433⟩,⟨⟨Z682,(R Z4911 u84 84),Z682,Z682⟩,⟨Z1788,(R (R (R Z5714 u56 56) u102 102) u120 120),Z1788,Z1788⟩,⟨Z2612,(R Z6861 u4 4),Z2612,Z2612⟩,Z3658⟩,⟨⟨Z877,(R (R Z5055 u56 56) u120 120),Z877,Z877⟩,⟨(R u7 Z1995 7),(R (R Z5836 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2770 u125 125),Z7026,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4472 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z5276,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2316,Z6486,Z2316,Z2316⟩,⟨(R u126 Z3201 126),(R Z7649 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4777 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1638,(R Z5598 u102 102),Z1638,Z1638⟩,⟨(R u108 Z2485 108),(R Z6785 u4 4),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3471⟩,⟨⟨(R u7 Z714 7),(R Z4942 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1845,(R Z5741 u102 102),Z1845,Z1845⟩,⟨(R Z2661 u123 123),Z6889,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3713⟩,⟨⟨(R Z942 u27 27),(R (R Z5116 u84 84) u102 102),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2041,(R (R Z5860 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2842,(R Z7097 u28 28),Z2842,Z2842⟩,(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4079 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1064 93),(R Z5170 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2119 121),(R Z5986 u4 4),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2936 57),Z7326,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4566,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1312 u28 28),(R (R Z5310 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2358 62),(R Z6713 u4 4),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3294 126),Z7825,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z4853 u76 76) u102 102),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u65 Z1698 65),(R (R Z5650 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6813 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3547⟩,⟨⟨Z777,(R Z5006 u102 102),Z777,Z777⟩,⟨Z1893,Z5773,Z1893,Z1893⟩,⟨Z2700,Z6947,Z2700,Z2700⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z5192 u84 84),Z1105,Z1105⟩,⟨(R u108 Z2173 108),Z6059,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4683 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5374 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2411,(R (R Z6738 u4 4) u28 28),Z2411,Z2411⟩,Z3375⟩,⟨⟨Z647,(R (R (R Z4891 u56 56) u76 76) u120 120),Z647,Z647⟩,⟨Z1752,Z5696,Z1752,Z1752⟩,⟨Z2590,(R (R Z6842 u4 4) u28 28),Z2590,Z2590⟩,Z3619⟩,⟨⟨(R u1 Z814 1),Z5036,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z5821,Z1937,Z1937⟩,⟨Z2746,Z6986,Z2746,Z2746⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5260 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6342,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3115,(R Z7591 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z364 71),(R Z4750 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5406 u90 90),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u107 Z2444 107),(R Z6762 u4 4),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3441⟩,⟨⟨Z689,(R Z4919 u84 84),Z689,Z689⟩,⟨(R u107 Z1796 107),(R Z5726 u102 102),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2623,(R Z6869 u4 4),Z2623,Z2623⟩,Z3670⟩,⟨⟨Z887,(R Z5063 u84 84),Z887,Z887⟩,⟨(R u71 Z2010 71),Z5841,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2781 62),(R Z7058 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4501 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R Z5289 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2321,Z6514,Z2321,Z2321⟩,⟨(R u126 Z3207 126),(R Z7691 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R (R Z4793 u76 76) u90 90),Z440,Z440⟩,⟨Z1642,(R Z5606 u102 102),Z1642,Z1642⟩,⟨Z2490,(R Z6791 u4 4),Z2490,Z2490⟩,Z3501⟩,⟨⟨(R u7 Z723 7),(R Z4948 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1850,(R Z5746 u102 102),Z1850,Z1850⟩,⟨Z2666,Z6893,Z2666,Z2666⟩,Z3737⟩,⟨⟨(R u91 Z961 91),(R Z5131 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2053 u56 56),(R (R Z5866 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2862,(R Z7129 u28 28),Z2862,Z2862⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R Z5178 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z6002 u4 4),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),Z7365,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4587,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1375 91),(R Z5346 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2365 62),(R Z6719 u4 4),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R Z3315 u120 120)⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4862 u76 76),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u65 Z1704 65),(R (R (R Z5660 u56 56) u102 102) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,(R (R Z6819 u4 4) u28 28),Z2556,Z2556⟩,Z3566⟩,⟨⟨Z788,(R Z5011 u102 102),Z788,Z788⟩,⟨Z1911,Z5779,Z1911,Z1911⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6961 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4191 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R Z5201 u90 90),Z1112,Z1112⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6114,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7510,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4702,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1563,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1563,Z1563⟩,⟨(R Z2426 u43 43),(R Z6742 u4 4),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3386⟩,⟨⟨Z657,(R Z4897 u76 76),Z657,Z657⟩,⟨(R Z1760 u102 102),Z5703,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2598,(R (R Z6847 u4 4) u28 28),Z2598,Z2598⟩,Z3635⟩,⟨⟨(R u65 Z843 65),Z5041,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,(R (R Z5825 u56 56) u120 120),Z1977,Z1977⟩,⟨Z2755,(R Z6996 u28 28),Z2755,Z2755⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6370,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4761 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1595 93),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2463,(R Z6773 u4 4),Z2463,Z2463⟩,Z3451⟩,⟨⟨(R Z701 u94 94),Z4929,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1814,(R Z5731 u102 102),Z1814,Z1814⟩,⟨Z2645,(R Z6877 u4 4),Z2645,Z2645⟩,Z3689⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z5848,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2803 126),Z7076,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3883⟩⟩,⟨⟨⟨Z267,(R Z4514 u102 102),Z267,Z267⟩,⟨(R Z1207 u56 56),Z5294,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2332,(R Z6558 u28 28),Z2332,Z2332⟩,⟨(R Z3232 u64 64),Z7725,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z459,(R (R Z4798 u76 76) u90 90),Z459,Z459⟩,⟨(R Z1654 u94 94),Z5626,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2498 108),(R (R Z6796 u4 4) u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3510⟩,⟨⟨(R u71 Z739 71),(R Z4980 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 Z1855 108),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2674,Z6898,Z2674,Z2674⟩,Z3750⟩,⟨⟨Z977,(R (R Z5142 u84 84) u102 102),Z977,Z977⟩,⟨Z2074,(R (R Z5870 u56 56) u120 120),Z2074,Z2074⟩,⟨Z2866,Z7146,Z2866,Z2866⟩,(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5150 u84 84),Z1023,Z1023⟩,⟨(R Z2081 u120 120),(R Z5954 u4 4),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2874 u120 120),Z7165,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z284,(R Z4531 u102 102),Z284,Z284⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5300 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2344 u125 125),Z6646,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3257,(R Z7749 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4838 u76 76) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1663 1),Z5637,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z6803 u4 4),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3528⟩,⟨⟨(R u71 Z748 71),(R Z4991 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u108 Z1861 108),Z5764,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2682,Z6920,Z2682,Z2682⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4127 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1092,(R Z5183 u84 84),Z1092,Z1092⟩,⟨(R Z2159 u44 44),Z6029,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2946 57),Z7428,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4647,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z5363 u90 90) u102 102),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R u126 Z2384 126),(R Z6725 u4 4),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3328⟩,⟨⟨(R u93 Z628 93),(R Z4879 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1724,Z5686,Z1724,Z1724⟩,⟨Z2579,(R Z6832 u4 4),Z2579,Z2579⟩,Z3610⟩,⟨⟨Z804,(R (R Z5018 u56 56) u120 120),Z804,Z804⟩,⟨(R Z1922 u102 102),Z5785,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2723,(R Z6972 u28 28),Z2723,Z2723⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4226,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),(R Z5207 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6158,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u57 Z3029 57),Z7544,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4727 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1581 93),(R Z5395 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2431,(R Z6750 u4 4),Z2431,Z2431⟩,Z3427⟩,⟨⟨(R Z678 u30 30),(R Z4903 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1765,(R Z5711 u102 102),Z1765,Z1765⟩,⟨Z2608,(R Z6857 u4 4),Z2608,Z2608⟩,Z3649⟩,⟨⟨(R Z859 u89 89),Z5052,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u7 Z1990 7),Z5833,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2766 u125 125),Z7022,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4459 u56 56) u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z5272,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z6410 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u62 Z3191 62),Z7641,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4771 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5417 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6782 u4 4),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3458⟩,⟨⟨(R u7 Z707 7),Z4936,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1830,(R Z5737 u102 102),Z1830,Z1830⟩,⟨Z2655,Z6886,Z2655,Z2655⟩,Z3708⟩,⟨⟨Z917,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z917,Z917⟩,⟨Z2030,(R (R Z5857 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2836,Z7084,Z2836,Z2836⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1054 93),(R Z5155 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5974 u4 4),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2933 57),(R Z7297 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4551 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 Z1245 57),(R (R Z5307 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2351 62),Z6702,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7760 u28 28),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨Z493,(R (R (R Z4846 u56 56) u76 76) u120 120),Z493,Z493⟩,⟨(R u65 Z1692 65),Z5642,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R (R Z6808 u4 4) u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩,⟨⟨Z770,(R Z5002 u102 102),Z770,Z770⟩,⟨Z1867,Z5768,Z1867,Z1867⟩,⟨(R Z2691 u56 56),(R Z6936 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4163 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),(R Z5188 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 Z2164 108),Z6054,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z2961 121),(R Z7451 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4663 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1487 93),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2396 u102 102),(R Z6733 u4 4),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3341⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1735,Z5693,Z1735,Z1735⟩,⟨Z2585,(R Z6838 u4 4),Z2585,Z2585⟩,Z3615⟩,⟨⟨(R Z809 u76 76),Z5032,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1929,Z5817,Z1929,Z1929⟩,⟨Z2743,Z6979,Z2743,Z2743⟩,Z3824⟩⟩,⟨⟨⟨Z88,(R Z4266 u90 90),Z88,Z88⟩,⟨(R u7 Z1135 7),(R (R Z5255 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2233 107),Z6226,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7588 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4747 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1586 91),(R Z5402 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u107 Z2438 107),(R Z6756 u4 4),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3434⟩,⟨⟨Z683,(R Z4914 u84 84),Z683,Z683⟩,⟨(R Z1789 u43 43),(R Z5715 u102 102),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,(R Z6864 u4 4),Z2613,Z2613⟩,Z3661⟩,⟨⟨Z879,Z5056,Z879,Z879⟩,⟨(R u7 Z1996 7),Z5837,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2772,Z7029,Z2772,Z2772⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4474,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z5285,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2318,(R Z6494 u28 28),Z2318,Z2318⟩,⟨(R u126 Z3202 126),Z7673,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4778 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1639,(R Z5602 u102 102),Z1639,Z1639⟩,⟨(R u108 Z2486 108),(R Z6786 u4 4),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3488⟩,⟨⟨(R u7 Z719 7),(R Z4944 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1847,(R Z5742 u102 102),Z1847,Z1847⟩,⟨(R Z2663 u123 123),Z6890,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3715⟩,⟨⟨(R Z943 u27 27),(R Z5120 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2043,(R (R Z5861 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2843,Z7105,Z2843,Z2843⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1067 93),(R Z5172 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5990 u4 4) u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2938 57),Z7337,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4567,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5311 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2360 62),(R Z6716 u4 4),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3302 126),Z7826,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z4855 u76 76) u102 102),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u65 Z1700 65),(R (R Z5651 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z6815 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3550⟩,⟨⟨Z780,(R Z5008 u102 102),Z780,Z780⟩,⟨Z1894,Z5775,Z1894,Z1894⟩,⟨Z2706,(R Z6949 u28 28),Z2706,Z2706⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,(R (R Z5197 u90 90) u102 102),Z1106,Z1106⟩,⟨(R u108 Z2175 108),Z6079,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7502 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4691,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5376 u90 90),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2415,(R Z6739 u4 4),Z2415,Z2415⟩,Z3380⟩,⟨⟨Z652,(R Z4892 u76 76),Z652,Z652⟩,⟨Z1754,(R (R Z5699 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2592,(R (R Z6843 u4 4) u28 28),Z2592,Z2592⟩,Z3620⟩,⟨⟨(R u1 Z817 1),Z5038,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1945,Z5822,Z1945,Z1945⟩,⟨Z2749,Z6990,Z2749,Z2749⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5261 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6354,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u108 Z3116 108),(R Z7592 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4751 u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5407 u90 90),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u107 Z2446 107),(R (R Z6769 u4 4) u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3445⟩,⟨⟨Z691,Z4925,Z691,Z691⟩,⟨Z1797,(R Z5728 u102 102),Z1797,Z1797⟩,⟨Z2632,(R Z6872 u4 4),Z2632,Z2632⟩,Z3672⟩,⟨⟨Z897,(R Z5066 u84 84),Z897,Z897⟩,⟨(R u71 Z2012 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2789 62),Z7070,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4502 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,Z5290,Z1193,Z1193⟩,⟨Z2325,Z6526,Z2325,Z2325⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7692 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z452,(R (R Z4795 u76 76) u90 90),Z452,Z452⟩,⟨Z1649,(R Z5607 u102 102),Z1649,Z1649⟩,⟨(R u108 Z2491 108),(R Z6793 u4 4),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3503⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1851,(R (R (R Z5747 u56 56) u102 102) u120 120),Z1851,Z1851⟩,⟨Z2668,Z6894,Z2668,Z2668⟩,Z3738⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2054 u56 56),(R (R Z5867 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2863,(R Z7130 u28 28),Z2863,Z2863⟩,(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4099,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z5179 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z6010 u4 4),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2942 57),Z7383,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4623,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1384 91),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2367 62),(R Z6720 u4 4),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3319⟩,⟨⟨Z599,(R Z4864 u76 76),Z599,Z599⟩,⟨Z1712,(R Z5661 u102 102),Z1712,Z1712⟩,⟨Z2560,(R Z6821 u4 4),Z2560,Z2560⟩,Z3568⟩,⟨⟨Z794,Z5013,Z794,Z794⟩,⟨Z1914,(R (R Z5780 u56 56) u120 120),Z1914,Z1914⟩,⟨(R Z2716 u84 84),Z6964,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4210 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,(R Z5202 u90 90),Z1121,Z1121⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6130 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7512 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4711 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5380 u90 90),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R Z2427 u43 43),(R Z6743 u4 4),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3388⟩,⟨⟨Z663,(R (R (R Z4898 u56 56) u76 76) u120 120),Z663,Z663⟩,⟨(R Z1761 u102 102),(R (R Z5705 u56 56) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2599,(R Z6849 u4 4),Z2599,Z2599⟩,Z3642⟩,⟨⟨(R u65 Z847 65),Z5043,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),Z5827,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,Z7003,Z2757,Z2757⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4311 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5266 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2279 108),Z6379,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7613,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4762 u76 76) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1598 91),(R Z5413 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2469,(R Z6774 u4 4),Z2469,Z2469⟩,Z3452⟩,⟨⟨(R Z702 u94 94),Z4930,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1818,(R Z5732 u102 102),Z1818,Z1818⟩,⟨Z2646,(R Z6881 u4 4),Z2646,Z2646⟩,Z3690⟩,⟨⟨(R Z913 u84 84),(R Z5071 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),Z5849,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2807 126),Z7077,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3885⟩⟩,⟨⟨⟨Z268,(R Z4515 u102 102),Z268,Z268⟩,⟨Z1210,(R (R Z5295 u56 56) u120 120),Z1210,Z1210⟩,⟨Z2334,(R Z6562 u28 28),Z2334,Z2334⟩,⟨(R Z3233 u64 64),(R Z7735 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z460,(R Z4830 u76 76),Z460,Z460⟩,⟨(R Z1655 u94 94),Z5628,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2499 108),(R Z6798 u4 4),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3512⟩,⟨⟨(R u71 Z740 71),Z4981,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1857,(R (R (R Z5751 u56 56) u102 102) u120 120),Z1857,Z1857⟩,⟨Z2675,Z6899,Z2675,Z2675⟩,Z3754⟩,⟨⟨Z983,(R (R Z5144 u84 84) u102 102),Z983,Z983⟩,⟨(R (R Z2077 u102 102) u120 120),Z5871,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z2868,Z7147,Z2868,Z2868⟩,(R Z4023 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31579 ok31579)
