import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s38541 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 1117021359509012586) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 1144026463994560588) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526599) (lf 101165002424340) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112709673787525) (lf 3391845) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062952877965000844) (lf 125354795368476) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1695823) (lf 128658162139236) (lf 1695823) (lf 1695823)) (node (lf 1941739) (lf 936849888300892192) (lf 1941739) (lf 1941739))) (node (node (lf 14161240211) (lf 1026906483658555403) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675349635222) (lf 105558888153140) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 48934106488855) (lf 1103490771363348516) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040055) (lf 909828291610361904) (lf 2040055) (lf 2040055))) (node (node (lf 88521223397517) (lf 109960223178824) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 139650460008506) (lf 106115691389105) (lf 106115691389105)) (node (lf 139652943691934) (lf 1103512764549021776) (lf 139652943691934) (lf 139652943691934)) (lf 3383707))) (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 1144000075715117084) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874766045382) (lf 9372062994310682837068) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 57731273498665) (lf 828753600967917590) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 1053944574500093992) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1103472078054785036) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452495) (lf 7969741127546529169444) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408773) (lf 128652189450280) (lf 14295408773) (lf 14295408773)) (node (lf 105015911211163) (lf 1035944469373550644) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 1103512761730449446) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007723) (lf 936853188446388286) (lf 1007723) (lf 1007723))) (node (node (lf 2214846487) (lf 1117004866834595916) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 12885688384) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 666609715228344332) (lf 6913024035) (lf 6913024035)) (lf 3293455))) (node (node (node (lf 2483134469) (lf 3293515) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 8412580074508629049372) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198019) (lf 128657088397396) (lf 13893198019) (lf 13893198019)) (node (lf 136355080093924) (lf 8191327228716233981974) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7600842271574581133446) (lf 3187075) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995960976) (lf 1117004865827602472) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724066449) (lf 1103486372243030036) (lf 114912724066449) (lf 114912724066449)) (node (lf 811091) (lf 7305703377987562766374) (lf 811091) (lf 811091))) (node (node (lf 12416458901) (lf 5771788299) (lf 12416458901) (lf 12416458901)) (node (lf 69823350956091) (lf 1144039658134208564) (lf 69823350956091) (lf 69823350956091)) (node (lf 14161633435) (lf 12349038660) (lf 14161633435) (lf 14161633435)) (node (lf 1153055660864929980) (lf 936859785516154954) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 12819095703) (lf 1117009265149542484) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 8412670170690432434248) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 6125039685380314759180) (lf 59930162274341) (lf 59930162274341)) (lf 3375389))) (node (node (node (lf 145140367032324) (lf 3359063) (lf 145140367032324) (lf 145140367032324)) (node (lf 129205167022243) (lf 8634031075386093895708) (lf 129205167022243) (lf 129205167022243)) (node (lf 100344827939109294114947140) (lf 1144040757645852758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411962059) (lf 7674737332057157451802) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14027071633) (lf 9060024331) (lf 14027071633) (lf 14027071633)) (node (lf 12416606375) (lf 15301640232) (lf 12416606375) (lf 12416606375)) (node (lf 51132995625029) (lf 1103473178908606496) (lf 51132995625029) (lf 51132995625029)) (node (lf 991349) (lf 7969885243834116915238) (lf 991349) (lf 991349))) (node (node (lf 10537361555) (lf 102263641866298) (lf 10537361555) (lf 10537361555)) (node (lf 140200686117023) (lf 8634031091878768312378) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 1103500668712976446) (lf 14832804045) (lf 14832804045)) (node (lf 17249067201) (lf 1044949469739221060) (lf 17249067201) (lf 17249067201))) (node (node (lf 12953329823) (lf 786443) (lf 12953329823) (lf 12953329823)) (node (lf 12027736550504854519879) (lf 126457259802696) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 61029942616103) (lf 675621312529612820) (lf 61029942616103) (lf 61029942616103)) (lf 3162411)))) (node (node (node (node (lf 155659) (lf 3506491) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 17046757502) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 13690994764) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941351) (lf 1071957876316946452) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10537246853) (lf 3539301) (lf 10537246853) (lf 10537246853)) (node (lf 3288719403) (lf 128653330300956) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 9372063007504822370404) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 891800691847757856) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 10469212171) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711688377) (lf 954873077803057204) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038939215151126) (lf 1103509463061299236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 1044936280431722544) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 1053952273028038728) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557105825) (lf 109964048269376) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332689952801) (lf 1103512765085892696) (lf 53332689952801) (lf 53332689952801)) (lf 3260681))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 10847144907794660253730) (lf 954848888547082268) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 127557846040777) (lf 14227783764) (lf 127557846040777) (lf 127557846040777)) (node (lf 66527500738633) (lf 101165136642070) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 105558888153128) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 134702523580428) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 8560081973902582349860) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 152834129715218) (lf 136348502523944) (lf 152834129715218) (lf 152834129715218)) (node (lf 855787295844155546) (lf 6443155508) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691900407449987498056) (lf 1103500667370799146) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 893021) (lf 111063023042628) (lf 893021) (lf 893021))) (node (node (lf 4228112411) (lf 116557561380948) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 9150611986836148224064) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 7969660049559096819724) (lf 15369789635) (lf 15369789635)) (lf 3227925))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 7046766629) (lf 109961632350236) (lf 7046766629) (lf 7046766629)) (node (lf 8634004080183119200394) (lf 139652204838996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355080077512) (lf 7010483408616565243930) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 1026937269984591912) (lf 3557187603) (lf 3557187603)) (node (lf 114912791199888) (lf 1103472078725873686) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023669) (lf 101166210383910) (lf 2023669) (lf 2023669))) (node (node (lf 101165808402580) (lf 425995) (lf 101165808402580) (lf 101165808402580)) (node (lf 69823216705567) (lf 17046683700) (lf 69823216705567) (lf 69823216705567)) (node (lf 120960373571738) (lf 134704134553680) (lf 120960373571738) (lf 120960373571738)) (node (lf 14093884496544902529086) (lf 972891881070067792) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 35736342749213) (lf 6443155467) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926090784102505085681668) (lf 1053952271081717832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 828753600296828940) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490077))) (node (node (node (lf 221195) (lf 3277145) (lf 221195) (lf 221195)) (node (lf 11879669901) (lf 85768350122012) (lf 11879669901) (lf 11879669901)) (node (lf 121510062301387) (lf 1144050653250650198) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071986469458690250) (lf 7305649331493499338784) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1543675923) (lf 85770967089180) (lf 1543675923) (lf 1543675923)) (node (lf 16577454265) (lf 16643981352) (lf 16577454265) (lf 16577454265)) (node (lf 102762974726248130400632900) (lf 101165808181280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2040053) (lf 7305703380186586021930) (lf 2040053) (lf 2040053))) (node (node (lf 12550627475) (lf 12482723851) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866543) (lf 12482953274) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690001999) (lf 134704133701700) (lf 53332690001999) (lf 53332690001999)) (node (lf 3187075) (lf 8560226107782356140102) (lf 3187075) (lf 3187075))) (node (node (lf 864779649745649808) (lf 15301927012) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007486189767) (lf 139651399532616) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798918) (lf 828747003763834900) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309867)))) (node (node (node (node (lf 548883) (lf 3277119) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 864776894657396764) (lf 29139809902627) (lf 29139809902627)) (node (lf 5973352521) (lf 9150611993433217990732) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 7674737328758622568468) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7526974222789667537028) (lf 3359083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 9372062967922403770396) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 9372063008604333998182) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 7969885240535582031904) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801122309) (lf 1144000075715018763) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576050203) (lf 954875276826345524) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 134702523793446) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988130267224) (lf 936845484885573680) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6936696433977169445004) (lf 1117002667811340360) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7121298999747529801888) (lf 9150503900445091135552) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12986944728738600452128) (lf 5682263784414951669772) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195149))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 1144000075715215388) (lf 11745419427) (lf 11745419427)) (node (lf 12175328513094859710474) (lf 14227865684) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 13282128667113555558440) (lf 8191210135125922136086) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1433739) (lf 3252619) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 918844280247222312) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 1103509461450686476) (lf 53331750395977) (lf 53331750395977)) (node (lf 958563) (lf 972878685588357156) (lf 958563) (lf 958563))) (node (node (lf 1237139) (lf 102258474123275) (lf 1237139) (lf 1237139)) (node (lf 1548475) (lf 139646433148980) (lf 1548475) (lf 1548475)) (node (lf 16711885001) (lf 1103486374122078256) (lf 16711885001) (lf 16711885001)) (node (lf 2105565) (lf 127555697705028) (lf 2105565) (lf 2105565))) (node (node (lf 6375858207) (lf 1026937269984591883) (lf 6375858207) (lf 6375858207)) (node (lf 1017928978064261315) (lf 136352327729216) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15504007331) (lf 6051225687487578062860) (lf 15504007331) (lf 15504007331)) (lf 3293463))) (node (node (node (lf 1237127) (lf 3260753) (lf 1237127) (lf 1237127)) (node (lf 10994736874783047434250) (lf 8633995046589074866204) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928820162635) (lf 128649974775894) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030211084331) (lf 7453250302382673575962) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 663569) (lf 3539325) (lf 663569) (lf 663569)) (node (lf 1466515) (lf 1144030862041055272) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 1103486372377247766) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 972878685722574886) (lf 2023651) (lf 2023651))) (node (node (lf 118759605141652) (lf 139646432870411) (lf 118759605141652) (lf 118759605141652)) (node (lf 12953575611) (lf 105565599039546) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 134705074077790) (lf 6510321741) (lf 6510321741)) (node (lf 140204310388959) (lf 999917876880851032) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 53330676293661) (lf 1106006) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 1053952271081799752) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611234) (lf 891813890684928012) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3277089))) (node (node (node (lf 1269899) (lf 3375457) (lf 1269899) (lf 1269899)) (node (lf 15906201741) (lf 10469687324) (lf 15906201741) (lf 15906201741)) (node (lf 121510062301325) (lf 1053968763756265568) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071985919098699946) (lf 7674593220167616217120) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10134659219) (lf 864776894657298443) (lf 10134659219) (lf 10134659219)) (node (lf 12819259559) (lf 918836583665713204) (lf 12819259559) (lf 12819259559)) (node (lf 121510599237781) (lf 1103500666699710496) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523817079) (lf 1044936280029069354) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236557) (lf 954868679756480523) (lf 18143888236557) (lf 18143888236557)) (node (lf 9371810785588751483038) (lf 125356808634426) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701855) (lf 134706147213380) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260675) (lf 8781650087062056714310) (lf 3260675) (lf 3260675))) (node (node (lf 3422855203) (lf 1144039658134208523) (lf 3422855203) (lf 3422855203)) (node (lf 1035937878814244998) (lf 8486457149184428113996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608643271) (lf 828750302298767380) (lf 128108608643271) (lf 128108608643271)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 1026906483658653724) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311039013063) (lf 9150639015030982262860) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076870067985174806694) (lf 7969930269934786052116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253963) (lf 3342701) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 139646432870440) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 139654620758136) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994831) (lf 7969930276531855818784) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14295408787) (lf 9060401192) (lf 14295408787) (lf 14295408787)) (node (lf 11585104749883086422042) (lf 1144026463994478644) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526963769431) (lf 1103496269055787046) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360888) (lf 8560181059691454447664) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117414155484147122316) (lf 112156629106699) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933327044768) (lf 1026926274868330560) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181475939) (lf 6272559594774731063308) (lf 7181475939) (lf 7181475939)) (lf 3162383))) (node (node (node (lf 172037) (lf 3162443) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 8633913981795782049820) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 9150611997831264501844) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108608659657) (lf 7674737329858134196246) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 1369121227842846736) (lf 954875276826345512) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12396576851988690042896) (lf 1103473178103300116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 8560181053094384680996) (lf 974899) (lf 974899))) (node (node (lf 14563860629) (lf 112155286732811) (lf 14563860629) (lf 14563860629)) (node (lf 1548445) (lf 136347495694388) (lf 1548445) (lf 1548445)) (node (lf 14832787659) (lf 1103500667773452336) (lf 14832787659) (lf 14832787659)) (node (lf 2007229) (lf 972886383511928902) (lf 2007229) (lf 2007229))) (node (node (lf 14966595743) (lf 14228185172) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150531) (lf 112163608428616) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876069) (lf 7010456379322219577356) (lf 1876069) (lf 1876069)) (lf 3244315))) (node (node (node (lf 4899282961) (lf 3424597) (lf 4899282961) (lf 4899282961)) (node (lf 15772016811) (lf 954848888681562140) (lf 15772016811) (lf 15772016811)) (node (lf 51132727140421) (lf 15301640278) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288167125515646877738) (lf 936849887898239002) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703188) (lf 704552) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14295916691) (lf 1103509462121775126) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 8191210143922015158310) (lf 1859763) (lf 1859763))) (node (node (lf 10404224882845061103626) (lf 954865384644313146) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953575599) (lf 8633995063081749282874) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 130854232694894) (lf 6241755165) (lf 6241755165)) (node (lf 1153061708850118846) (lf 7969930293024530235454) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 87046201075363972919820304) (lf 136348770959446) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687948871) (lf 8486529204579442917448) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008067021611172) (lf 999900281742016524) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3227943))) (node (node (node (lf 9887580933094851559428) (lf 3514795) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12684927117) (lf 1053928081825988636) (lf 12684927117) (lf 12684927117)) (node (lf 1062963875027697804) (lf 17046683744) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315693645) (lf 7305703374689027883040) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 954848888546885643) (lf 10403111059) (lf 10403111059)) (node (lf 16577454231) (lf 1026922976333217844) (lf 16577454231) (lf 16577454231)) (node (lf 1098999269653364884) (lf 1103478676735262756) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523800663) (lf 8560199070791429079082) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478164982626875817996) (lf 12885426187) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028256) (lf 128655343566906) (lf 175926223028256) (lf 175926223028256)) (node (lf 105785658228184424395685918) (lf 1103509465343000646) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326211)) (node (node (lf 6644097059) (lf 1144040758250029158) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 9371900864724097204300) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 828753600833699860) (lf 131407277777063) (lf 131407277777063)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 16644104312) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 1026932871938179148) (lf 5436416071) (lf 5436416071)) (node (lf 131407143526567) (lf 891813891221798932) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10537279629) (lf 3424613) (lf 10537279629) (lf 10537279629)) (node (lf 1062952877562298508) (lf 9371972895929856196636) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5436465227) (lf 9150639028225121796196) (lf 5436465227) (lf 5436465227)) (node (lf 15906676941) (lf 972878685319921696) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 1035913685262712860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287171734) (lf 12885426228) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 47834326425623) (lf 1103496268921569316) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 936849889374634032) (lf 17114783975) (lf 17114783975))) (node (node (lf 86322065875085) (lf 109957605818379) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 9372062984415078187066) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051161) (lf 999917872384557144) (lf 53332690051161) (lf 53332690051161)) (lf 3178761))) (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 837755296490618908) (lf 1368103) (lf 1368103)) (node (lf 118761216090310) (lf 116554675699796) (lf 118761216090310) (lf 118761216090310)) (node (lf 66527500755017) (lf 7305658333195195957270) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9961593105864873607178) (lf 3309935) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 16040468655) (lf 12482723880) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1103473177566429196) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452463) (lf 8560036937906308562980) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670533) (lf 1105960) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 14227767348) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769417) (lf 1103478677137915946) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007675) (lf 972881985465417790) (lf 1007675) (lf 1007675))) (node (node (lf 4228128799) (lf 1144026463994478603) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1116998268757999680) (lf 5033746499) (lf 5033746499)) (node (lf 106993846205060452603936802) (lf 7305577262904345001996) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3326223))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 7046766631) (lf 105563585773596) (lf 7046766631) (lf 7046766631)) (node (lf 129206509461699) (lf 9150639019429028773972) (lf 129206509461699) (lf 129206509461699)) (node (lf 128108541542600) (lf 6051252716781923729434) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1144026463994478632) (lf 1466419) (lf 1466419)) (node (lf 114912791199944) (lf 134700107071508) (lf 114912791199944) (lf 114912791199944)) (node (lf 811059) (lf 7969786164642314584102) (lf 811059) (lf 811059))) (node (node (lf 14563942549) (lf 125351036878859) (lf 14563942549) (lf 14563942549)) (node (lf 69823350956079) (lf 15435874356) (lf 69823350956079) (lf 69823350956079)) (node (lf 122060556353738) (lf 134703463465030) (lf 122060556353738) (lf 122060556353738)) (node (lf 2089087) (lf 972888582535184458) (lf 2089087) (lf 2089087))) (node (node (lf 14966579351) (lf 1144030862645379156) (lf 14966579351) (lf 14966579351)) (node (lf 55530236715013) (lf 116561655005256) (lf 55530236715013) (lf 55530236715013)) (node (lf 107598678076773038304280644) (lf 828750301761896460) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391773))) (node (node (node (lf 145140367032336) (lf 3408215) (lf 145140367032336) (lf 145140367032336)) (node (lf 8633913991695749628042) (lf 116558702215196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939109294114947084) (lf 15704342614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407411962027) (lf 7674755346455666966554) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027202705) (lf 102263641554955) (lf 14027202705) (lf 14027202705)) (node (lf 12416606359) (lf 1117018059967332392) (lf 12416606359) (lf 12416606359)) (node (lf 46734814781461) (lf 1103475377931894816) (lf 46734814781461) (lf 46734814781461)) (node (lf 958565) (lf 8560181054193896308774) (lf 958565) (lf 958565))) (node (node (lf 12550643867) (lf 1026922976333217803) (lf 12550643867) (lf 12550643867)) (node (lf 12819325103) (lf 116560715481146) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 1103509464806129726) (lf 14832803997) (lf 14832803997)) (node (lf 17249018049) (lf 1044953867785797700) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813393) (lf 1138784) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504854511682) (lf 128656283091016) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731273252903) (lf 8191029990041315360788) (lf 57731273252903) (lf 57731273252903)) (lf 3195179)))) (node (node (node (node (lf 286731) (lf 3522875) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 17046683659) (lf 15235113123) (lf 15235113123)) (node (lf 5436416069) (lf 1117004865827766348) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 891794094777991188) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 3359079) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 9371999917527620468764) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 128658296356966) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 936836688792551456) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801122323) (lf 10470121500) (lf 46732801122323) (lf 46732801122323)) (node (lf 2039993) (lf 109956934729780) (lf 2039993) (lf 2039993)) (node (lf 103367511405016791359471638) (lf 1103512761596231716) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466164312) (lf 1071957878195994672) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506840682637) (lf 13422878792) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288670369) (lf 9150485886046581620800) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 1103509466953613406) (lf 53332287299617) (lf 53332287299617)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 1324114368224616482) (lf 85768349843484) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1663051) (lf 1117009263874195540) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 936849887629803542) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 105559559241768) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 1103490769752735756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696787118) (lf 101166076166180) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1252047977422446610) (lf 139647037456424) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 846779546229620890) (lf 125351037157428) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136903762026697) (lf 1103503965905731626) (lf 136903762026697) (lf 136903762026697)) (node (lf 1711434936395595868) (lf 114361557975108) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 6375596059) (lf 116557293027412) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 9371972915721065496640) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 8191020978444014092300) (lf 15369789603) (lf 15369789603)) (lf 3162391))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 7046832169) (lf 7822338307344378200092) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 9372062998708729348180) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 7305631313796454940698) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 3959840787) (lf 1053958868151468072) (lf 3959840787) (lf 3959840787)) (node (lf 114912791167120) (lf 1103475377260806166) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007267) (lf 891813892429758502) (lf 2007267) (lf 2007267))) (node (node (lf 118757994446996) (lf 1138740) (lf 118757994446996) (lf 118757994446996)) (node (lf 11732417495893935505438) (lf 1144050653250650164) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122059885199514) (lf 114361558327376) (lf 122059885199514) (lf 122059885199514)) (node (lf 14093884496544902398014) (lf 999913478834339920) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 53328528793629) (lf 9328918614) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681079912863791333380) (lf 13422477384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304034852) (lf 828755799320117260) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522845))) (node (node (node (lf 352267) (lf 3244383) (lf 352267) (lf 352267)) (node (lf 15906250923) (lf 1026906483659030556) (lf 15906250923) (lf 15906250923)) (node (lf 114912724082829) (lf 15301640288) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458690218) (lf 6494001599448057430048) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812111379) (lf 85765396856843) (lf 1812111379) (lf 1812111379)) (node (lf 12416508055) (lf 17046683688) (lf 12416508055) (lf 12416508055)) (node (lf 102762974726248130400632852) (lf 1103486373048336416) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007269) (lf 936849888971980842) (lf 2007269) (lf 2007269))) (node (node (lf 6862900449933387776138) (lf 1116994971229945914) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866527) (lf 1026922976333529146) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701911) (lf 134704670638148) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195139) (lf 8191327255104513048646) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 15301640203) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 9372062992111659581512) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 7010456383720266088468) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178801)))) (node (node (node (node (lf 548899) (lf 3309887) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 918820090991149084) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047094345) (lf 9371972922318135263308) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 7969885233938512265236) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 253969) (lf 3391851) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 6442876968) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 136355146301546) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 8191246169420499304480) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10182836931262867980292) (lf 109960223064104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11585104751532957909034) (lf 112155958018100) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 48934106603593) (lf 1103486373450989606) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956185305) (lf 972874282441408560) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8117288054694580748428) (lf 1144024265575612488) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545776) (lf 116561118134336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944727638820388896) (lf 5903624713299868942348) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 7527109337371195686940) (lf 15503515811) (lf 15503515811)) (node (lf 12175328513094792527882) (lf 1117009263874277460) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108807751456828358694338600) (lf 891795194289618966) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1695883) (lf 3375481) (lf 1695883) (lf 1695883)) (node (lf 35737416622121) (lf 954873077803057192) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395921) (lf 1103512759985618956) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007735) (lf 1044936279626416164) (lf 1007735) (lf 1007735))) (node (node (lf 1302679) (lf 105557411659787) (lf 1302679) (lf 1302679)) (node (lf 12685107357) (lf 125351037239348) (lf 12685107357) (lf 12685107357)) (node (lf 136354006204616) (lf 134701986119728) (lf 136354006204616) (lf 136354006204616)) (node (lf 2105533) (lf 130854232637508) (lf 2105533) (lf 2105533))) (node (node (lf 10805829787) (lf 1035944471588290644) (lf 10805829787) (lf 10805829787)) (node (lf 42336097181763) (lf 139650862661696) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772442819) (lf 6125012663782550487052) (lf 15772442819) (lf 15772442819)) (lf 3326231))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 10994736881380318601226) (lf 112160655638556) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 44535388921869) (lf 786518) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 7674611231267590848538) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 6443155496) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 134700241289238) (lf 5839151123) (lf 5839151123)) (node (lf 2023635) (lf 999900283486847014) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 864793387331960843) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 109963645616186) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321693) (lf 122058139721822) (lf 6510321693) (lf 6510321693)) (node (lf 140204310388927) (lf 1044953873154637912) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 53330676293649) (lf 704523) (lf 53330676293649) (lf 53330676293649)) (node (lf 47834058006599) (lf 13422559304) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229092) (lf 909828289194442764) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309861))) (node (node (node (lf 1400971) (lf 3408225) (lf 1400971) (lf 1400971)) (node (lf 11879620749) (lf 1116978477548617756) (lf 11879620749) (lf 11879620749)) (node (lf 130306155323533) (lf 15435874400) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 8191102054232423186464) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 900805696441352220) (lf 10403094675) (lf 10403094675)) (node (lf 12819259543) (lf 954865381221548084) (lf 12819259543) (lf 12819259543)) (node (lf 1098999269854716114) (lf 1103509462792863776) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8121147495) (lf 1071957877793341482) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 105562176667712) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 9150611983537613340730) (lf 1581121) (lf 1581121)) (node (lf 69825364418591) (lf 1103496271203270726) (lf 69825364418591) (lf 69825364418591)) (node (lf 3285391) (lf 8560262142076933308496) (lf 3285391) (lf 3285391))) (node (node (lf 6644080675) (lf 15436144742) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177416278150) (lf 8634031101774372962380) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108608643239) (lf 7010483405318030360596) (lf 128108608643239) (lf 128108608643239)) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 10773348921001831055364) (lf 1053928081825529884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035271) (lf 9371999943915899535436) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 8191327227616722354196) (lf 1908841) (lf 1908841))) (node (node (lf 385035) (lf 3162479) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 864793387331960872) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 134699570651148) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994799) (lf 8191327234213792120864) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525670547) (lf 5771689995) (lf 117108525670547) (lf 117108525670547)) (node (lf 105016045559979) (lf 116554004594740) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426882121) (lf 1103500667102363686) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812229816) (lf 8191327243009885143088) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117414157133615890572) (lf 13691314252) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602263833815416992) (lf 12885606464) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6778806339) (lf 6493920523659648335884) (lf 6778806339) (lf 6778806339)) (lf 3211535))) (node (node (node (lf 303109) (lf 3195211) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 102265050841116) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 9371972926716181774420) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915977) (lf 7969885235038023893014) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433759) (lf 3473785) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681310224) (lf 112156629106728) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12396644407632502259728) (lf 1103475377126588436) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007715) (lf 8191327236412815376420) (lf 1007715) (lf 1007715))) (node (node (lf 12416458903) (lf 116557292929076) (lf 12416458903) (lf 12416458903)) (node (lf 1564735) (lf 139646433230900) (lf 1564735) (lf 1564735)) (node (lf 14967005387) (lf 1103509463866605616) (lf 14967005387) (lf 14967005387)) (node (lf 1941725) (lf 999907981276201030) (lf 1941725) (lf 1941725))) (node (node (lf 10671579287) (lf 14227767307) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 9371864833728054919240) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139264549) (lf 7305604284502109274124) (lf 57731139264549) (lf 57731139264549)) (lf 3277083))) (node (node (node (lf 145138219352068) (lf 3473749) (lf 145138219352068) (lf 145138219352068)) (node (lf 12550758563) (lf 954848889352650780) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162629) (lf 1117018059967332438) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176132714901618730) (lf 972878684917268506) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 136347495612456) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728707) (lf 134702523695130) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 891803990382641190) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 954865381221548043) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 112162668904506) (lf 12953575583) (lf 12953575583)) (node (lf 1810645) (lf 134706147819630) (lf 1810645) (lf 1810645)) (node (lf 1153061708849987774) (lf 936857579513495620) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10625756967207516225552) (lf 139647037456470) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027664488512367419458) (lf 125357748158536) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1892455) (lf 891789696731480076) (lf 1892455) (lf 1892455)) (lf 3260711))) (node (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498378748044) (lf 10469769244) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707854109071898132620) (lf 1144050653250650208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639370194860933196) (lf 101165807730720) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 12013723795) (lf 85770967367708) (lf 12013723795) (lf 12013723795)) (node (lf 855785096216887446) (lf 1053944574500094004) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1098999269854716052) (lf 134702523777060) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7986798679) (lf 855785096081817648) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478164980977407000588) (lf 1116998269764829248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047604256) (lf 9150639005135377612858) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12913288357382309134366) (lf 1103512763877933126) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3350935)) (node (node (lf 11208532131) (lf 15704580202) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1026932871938097228) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288199) (lf 8191102047635353419796) (lf 135805324288199) (lf 135805324288199)) (lf 3473717))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 16643981323) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 1035940071327137868) (lf 5973286983) (lf 5973286983)) (node (lf 127008828350631) (lf 936849887495585812) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 3457381) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062952877964951692) (lf 8634112140179386712092) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5436465223) (lf 136354743648356) (lf 5436465223) (lf 5436465223)) (node (lf 1941733) (lf 999900283084193824) (lf 1941733) (lf 1941733))) (node (node (lf 1220629) (lf 1053928083772227612) (lf 1220629) (lf 1220629)) (node (lf 1107989973884518550) (lf 1116998268757737524) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232641372183) (lf 1103500666968145956) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089207) (lf 972878686393663536) (lf 2089207) (lf 2089207))) (node (node (lf 103914386186381) (lf 1026930675263766600) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744817) (lf 900825484362317888) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018385) (lf 1103503968992739416) (lf 53332690018385) (lf 53332690018385)) (lf 3211529))) (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 864776894657495068) (lf 56627600613411) (lf 56627600613411)) (node (lf 127557309112518) (lf 1026937269984608340) (lf 127557309112518) (lf 127557309112518)) (node (lf 66527500754985) (lf 8191102048734865047574) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187979) (lf 3342703) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 918839882200645672) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1103475376589717516) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983758) (lf 828759099465662500) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954848892909928580) (lf 327691) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855787295844221098) (lf 1117009263874179124) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12691792317210438565960) (lf 1103486373719425066) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007725) (lf 999903583229689918) (lf 1007725) (lf 1007725))) (node (node (lf 6375612447) (lf 116557292945492) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 8486529200181396406336) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 7453151215494289850380) (lf 15504023779) (lf 15504023779)) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 3288670245) (lf 9150449837458353291292) (lf 3288670245) (lf 3288670245)) (node (lf 15772278987) (lf 9371999948313946046548) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425608) (lf 6125039693076896153626) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 139277) (lf 3375485) (lf 139277) (lf 139277)) (node (lf 3959857203) (lf 116554004594728) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 1103509461987557396) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 8560081975002093977638) (lf 679987) (lf 679987))) (node (node (lf 14564139157) (lf 126452897726516) (lf 14564139157) (lf 14564139157)) (node (lf 69823350956063) (lf 15704342580) (lf 69823350956063) (lf 69823350956063)) (node (lf 122060556353690) (lf 108864000188486) (lf 122060556353690) (lf 122060556353690)) (node (lf 69826438225983) (lf 999910180299456586) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966841503) (lf 1144030862041055243) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 9150539933640156676168) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 7010483400919983849484) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440925))) (node (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 11879669925) (lf 9150539909450900865052) (lf 11879669925) (lf 11879669925)) (node (lf 100344827939107644646129676) (lf 16643981398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407411765419) (lf 6125057710773940551712) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 936845490254913676) (lf 9060401163) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819308711) (lf 15435874344) (lf 12819308711) (lf 12819308711)) (node (lf 48933972254741) (lf 1103478676466827296) (lf 48933972254741) (lf 48933972254741)) (node (lf 958549) (lf 7969930279830390702118) (lf 958549) (lf 958549))) (node (node (lf 10671579283) (lf 1035930177937129530) (lf 10671579283) (lf 10671579283)) (node (lf 12819325087) (lf 9371900854828492554298) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 134703462531140) (lf 14832738461) (lf 14832738461)) (node (lf 141304291852480) (lf 8560199086184591867974) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 12953329821) (lf 136348502524000) (lf 12953329821) (lf 12953329821)) (node (lf 113812943986883) (lf 9150639012831959007304) (lf 113812943986883) (lf 113812943986883)) (node (lf 56631493189671) (lf 6051225691885624573972) (lf 56631493189671) (lf 56631493189671)) (lf 3244331)))) (node (node (node (node (lf 548875) (lf 3162431) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 1144050653854679160) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 1144026463994642508) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 936830091722784788) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13758472325) (lf 3457383) (lf 13758472325) (lf 13758472325)) (node (lf 4228259887) (lf 136349911810076) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 136354877866086) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833871) (lf 1044923081460056096) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 29139004465157) (lf 1116978478555529244) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711688377) (lf 109957605818420) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038939215052822) (lf 1103475378334548006) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693419988264583272) (lf 7305766433879904206896) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 103914386137229) (lf 13422362635) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695665) (lf 7822338327135587500096) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 1103512766159634536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 1324114368627277863) (lf 10469408796) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 12175202411205714526218) (lf 1026937269984690260) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731139051561) (lf 972878684648833046) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695889) (lf 3424627) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 12885426216) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 1103496267310956556) (lf 1712209) (lf 1712209)) (node (lf 1144045712428351662) (lf 891813892295540772) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 152837887868951) (lf 139646432772107) (lf 152837887868951) (lf 152837887868951)) (node (lf 855786745484361882) (lf 126450683002932) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 1103509463463952426) (lf 14564368585) (lf 14564368585)) (node (lf 2105589) (lf 118759604551748) (lf 2105589) (lf 2105589))) (node (node (lf 4228112407) (lf 116557561462868) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 126456722931776) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 8559955859918876213260) (lf 15772475619) (lf 15772475619)) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3211601) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 918820092333621276) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 125351037239382) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030211084387) (lf 828753601236353050) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 270353) (lf 3473789) (lf 270353) (lf 270353)) (node (lf 1532083) (lf 14227767336) (lf 1532083) (lf 1532083)) (node (lf 114912656949392) (lf 1103478675795738646) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007251) (lf 909828290939273254) (lf 2007251) (lf 2007251))) (node (node (lf 118759605059732) (lf 136348502523956) (lf 118759605059732) (lf 118759605059732)) (node (lf 11732696719620923834398) (lf 7527136375461634375738) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1810525) (lf 134704671424600) (lf 1810525) (lf 1810525)) (node (lf 141304358953199) (lf 1044949475108126800) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 53330676293663) (lf 125351037157387) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681115941660810297348) (lf 1117002666804428872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474425509) (lf 7453250294686092181516) (lf 128108474425509) (lf 128108474425509)) (lf 3178785))) (node (node (node (lf 614411) (lf 3277151) (lf 614411) (lf 614411)) (node (lf 11476967565) (lf 1035913683047989276) (lf 11476967565) (lf 11476967565)) (node (lf 121509793849485) (lf 1117018059967332448) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071986469458493610) (lf 828753601639006240) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812127763) (lf 837755301658050588) (lf 1812127763) (lf 1812127763)) (node (lf 16577405095) (lf 1144050653250650152) (lf 16577405095) (lf 16577405095)) (node (lf 102762974726246480931749908) (lf 134700912377888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007253) (lf 972878685991010346) (lf 2007253) (lf 2007253))) (node (node (lf 1286173) (lf 1144016568994218042) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 12483035194) (lf 17114325167) (lf 17114325167)) (node (lf 53332690001951) (lf 134705073340484) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227907) (lf 8560262136579375169606) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 15301959780) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 954875277631717452) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 108203214755541699262988326) (lf 6051252713483388846100) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211569)))) (node (node (node (node (lf 9518817198302440800260) (lf 3350935) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 29139809902597) (lf 954848888546983964) (lf 29139809902597) (lf 29139809902597)) (node (lf 7047159881) (lf 126457528238156) (lf 7047159881) (lf 7047159881)) (node (lf 9076843046387410583718) (lf 8191246162823429537812) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385041) (lf 3441003) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 426024) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 139653681234026) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 8560181050895361425440) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182981046450943836164) (lf 112159246352424) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957909018) (lf 112156629106740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426882133) (lf 134701315031078) (lf 66526426882133) (lf 66526426882133)) (node (lf 136904835801273) (lf 7674737344151785357360) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8117414157133615939732) (lf 954875276826345483) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 9150539929242110165056) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859683) (lf 6051198665889813790732) (lf 1859683) (lf 1859683)) (lf 3293453))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 837755299040804892) (lf 15503581351) (lf 15503581351)) (node (lf 113813212455107) (lf 1144030862041153620) (lf 113813212455107) (lf 113813212455107)) (node (lf 13282196222757367775272) (lf 936831191234412566) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1302663) (lf 3408249) (lf 1302663) (lf 1302663)) (node (lf 35737416572945) (lf 1026930672914726952) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750363153) (lf 1103464382010146836) (lf 53331750363153) (lf 53331750363153)) (node (lf 974947) (lf 891802890871013412) (lf 974947) (lf 974947))) (node (node (lf 10805764245) (lf 109960223064116) (lf 10805764245) (lf 10805764245)) (node (lf 1581245) (lf 126450683084852) (lf 1581245) (lf 1581245)) (node (lf 14967087307) (lf 1103490772168654896) (lf 14967087307) (lf 14967087307)) (node (lf 2007277) (lf 909835988728627270) (lf 2007277) (lf 2007277))) (node (node (lf 10805829783) (lf 1053958870097805396) (lf 10805829783) (lf 10805829783)) (node (lf 55530236715075) (lf 7822338331533634011208) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772442787) (lf 6272586616372495335436) (lf 15772442787) (lf 15772442787)) (lf 3162395))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 9150503880653881835548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458688581) (lf 136347495694422) (lf 51132458688581) (lf 51132458688581)) (node (lf 109412288176133265261609034) (lf 7969759136447480545306) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 125351037157416) (lf 12550824083) (lf 12550824083)) (node (lf 1745107) (lf 1103490770423824406) (lf 1745107) (lf 1745107)) (node (lf 2023603) (lf 1044936279760633894) (lf 2023603) (lf 2023603))) (node (node (lf 85231410240267290920763402) (lf 900822189115768890) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 7822338323837052616762) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 134705745166440) (lf 6241820749) (lf 6241820749)) (node (lf 140203773386943) (lf 1071975470918910040) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625612834976808796176) (lf 1138774) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 1117002666804510792) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099005867797004452) (lf 936849886958714892) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3162407))) (node (node (node (lf 1663115) (lf 3440993) (lf 1663115) (lf 1663115)) (node (lf 15906250917) (lf 1144000075715493916) (lf 15906250917) (lf 15906250917)) (node (lf 1062970472298815690) (lf 15704342624) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315742821) (lf 7305676353091263610912) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013707411) (lf 900805692213133323) (lf 12013707411) (lf 12013707411)) (node (lf 12819161239) (lf 102260353220660) (lf 12819161239) (lf 12819161239)) (node (lf 9003002018649834406036) (lf 1103473179177041956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147479) (lf 7674737340853250474026) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 105559559241739) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 9371972912422530613306) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393488019486) (lf 1103500669249847366) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3293443)) (node (node (lf 2886000675) (lf 15435874315) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 116561923440716) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726957799) (lf 8191075026037589147668) (lf 135805726957799) (lf 135805726957799)) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 10469310492) (lf 15369281699) (lf 15369281699)) (node (lf 128107668906183) (lf 136353133035596) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500755045) (lf 7305631311597431685142) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385055) (lf 3244399) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 954865381221548072) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 1103463281961631756) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485263) (lf 6494001601647080685604) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10537312389) (lf 9060483112) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276715) (lf 116554675683380) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332425) (lf 1103503965637296166) (lf 53332287332425) (lf 53332287332425)) (node (lf 9187586568371679461560) (lf 104465953226814) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302559) (lf 13690830859) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1116998268757917760) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 828743704692031500) (lf 7181492323) (lf 7181492323)) (lf 3244303))) (node (node (node (lf 565253) (lf 3244363) (lf 565253) (lf 565253)) (node (lf 57727112241189) (lf 7527136358968959959068) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206375243971) (lf 126458065109076) (lf 129206375243971) (lf 129206375243971)) (node (lf 136904835899593) (lf 8191246163922941165590) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695903) (lf 3506553) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 1026932871938015272) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632368042000) (lf 1103478675661520916) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1007699) (lf 828755801064947750) (lf 1007699) (lf 1007699))) (node (node (lf 14563942551) (lf 116553870114827) (lf 14563942551) (lf 14563942551)) (node (lf 35738356244527) (lf 15301640244) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967005339) (lf 1103512762401538096) (lf 14967005339) (lf 14967005339)) (node (lf 1941693) (lf 1044943977549987910) (lf 1941693) (lf 1941693))) (node (node (lf 12819095707) (lf 14228217940) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 954873077937373256) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930430971973) (lf 7453178237092054122508) (lf 59930430971973) (lf 59930430971973)) (lf 3293467))) (node (node (node (lf 145140366835716) (lf 3490133) (lf 145140366835716) (lf 145140366835716)) (node (lf 15771984035) (lf 8412670146501176623132) (lf 15771984035) (lf 15771984035)) (node (lf 44535388872717) (lf 1144039658134208598) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245347) (lf 999900282681540634) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14026940557) (lf 3539327) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 786472) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728659) (lf 1103509462390210586) (lf 1728659) (lf 1728659)) (node (lf 1108019663920054450) (lf 936839987327434790) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10671595675) (lf 102263641784378) (lf 10671595675) (lf 10671595675)) (node (lf 17114341567) (lf 9371864826031473524794) (lf 17114341567) (lf 17114341567)) (node (lf 1810637) (lf 134702925643838) (lf 1810637) (lf 1810637)) (node (lf 1148553160883421374) (lf 972886377069330500) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10805829789) (lf 139646433148939) (lf 10805829789) (lf 10805829789)) (node (lf 12027736546106405347394) (lf 9150611991234194735176) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 57731273482311) (lf 7674737324360576057356) (lf 57731273482311) (lf 57731273482311)) (lf 3309863))) (node (node (node (lf 9887797105876965343236) (lf 3342691) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062952877965000868) (lf 1116978477548699676) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1062970472097464460) (lf 126459138850916) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726117) (lf 891813892027105312) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161207443) (lf 85767678558219) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287270054) (lf 12482723892) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232775721031) (lf 1103486373316771876) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114800375) (lf 101166881472560) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478164982626875768844) (lf 1144019867529101376) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926222913568) (lf 9371999934020294885434) (lf 175926222913568) (lf 175926222913568)) (node (lf 17114587343) (lf 1103509465611436106) (lf 17114587343) (lf 17114587343)) (lf 3449251)) (node (node (lf 11476967587) (lf 15704342539) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 13690912844) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288167) (lf 828759098391920660) (lf 135805324288167) (lf 135805324288167)) (lf 3506485))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 16644137080) (lf 15235080355) (lf 15235080355)) (node (lf 7047028807) (lf 1053954470105055308) (lf 7047028807) (lf 7047028807)) (node (lf 135805726941383) (lf 999900282278887444) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 13758505101) (lf 3506533) (lf 13758505101) (lf 13758505101)) (node (lf 1433647) (lf 126454307012636) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 139653278580836) (lf 6376005711) (lf 6376005711)) (node (lf 1941709) (lf 7305766425083811184672) (lf 1941709) (lf 1941709))) (node (node (lf 29139004465171) (lf 10470088732) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581241) (lf 1144019866924613684) (lf 1581241) (lf 1581241)) (node (lf 103367511432038939215151174) (lf 1103503965503078436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023655) (lf 999900284157935664) (lf 2023655) (lf 2023655))) (node (node (lf 121506572230797) (lf 1035937874518523976) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171377) (lf 900825485033406528) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018337) (lf 1103509466550960216) (lf 53332690018337) (lf 53332690018337)) (lf 3227913))) (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 1324083581899038754) (lf 918820090991247388) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 127557845983430) (lf 1035944469373567060) (lf 127557845983430) (lf 127557845983430)) (node (lf 57731273269289) (lf 828759098526138390) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 954868679756480552) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 1103478675124649996) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983726) (lf 7969786163542802956324) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 1138728) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 1144030862041055284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12691900403601495457864) (lf 1103496269324222506) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1007709) (lf 108863999754308) (lf 1007709) (lf 1007709))) (node (node (lf 2080595991) (lf 116554004594699) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 125357211287616) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 7674512144379207122956) (lf 15772459235) (lf 15772459235)) (lf 3195157))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128485) (lf 900805693824106524) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772246211) (lf 136353669906516) (lf 15772246211) (lf 15772246211)) (node (lf 136355080093896) (lf 828750302701420570) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 2214731789) (lf 3391869) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 116554675683368) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 1103512760522489876) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 111830139851395718072385586) (lf 855785095410728998) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139169) (lf 1105972) (lf 14564139169) (lf 14564139169)) (node (lf 69823216705583) (lf 16643981364) (lf 69823216705583) (lf 69823216705583)) (node (lf 122060556288154) (lf 111063023444042) (lf 122060556288154) (lf 122060556288154)) (node (lf 14093884496544902529118) (lf 1071967774337515594) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1318945) (lf 9060483158) (lf 1318945) (lf 1318945)) (node (lf 55531042021381) (lf 9371900862525073948744) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678058756990325784612) (lf 7305631306099873546252) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3473693))) (node (node (node (lf 106507) (lf 3490135) (lf 106507) (lf 106507)) (node (lf 12685025451) (lf 9371900838335818137628) (lf 12685025451) (lf 12685025451)) (node (lf 100344827939109294114897932) (lf 17046683734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 129207851638955) (lf 6493992592248802672672) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1204243) (lf 136348502523915) (lf 1204243) (lf 1204243)) (node (lf 12819308695) (lf 15704342568) (lf 12819308695) (lf 12819308695)) (node (lf 51132995510293) (lf 134702523744288) (lf 51132995510293) (lf 51132995510293)) (node (lf 958517) (lf 8191327237512327004198) (lf 958517) (lf 958517))) (node (node (lf 12550660251) (lf 12483354682) (lf 12550660251) (lf 12550660251)) (node (lf 17114325179) (lf 1026922976333447226) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 134703730999364) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 7969930297422576746566) (lf 3162371) (lf 3162371))) (node (node (lf 106113677893777) (lf 136348770959456) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007083520195) (lf 136352864600136) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 6125012668180596998164) (lf 61029808136231) (lf 61029808136231)) (lf 3260715)))) (node (node (node (node (lf 286739) (lf 3244351) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 837755296490520604) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 125358016593996) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 972858889278619668) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758603405) (lf 3309929) (lf 13758603405) (lf 13758603405)) (node (lf 7449485359) (lf 139648446742556) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 139653412798566) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291535) (lf 7674737335355692335136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801187861) (lf 1144000076319801372) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 13422362676) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1103478676869480486) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 891809487940780080) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506572181645) (lf 13422911560) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197630113) (lf 112163071557696) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517664) (lf 5534689831825006821388) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178765))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 1324114368627269666) (lf 1116978477548339228) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 99740291179273090748661770) (lf 1035944469373648980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500509225) (lf 999900282413105174) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302667) (lf 3506547) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 1116998268757737512) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412361) (lf 1103503963892465676) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372022478413690945710) (lf 936849888569327652) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1252047977422446610) (lf 102263641554996) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12953559227) (lf 704564) (lf 12953559227) (lf 12953559227)) (node (lf 16711885013) (lf 134702523875376) (lf 16711885013) (lf 16711885013)) (node (lf 2105581) (lf 122058139484228) (lf 2105581) (lf 2105581))) (node (node (lf 6375596055) (lf 1026937272333533268) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 128655746220096) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 8781316788803793485836) (lf 15504007363) (lf 15504007363)) (lf 3277079))) (node (node (node (lf 90169886736517) (lf 3244369) (lf 90169886736517) (lf 90169886736517)) (node (lf 10994520702000933650442) (lf 8412634117704157593628) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132727140427) (lf 126450683084886) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030211084363) (lf 765696603612069914) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 401425) (lf 3506557) (lf 401425) (lf 401425)) (node (lf 1466531) (lf 1117009263874179112) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 134702523662358) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 936849888703545382) (lf 2007219) (lf 2007219))) (node (node (lf 118759605141654) (lf 139647037456436) (lf 118759605141654) (lf 118759605141654)) (node (lf 11732696719070832476190) (lf 8412580091001303466042) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6510321749) (lf 118759604838488) (lf 6510321749) (lf 6510321749)) (node (lf 141304358887647) (lf 1071971072872398928) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 53328528777233) (lf 126452897726550) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681115943860034904068) (lf 1026930672914923592) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307766132901) (lf 101164465553420) (lf 130307766132901) (lf 130307766132901)) (lf 3244321))) (node (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 12684976269) (lf 1053928081825906716) (lf 12684976269) (lf 12684976269)) (node (lf 130305886871693) (lf 1144039658134208608) (lf 130305886871693) (lf 130305886871693)) (node (lf 1062978719843958954) (lf 7305658338692754096160) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5570224147) (lf 837755296490422283) (lf 5570224147) (lf 5570224147)) (node (lf 16577405079) (lf 864793387331960884) (lf 16577405079) (lf 16577405079)) (node (lf 102762974726248130400518164) (lf 1103490771094913056) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 999900283755282474) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236565) (lf 1144016568389681163) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325151) (lf 8634103149472806371386) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701903) (lf 134705744511044) (lf 69825498701903) (lf 69825498701903)) (node (lf 3252619) (lf 8560289158177139441734) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 1144039658738401380) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 8412670172889455689804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777123) (lf 6125039689778361270292) (lf 131407277777123) (lf 131407277777123)) (lf 3244337)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 85768349745180) (lf 55528894308389) (lf 55528894308389)) (node (lf 99135754527527676485877828) (lf 128656551526476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 7674755343157132083220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647185) (lf 3457387) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 136347495333928) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 9372063010803357253738) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485287) (lf 8781541979780278698016) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10537312403) (lf 116557292929064) (lf 10537312403) (lf 10537312403)) (node (lf 11585104751532957843482) (lf 13690830900) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287348809) (lf 1103490771497566246) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360920) (lf 7969885249331675054128) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8117414157133615939724) (lf 112155958018059) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595480224) (lf 105559559422016) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040483) (lf 6124985642184786214924) (lf 6913040483) (lf 6913040483)) (lf 3326221))) (node (node (node (lf 106501) (lf 3457353) (lf 106501) (lf 106501)) (node (lf 1035923583015338118) (lf 8412553052910864777244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 125358553464916) (lf 13893214411) (lf 13893214411)) (node (lf 136904835916005) (lf 972859988790247446) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433735) (lf 3424633) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681310224) (lf 13422362664) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 101553310987325458780586000) (lf 1103469879568367636) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 7674737337554715590692) (lf 974931) (lf 974931))) (node (node (lf 12416376981) (lf 109955995041803) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 786484) (lf 12953559197) (lf 12953559197)) (node (lf 14967087259) (lf 1103496269726875696) (lf 14967087259) (lf 14967087259)) (node (lf 2007261) (lf 936857586492899398) (lf 2007261) (lf 2007261))) (node (node (lf 12819112095) (lf 1053958868151468043) (lf 12819112095) (lf 12819112095)) (node (lf 46734412128323) (lf 918844281589432392) (lf 46734412128323) (lf 46734412128323)) (node (lf 8634112179769926238370) (lf 828747003226963980) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195163))) (node (node (node (lf 4899282949) (lf 3391829) (lf 4899282949) (lf 4899282949)) (node (lf 12550791339) (lf 9371864809538799108124) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 1035953265466703958) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609002) (lf 891813891624452122) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703204) (lf 126450683002920) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14295916739) (lf 1103500666028621846) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 1071957877524906022) (lf 1859795) (lf 1859795))) (node (node (lf 10404098780955983101962) (lf 918836583665713163) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117051) (lf 918836585008037946) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820701) (lf 127555697860712) (lf 6241820701) (lf 6241820701)) (node (lf 1153061708850118878) (lf 1071978769453793374) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10625756950164884652048) (lf 136348502523990) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 1144024264971386952) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099008066820260004) (lf 972878683977744396) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211559))) (node (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 15906250893) (lf 1026906483659112476) (lf 15906250893) (lf 15906250893)) (node (lf 990906280989769868) (lf 16643981408) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315742797) (lf 828759099197227040) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161191059) (lf 918820090991050763) (lf 14161191059) (lf 14161191059)) (node (lf 16577454247) (lf 102261024309300) (lf 16577454247) (lf 16577454247)) (node (lf 1098997070630109332) (lf 1103475378200330276) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523800679) (lf 7969903260431649685546) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478164982626875818004) (lf 12886007872) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926223028272) (lf 126456320278586) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357932668928030) (lf 1103503967784779846) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3318163)) (node (node (lf 3422871587) (lf 1117019160485757030) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 9150539935839179931724) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 828752501322055700) (lf 131407277777095) (lf 131407277777095)) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 1116978477548240924) (lf 15369281669) (lf 15369281669)) (node (lf 128107668971721) (lf 139651667968076) (lf 128107668971721) (lf 128107668971721)) (node (lf 57731273498697) (lf 8191075027137100775446) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647199) (lf 3260783) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 102261024309288) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 1103469879031496716) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485231) (lf 828753601907441700) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295474325) (lf 126453166161960) (lf 14295474325) (lf 14295474325)) (node (lf 105015911276699) (lf 1026937269984591924) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 1103509463195516966) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040507) (lf 891817192172601406) (lf 1040507) (lf 1040507))) (node (node (lf 2214846491) (lf 13691347020) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1026926274868412480) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 7010429357724455305228) (lf 6913024067) (lf 6913024067)) (lf 3260687))) (node (node (node (lf 1409392645) (lf 3260747) (lf 1409392645) (lf 1409392645)) (node (lf 3288670247) (lf 7822284264148849655836) (lf 3288670247) (lf 3288670247)) (node (lf 15772262603) (lf 9371981933915436531796) (lf 15772262603) (lf 15772262603)) (node (lf 1117020816129425608) (lf 7969930271034297679894) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695919) (lf 3539321) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 13690830888) (lf 12953460881) (lf 12953460881)) (node (lf 114912858317001) (lf 134702523645972) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007667) (lf 828759099599880230) (lf 1007667) (lf 1007667))) (node (node (lf 14564139159) (lf 9060401204) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244511) (lf 1117018059967332404) (lf 35738356244511) (lf 35738356244511)) (node (lf 14966939803) (lf 16443179076) (lf 14966939803) (lf 14966939803)) (node (lf 1810621) (lf 1071965575314260038) (lf 1810621) (lf 1810621))) (node (node (lf 14966579355) (lf 1117009264881107028) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 954873078608461896) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 6051252709085342334988) (lf 57731139018789) (lf 57731139018789)) (lf 3326235))) (node (node (node (lf 1188989886728896516) (lf 3539285) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 15772115115) (lf 8486457122796149047324) (lf 15772115115) (lf 15772115115)) (node (lf 59928820162573) (lf 15435874390) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407546245323) (lf 7674701303260138422298) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 11879587985) (lf 85770966892555) (lf 11879587985) (lf 11879587985)) (node (lf 12819308723) (lf 136347495694376) (lf 12819308723) (lf 12819308723)) (node (lf 1744981) (lf 1103472079396962336) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 7674737338654227218470) (lf 2007157) (lf 2007157))) (node (node (lf 102814874558611) (lf 102260353220619) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200686117039) (lf 8412670162993851039802) (lf 140200686117039) (lf 140200686117039)) (node (lf 1810589) (lf 1103490773108179006) (lf 1810589) (lf 1810589)) (node (lf 17249067257) (lf 972891874627551300) (lf 17249067257) (lf 17249067257))) (node (node (lf 106113677910173) (lf 1106016) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736550504451858498) (lf 9371972920119112007752) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 61029942616135) (lf 8191327223218675843084) (lf 61029942616135) (lf 61029942616135)) (lf 3326247))) (node (node (node (lf 9731940485) (lf 3375461) (lf 9731940485) (lf 9731940485)) (node (lf 1062946280492531852) (lf 1144000075715575836) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1062970472298815628) (lf 9371981942711529554020) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15906726093) (lf 909828290536620064) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013756563) (lf 85768349646859) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270038) (lf 918839882200645684) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232775720983) (lf 134701180813348) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 891813893100847152) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397525) (lf 954873081225707592) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421873) (lf 136351925076026) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114587295) (lf 1103509466014089296) (lf 17114587295) (lf 17114587295)) (lf 3514795)) (node (node (lf 12013838499) (lf 15704612970) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 1117004865827684428) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608413863) (lf 855785094202769428) (lf 128108608413863) (lf 128108608413863)) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p38541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f9c3cc50ab81ce42aa874c82b0f051dde03687772185439e07681a721554396029841b0bfe0fca3d0c0a30f4221bc45187450d2541be83781daa1670e8c8594ffb85223fea871c0e321b9438622584c8a1bf20b441dc8c310754376039829d018120be051879911821e0c02f8005214915ee3a2857a8f3b028c3cc879d118222c43c1882f21b7017486cc00707b5435e06d90d2a1ab2b94573868b15d5434e029829f0181434620584b6a0a706a40349052a19f00dc03e50cd860a04ec17e50cb81461e84864c86f11461a4a863c0ad0581431681f87e4a15f033c24590aea187120c1d190c188060f7285dd0bb014542fe25186aaa17b0aa435550bb8f3a42e681f805ea16f001c02e47a38f46028a85ac0f1024942ce3298432a16340fc42750af8496101c81d50ad81461e7c4508811069542ae282812ea1531e6405150a786220d3a852cffd0451428e05d86aa9157232445586c6a1430cec182509f8832132a84ec23b0076016a84dd03f0fdd42667fb8062a12f033411f828b2011425601e840f00b9424e1ba82baa123162425d508f833a02a405d8745069a0dcc1605009a05621bc3ee8227001e0014804502b8f161ec4815508d8e8a0d32845c8a11021404e00a80a320261daa3f4c86f0fd140560399014a11302fc2654f918b12121c7c848279162209a843c1fd050120d640a8834a10b0e0416047bd90de1ef23eac7d501451e6e3cd80a29f23028c25d8f910f31420e833837ca103411c0ea507f818a01e402e907da07e1e4a83dc0ed0251093e188824ea0f30a841b8506d817641b283bc06b049d417e370905ea0eb037c1c59068a0e70d041bb48039192200a838c0cd03420754094906f8f5a1f3a836c0a9058141ae06f82c08f2f214c40a8796a0d30a7c1605067916e206a3bac86f0ee9419638690638e5622d446488c68eff1dfc42e5061899a163a82fc6f10e19417620d84c6916f22e445b505b8f42028a82cc86710f2236a42bc8c910ad3f6e37382c505b120067ed88008e971be42b5874aa0af0b1416b5055893a1aaa469c8d511a63fb23d3c7a711861e12829c0ed025d414624e80c0a08b1b9c1629044a09f1e7c3ed80a30d1e08ba826c2510fc7028c80987e28fc323043f0504b83ea179c117504991621f62823c7cf207f22c43c35021847e40fa097c0a3204204ba822c2d71fa20c52821c8d51001410637382d71fd61c323f6c7e30fda0ae281fc03900b51e4646187909ff33fe415c4f818d8e1cac7c088a88f031e043a5476f81461e743b787d9045940e646187e28fab1e64460878e8ef7032415c4777906a028c3bd87a28ed31f543ee87690eee1e0c4199038a07b1e74051503b81461e643ce87690ede1e0c4179039a03e017a81bc39f206b028c1ee879d206722c441750318fba21bc419502f83ea08a2816c3a30a0a0f8a815c05b000604a2814c7910fdb230c3f6502780ea409624b80c0a047408405147738ee6028a3d6c8b10f5940863d688b10f391dce3b9879e8fe31ddc3f8501f800e0f723d5c8c10f55407601d80cd2037016c7fbc0a31fee1e0a3ddc8a10f751ebe41587cc8ee71dcc3d78128a00b40143ea5019834e04a280bc8c10fa91ede46187b6a02b07f4131482b918220aa809c8c30f3540461c18370a01f1f340eb500d83aa028c7fb87cca0171ebc45087daa01304a402d90078f5640164608782a007230c3d350018eee1f727ffc8d7112723244494ffd8fba028c3bb87a09ff707d41134ff981461fac7fbc8c10f313fd67bb870a8f03234c3c088c5918a1caa7bcc6f11ef13fce05e83709fe31bb42b084f29fa33f444004fef840a081c36e477f8efe22f27f6c6f11fa93f267e488009fd722d43fbc8c90fed1df645b877d10360dda7f4c2b106ed3f9e3b4884b09713f960e283711fc702fc2c04fe18e021ba43b183090e353f7e43b877f103a0de27eec20100653f6e3c088169fb3215c46488729faf07441bc4fd58e3e1d2a3fcc7f906f21df440d4fd391a63f4646a87f49f9f0b647d2c72b1f4a1fe2387c6e10e1d22b645686c69f9b1f1442cc8b910b13f2e37e87589f93235445948558a0e2154430c8d510c13f1e45c87f89f0b1b2c7c24fc58cfe3f0e2ae843f08e93f062c684cd916e22e443a44c3898602b42664fbf8dd6174439d84f29f7b1d7c38c4fbb8dca144c26884e883ff07fc0fe832a9f732ddc3128aa29f6f0ae43ea88c10fd53ed6198832a901b23044064fb38ec20cd43a043ed80aa0fb27d8c8311f5f22843d74fad87de3eae2f885fb0db93ea605980b900653e9e39588831f4b22e4465420183fe080436e4fa380aa127c1f64fa186622dfa70dc4a90181378e70d8de30a0238527cfc6ff0e393e7605380b503d13e6e37486fd0e353e6624d84ca9f2f02ec0f44f9581be3e4e1c582c09f2323044254f8f85461ab27c6c72b06ee231c46488189f171a1c3668f898aca0ce43a04f878d9a3e1619b8f838aca1d027c0c8d511893dfe370870d0b8a3df645a8881919222027bdc6e10de21c7c30a86190c361a247bcc70d0e923dde4598f7591aa234a5d1cba3186214546294ba38a32147c6144b9d8dc218bc2918710972f135c26c8032970f1b8438786b905ad105e28b84b1082d2e165c285190a362e1a5c2cb850a462e5a5c5cb9d1746145c5c5470b8dc21c2a20bc3d5082d) (ReplayFast.packedGroup 6 0xf74874805ea1e306e407090f0a35f14144648fb1025546b60ba807886970a341ba834aa35700f4067824b081e017a8d4c5ad0cd142b614683752159469e0648457008601f28d2c0c908ae010c3ea51a3807a0ff41ee91a1a1d20172789cf131e2e10347874f1387fa1014789519f85461274354519d837603e40b5519b8d0e11f28ccc5df0d21465e1ba81a3210146560d6812882ff03cc0d9817f02d5464e065804308ba01f28a3c67d228d46460b581010a85463e20f8302a31b00ec02f50218b6a40828c5c49b0b01180630086070db946262b1874087570eac1d486dc8fc701ac14983110fc5461e8028228a30b40ac8058226a3070a841c0917aa303062c8c08389871e0e243a05181858202fc04784c8a2ff12641f7517d83da448c84e517b81c60b028bcc17103a945de2438878a2eb01440e080c0a2e70e1c3a05171806e102c22e916f80ba45b683e807aa2d7214c25d51698cfe19ba8b3c5a70ba145961b8915d86664572880c0512201458e150906aa2c302fc262515f8ac21d028aec2cd0655456e1c082a105810d561aa80c0a2b30a840e290f29c37071470d51578d5a1aac8aac5ad0cdd454e1cf83daa2a31a0414151158382014488a5141895245028a7c2f905e61b728a6c4a507e9452e14585e10d21386e1578e1aa29312941f951478b4e19ba8a2d0b1096d450e25283eca2831d54895513f806e016a89ec2c5062544ee22e807aa27312641f65137a02e3fea89ac5f707e944ce0959131a01608ba3b8cfaf0ee144be24c84c4831f03740c784710121436643c87a30f0620d486c805ea25b1414095500f90f2403a895c2af0d5944a62728114a24f05b409251258bb60fd2890d12120ad448e3c19017044d44863bc87f4a23f0e7c1ee511d89320fd288dc68104f94436157827f894e030213dc27f0e7a09ea87ac84b096d43463aa8580a19f3e9c2e450c180f21e4c81f805aa1671fa412850af8d020a02854d0c500bd425e3959091903e0de283fc05b20a7401c80c504f891212e27cdc75f1f3541163c1902d8f5604a23f6c28903de1fb4128501d915e21dc2c643038e2a191a17dc2fb0daa0c0a7d6d03107b91f5603387d48f031c7c3c04f798532413a5c5c0551f592e1603690ae8eef122c3bb48d583424072127c06b049d234606890d0919f121c84848cd80da42ca2bdc4950af5232e14b90529193123481648c780ce41fa461c71f1ef123065c28b8a9173068488648b180aa43d2456c1a1025522a60d09096914f121486048a580ce433a451c7232089196e390865a8cb31c8432c46578e42195a32ac7210ca9171e37185c68b931b8c2e4415580d2055203ec06700f90946035825082af01a40ab415980d2056203cc06700f110be036842e885b01b4216443180da10c203dc06700f50b6e37382da85b31b9c16c42dd8dce0b72277c6e509dd13b637284ec89d71b9427542d78dce0b5a12ac06b04a910ce03684328e1b1b8438647478e3e1d1a189c72306250c663918318862f1c8c18b43158e460c52388c6e10e2113a637284e88e931c7c3a4425380d6094a2e5c6e30b95170e37185c28b8b1b8c2e2489b917222b2432c8b910c9220e45c8882912f23244544845919221123e1c8c90f851db6458876c8f5322c43d44879918242a23b3c8c10ecd20e6460889a9043230441c481f9042207a405c82110151ffe41087fe8f9720843e5487790f221da433c87910cd217643c885c909321e442447c990f21f22448c8a7112d2236453888c908f229c4234837914e20da442c8a711091de646a877891172354448481591aa222a33dc8150cf5168e40a85a2914320544524853902a214a414c815105121be43788a2911f21bc44747d390de1f4a436c8a110d921a645088688fa322843e8476b91861daa412c8c310491cae468872a915f233c39548a9918e1caa44cc8cd0e5521f6465872a8d8f22bc363477991521b1a33dc8990cf5168e43e85a2802b1de400a47718ee200523b6c76d00291dae3b580148ecf1d9c00a5081819a420288cc31103520a4c1a5501981da4062872c49921c9415e37390568e971c7c3a54fbd8dd23ef27cfc6e91f3d445e0708f988ba71bac2e9444980ea112211bc053046d098e03982628e2f1ba438b44f58dda13d21f7c05507dd024603780908ba31bac2e845d98dd617622eac6eb0ba9175e37585d689f71bb427d44f78dda13da279c6ed09e513e637684f88e331ba438c471d8dd21c7238dc6e90e3505ae038816a87e301541f843f380aa0fca7d1c3a71f4544561579050a2271f3c0ea51118d061d02849c5a907614206840805aa04316cc01947878f0e22c43f790928327033c810419183261cfc0c8510f8d0e09f283dc28d01a6424a815c1a920f50fd602a83f4902706e42c047dda0561f6643788128f7b1ef43ee43998fb222c4407439187321ccc1c84843902a210a3dac8c10f691dd600a87750fb944360748128a2170a0c884c0db0581441e18382c0a20b01c40df90f2a207085c7bf5101836a030287fc1fb044143f609881028fc71f8c12a50fb860e0e5287cc2a90d5d20461fb84ba8f3f129430c40a381461e7c45088110699428e05e90a2a1ef1e7c05150f581c6126406050f381c643c624d80c08fab1f5403e50ef85460b02876c37503a943ae11f90089fcf01ac09747998146)) (q (ReplayFast.packedGroup 6 0x144717850113a14d0605c80b526821d7c2c05341817202d438d86fd0b011f56298935b0faa02d405c85810e2a4d029aecf3b0bce3d5a9adc30b0faa4d6605b80b500a6014417d870106024b7c1668370a6af207c46e523f867248fa9aac55f02c606529a9c7f705b14d467e38874a69f02dc05382c0a69b157c3a0534b80a601441b382cd06094d2611f823b1d491f56298830b0faa4d029a1c05500a6169430a47d581721d7c37480a72686132c3ea80551e6e3cac1fe89128fab015479b80511c5602dc053823f04763c0c75782c104ca09cc19a82751dd637543a08291006e031429a85371e823964795848b08ae069c3ea534780aa4d1611f8efea68702e4053805309963b3a9a0cf4b267f02e405384caa67b014c028835d05f5436e3c488310806436a1a5c1a306951da63b48228a6770b3499cc331064d4cde2af819aa66b0e7c1fd83daa66707b4998c29904514cbe2b184f2a65b0f740508228a65712dc85cd0b9109d4ca6413883ca64f3ea41f75325894e0fba991c5ad0ce14c862ff928ca63f1a642d6860ea63b02b405587550d5d4c6e3828758a6330a3c064903c9f070ccc7c15317834e03b40955315835e416a989c3af0db94c46148822ea61f06b4095530d809a175a985d1e50e214c262518661075e1122920c32f24814c1e029823700520302982c8b51102170a981c32f0e814c063818756a5ef19e497b511d884e447421452ff8d860b6a97ec3c125f716642e152f98d6e1ae495b52af8e0a0d7495752f7877e18a42e152f5836e497a979c6f10e154bc61e09218a5df1b0427185c8a46b153c91a52ed887e11f2975c5a525b14ba62d382590cd54b9e19c8687011e0a028aac07500e645527d2c6e71f494b9676483fd1d954b8e75e8ecd0ca63b5a970c6ff25bf1d8c38c52dd90fa3f1c16b5187a30e017a96dc6e10a46154c8e452d98c72174296bc07500e2157c2a352d5852221e2930d2610b1d4b4e3b888b8a5a3217427452cf8aaa4722966c56508f54b2e34487489bd337c46f481711b394b2645a87f71fb54b1e16c92c58ffe22fc38752c380de0064039802904420a0a960c06f00e60a0413d868525314afe44287faa57b37b40b88d94a447488c3954fa59f4a415a95dc8b525731fdc82b52b180ea01c42ad92b0a56f13ac95ac2d925671ffc42f52b189aa1522957c7610eb54ab62f786dca557226444285c2a553224432b52a7850202c405282c0a367122c8d95299803200a41104e49a3ba195a6f9c723112d37ae31589269b8b37ac94c8df302e637126f5cdeb1c914a96265847aa5470b147e752a1806e017483e88a4a53f07941ca529d80de01c409c813d032147de8fb887ca537487c2744deb9bd605d46dc529982de05c46cf5297854a080c11b5295a08a4252949c29f25192ace5648ab9077e2aca948c6b50d82141a104c20904161b72947c06b0512416a946c1fb046d4a2e2c0928981521322943c0e309914a1624783a30bce0f8a941c06d091a21e2940c24b1da949fe14b81b1207949f60de832102d549ee37b8748a4f3037c93bc1b7018149d606f927383720302938c4a707e52e1e1bc881910361fdc45b8b86a4df18a45f0526d8c4618745ed48d391a622ca7becf7d0e1949ae92f80c100e20caa934c453089a3682463c037118d46868d083daa4cf210c00a526581c203646d352638ca61fb20aac1a701da0552858d0b10971498643b88aea2530114894525f80e60a9c060525d8cfe19aa292c4e50a491e9e20684e50f4e017292dc0e901da36423d3c7a70229496623984c88317062c0f45257a18a41da92ac1f520ed494e2d792518e0e1b721ccc3990699493e05680ab0eaa1aaa926c2bf066a1a1c0438280a4970a240f78250a493124c2ef83dca44b127c91250238342408c09652478cae0cec1268324a48b0dc418f9164a4873f1c40d524186a20b34192523f8aca023c0cd523d968e2a543158b3ca38b0cec8e2523b8b2e171291cc4d10a2213aa91ac4d1246948de43b88daa46b14443a584eb10b22362919c7630e8148c6079816aa45f0cec3a5522da41613ca915c4d509e548a625486aca44f03742645225874e0fba911c7cb02f548863738898a43f2174457521d8ab613ea90dc6752395486642b88810b861b0427444658aaa0f14232521789aa13e290ac341062d484e2ae808f2423058c0cc520f8ad614642c751e38de2478a906c89911221962905c6d70ba148264028fc71fb5481e12f8fb4a40b159c2a251f98a2a47e427552038b4e19a2900c55d087e150a8fdc55f23f547fe3e488aea3fb215c2b588730b1947ee0b18544a3f3217445e870ea3ef216427551f58de21c3a8f9c2a706e144462ae86eb222147c609184f8a3df16ac2d48032a38f154c8e351ed8a3e13ac082819b08fe071c2568592a3d713542a151e986621d028f3c6f50e1e47968338378a3c7143c38751e1821e05ea8efc515239147764488898a3b70cec1bc51d9a0861f028ebc25f0cd5475639586b30e1d474e46282c520860c628e8d0630e15473e12f8324a39b0b1418c51cb80da01ac8e051c9a0c61c3a8e3c06900ce05e60e88178a38b071c1ca51c3916e1c3a8e0c5990cb146fe4199033200240f40058228a37b01b42478878a37701bc06c80c0a37315742a451b7809a08828dac0e103d146ce1d184072363) (q (ReplayFast.packedGroup 6 0x45467788e507fa100c1e98307269e3c421e9c40307fa0f4c029823f1db90f4e067803900b61e0c20183fd028e014c47089191dba3a2c1e9828b26d5382e18589d691cb0fdc05c80a7099623926eec4032715376e7ab8f450ca63bba6e3c051029936ee0d7912c99df04541fe840303f23caa08ac3f70172029c02a811526d2132c79b491d86760bea48ac1af0251045608a805503f2051c3cacf5b1eb90ece0d693908327103c6b24115870e015402981151cfa39bc0c98e7907661e541398e690476029c02a83f701722454262891d09623a3a3cac27700aa33bc71184710f290ece02a80391b8e03141d98dbb0f2601e26ddc05500a2387407487ad232a3a1c8c187959d12102c74743b380aa371c06280511c3a03a40298e6f007202d4010816d1b7605ac18787951d0e06b414b9009047639a413283b28f2b008405a816b061e015493e83b39cea014c02a8e6f03ea0a44062806720ee1f943f4876d0f2a22941d98e8883270e1c08a805500a639bc0c9878b0fe20a2c11f80cf0571045602a805103f2376c6ee8115034238e42058e32822b0e1c1fb805500a6014471f8edf1c723c540748193047e0a2c3c187ab115a382c7b388e1022938fe1c380cd00aa014c2058ee503ae1f3c81f8e3f03263b6a71fc0551e1d37761c38ddb1c7e102c6ee805500a238ca71fcddb03f20e1c02a80511c723776074934f06e641c208ac1a101d2033401c87830f0a1e243d5887920061f44456811503ae137c2b4937a9bb707e41c380cd016a01540298051004205b40ba816f1bb63b7c71c8ddd1cc206840b5830f1c7e09cc1348eb71dea42740f6829124ad38fe02880551c72014c76f8f151dd243aa6edc05500a2102c719840b00aa014c76d838702da102c0ba80551c7e376a786c55d08f538fe0fc8387020a029c028801701221a1c78681490aba015471f8e229e1b102c02a88a91e1d3ba602a802105160a5c1488f0d24fa3ba2772c58927113b860ba8ee08ed701ac0fa876a9dc3031c03d4e3b80a2052a71bc5d11c231b5c27c4e0b89fe145c28d87d513c937867d7812c870f07e4705840b1bc20e1c02a8f37028a3842705c0551bc23c9c1c381451c1538362d285d09bc30ff470683871dca014471481451bc1388e9a7838d871a45ca709c7ff05b90e1e1c38e1300aa10149c04e13870e015479c83fd1e59383e37a870e870f23941c383f70172029c02884c50ac2159471b8e0f1c46052c1868f9c9c1f015470983fd1c1d38de1c383f711ca02e405393970989388e1fb9361275a2692472c0551d324eba1c3c051070e0ff42028e371c1a3b941c3ce0d00aa014c02883871dc22394711438780aa01441c38e3b081a38ca1c3ce0d070e01549d088e51e2d4e86145823f019e38340d79008a6ff1c347f582d89eb3033c11f828b10f204bc3c1800300b5239627f89d0870f0e1c47283fd080a383a472c8e5016e01540288e0302960e2c8bd48e580aa239470984111c21239620284031c310e1e47281f91eb20e1c9a748e591ca01549bf8f3927031034793537f87fa10147964f5980aa3d6420284031e913d6679c84111e6d239670688e5071a4d3a772c50513a123961fb80b9014e015447284cb1c7e3a6620183fd080a3d7a71fcd7308163592472c74102824d3c1fb933f07024dfc248805300a2100c2028e991dca38fc7ac80cd0a0a23949c0537f87ee4cfc02a93a1061a4dfa9d7d3af1eb710342088f5aa75f01547aecf6708163d72817c291205d45f611d917ca75b146c28989bea757234c82f53a9870e45ea9d3c163059a0c9a9a5c70526954b169628fdaa74b08ec7574e0d9c1a277a9d1c6b905b14e869d0841108263db29d0cf67082a3da20fcc3f7267d07de0fc81f70ef14e7e41890331f5e40f4004812aa73b1d0c2c0539b8b3219d42e253998b4a174a9cbc021002e15842b28124a72b24340e8897aa71f192432385a50bad4dfe34286489c1b38349bf8145271d4e4e41d87d6a7230a5c804537fa6fe10141fe938907ee02e405384cb1ebd4dfe3ea937f27120fdc05c80a700aa132c7b346178fee0b72309c6170da2184a706d38907ee02e405380551c1a132c7084e0da7120fdc1fe933f1c194e3e05c80a707ee01549c484cb27173cdc1fe8f2aa71301549b483f70faa100c9c4938b271b14cc725c4d50ab613e26ddcdbb1c9605cc6e34dbb82ea05bc6dd538b8816104402a8f5ca713102c208840300aa05147ae53878ac213e29c2c6f10e8d4e0e21f8668a7030a5c811537f8a46145c4eb537d8d0e023c23f537b8faa14ca9bcc3411fd94d661d1842ca68f22d4964c7f705ad491610b905693374b2438847d58faa49144cd93590e2a4de405b80a700aa014c2018ecb12460b049a35379a48a14c44c5537790ae21cc9bac54f0b1d3f667ec84eea6e7004c00291b0a6b30c2c9ac8fbd8dfa3ef29aac33326a94dc601e805d26df0f2c9b6c8250f09266e3ea92450ec614c44ef86e9131612c44cd83350d0e15743a048f392fe043c479536b834221e29b4c40308163c9a9b3c6851f654b7e380830925bd4d963428740a6c7134427452459fc21c0405b80b500a60144185871b029e0bec180875f1f3a0dc418e9244a3470e7c8d15361931614744ef535fa57e0b5a9add09b05711f5618587d4a68320941e447d58faa4d047a880551e76) (ReplayFast.packedGroup 6 0x157c1999372a6270eb49894e139c261caaa48c32f2465523e28a851f189952362ce868b0ca9522e3668740a9130cbc1668351064d521e28f9485821e506a5f6ca4d17da292c2a88a5a97db154c2ac8bec949b15542a78557149952060258090a12f29942ac8bf6947f2e342ac8a3e94b3146452c488983a2425a16dc88711121ffc42e948105b5520e28f941ba5f2506a53ac6f10dea29d21bdc7cb103e07441988fb5064a054c19d817906f601dc1588280a9031b142764c118cee19d460845b7875e16da7f5cfeb0e1551fe26e81690a8948ee10b923aa8fb01dc142547b8c3a1c32a3cc217159551de3fe87ff10ba1cac35e84eca8eb0d9ca39c7050eb54ed69da84eca8e31b9c8e453778ad64ddc91c521fa43e13baa37c2cd24a549862b59260a8db0e9c24f8448a8d71c8433b8f8ca123424446e5311a6221d6aa34c675112d519e28a8a68a8cb0d9419254638e42166433a94619f4e17129e6c949279a27aaa2fd4070e1d517603a945b972e13caa2ccfeb0e21515e08c90fca8ab163c266870aa3e315848f851c38de2470aa29c33524653146291851b18a151463af93c4a89f04544c8544d9412277c2b589d0a8974e3c2ec54498dc21b9c4a653ad8dea4eb2a23c2a7288b06f41b8544382a64732a20c51f23da1c42a1fc51f0e2150f626080c0a877071c1bc543985620df2841d0830e1d50de28c8c24a38319d48e0543583ba0302a19c10502a60662a18c15b032d50b61b3942ca3db159445a88bd10ae21dc8f6542f8ec21d5aa14c10f285150b6382875c9fa33f4489e542b8e464a8e37392a29f930d0482f8fc9227950a67ed8feb20bd509e3818618a84b0ebc2e8420b841607f42e953e9a7d22362a11c51f284314845e9541f8a2a2cbaa0ec20f0bad506e38793b7916a1fdc42b93b6a8334acc275541781c2132a9a3d3470e214f7e38f93dea747225c43e88b51f8e4e8c386541583a205f2a09c10f150d383631b8e0ca823487c276540f8d162f82210c531084150363458c72a8171a2c61e54098d162d0a5dec5190a462ef2a03c61711695016274850707f21632a01d24306f9500606b8798a20718ac88153ff86fa419c38651f989a247e29fec01f04414fee15f8284a4671ba491953f9a39a3f4482b48d391a61c3a9fbc3d50bd14fd62ce868b0cb54fce2b5858ea7e30d045b94b318dea2cc29f7c74b246e4dd29f6c3c11f7538ce288810f03a238cc91c51f9821e1bd48fc53eb898211fa703c21f0bad37fe6ff8e090e8a381a9f4c8b720bd4f9e546810f188d4f967e382d8a7c71b843728b24a7c306cc06053df912e22d482f53dd8bc63ada906c72124194f6e18382fa91470d0445153d98e3e225c45a92f297bb147428f8bdca7af1bc47bf53d5853a0b029e9c8b50e154f4608793cf89de4acc16e497f822a25fa9d9c6e327654f3637393b2a79707440bb53c984060a941314df1821e07446f853c78836186432053c58dfa1d6a9e1c0f302494f060e88bb0979b147428f851117994ef69de8a88a77f06cc0f453bd8cea2a029ddc675186d4ece390867527654ee65a1868b16914ede27593b58d8a0b628e9c72323a54ece2cc920ca4471b940879222a7631c7c37891c8a75f418c38849fb93f619d44f44afb8e461c8457d53ad8a3247229d0cb3d0cea2d12995c0d126551f8e0d487e2938f18744e350db81a2436a98cc06726314e5e06681d6a517126c94551af835e46ba853c293214d46662499198a30b0a5c8c2477781a21dda743c6811d0d0106020807ca71706ac0ac52fd8cea4bf2976c55d25d9496606e9258a4df1874937513b819644ea0c5c1b9031549e61509278a35b00fc8d652138666484a8b8c0cb22e1093e149824e919f035446748cd891623322bdc1b10af5412e14a904a91871b84461537b8abe4dea747c4831d1d3b8601f8ee0a6fb15949be538985463e52974c68125d148e62a79238a36b06e48da48a5818a22928b9c76122e5480e33e92029ceb17cc73a418f8092063a7e5c75f1f95472e34091caa703179c3b4537b82c6151a9b9c16326d7151436d832aa6c301a403591cca39727f48e58948a66312a48eec2a90181472e37387210ce61a144f591dd23954c4636a8324a4db18dc38c82e50c21495e16682fca2e70d7498d50eb805a006c110479d8f3a000400691a0a183169c33e85d2a0e3033c3b44ff58db60c027b3d00700b93d761cf83de9eb7128c15486650d511da69b987689e2f07d49884f15809a0492788cf11190219e460b4f118cee19d46074f0f8df61bd437c8c909deb09941954ee9821e48d2558c3c507822ac25eccbdd24da2f62204c03708113b960f68297044d3b7e26a85449dbb06fc9184edb8b6200ca75bc6f11fea1d1a747c3a1089a10b2745c5f72649102606290c0808f011c20485bf07951a9e33f85b3087a19a2352c6a5017e1a9a743c25f04f939e60f283370ec20e5273ac6d10d961b5c7f7829f046d39be33c85c2938f1bcc2cb93050e1926ae4e389ab0a3226924e3c51f0a2a271a734c6791efd398626484229c6b165c30e870d116a220445587250b850e1e2f3933083f315940cd4115870e04540fc8e349c7f08fc145901a9c731e0c02d4e3580a20ff42018e349c67215c43985929c3b1d1c7bb870e99df1df438848e58342034c09743d39f620f8a1c3c1f9070e)))) (q (q (ReplayFast.packedGroup 6 0x4f8e37393e2ab730bf4adbc13f060956d61558236ab670abc35755b186820de27e9cfd320ad56be21d8474ab5b157cad64f239e463d443a28f54ab5b13740b095ad254a1522ad6c55f2afa151422481611f5156ae08a9349122556a6383959f0db9563601c805ca69356349a48e9eab4f0c0407e86dcab4b02ac0548370ab2356447a5559f859e567aad1c053016e55d2ad0c1c3029d5636122958ca6d74dac335559f85a200caacec49b0989566e15682369eef1bc47bb4e1d8de23872acbc5512b2d56667698f071c5e22a474255978962164aacac5672af93ac6768823b1d61564e0b08548ab233d3c3a28f2097d705740ee819497af3c2411f8ed4978f2fac5eb8bc6a59b023c966558f8db60bf28e9c6e723a52fae5f58c4b0a3a31ea5ebc5210a3e2f5a741cf231e0a0dd4741431386820c4aac6d3491d7d562e0e182faab13157c0ae8548ab0f2fa42588c1eab0b03d407b86dca86b078ca1a5583836e0dc2ac0c24b04863afaabfc565233555f62af8542aaf70c2c17e4961868225842b5895caaf34aec82f536b8d024dac34083390dd655e47068765269955e62d386810cde128c356821f043a169c340866f094601d405b80bb0abe111c019816109ba16042a2557783ea1f8aabac051016a0dc417d55738106065aab8c4dd0a895346386905f29a131863798c60a6d70ce4141827d010643ba967c6e10a2a4b3a8b2c3390b4e1a0412f866b2ada058c2af936b06520abc3aa81c522c955be58b84b1161d4fa69f49384aadb097c920435586a60d52ab5c33901060afc1405569a2062b32ab3c59925ed559637a8c66aac30934ab0556382c61522ab0c42b0cb1557e324860e8cab166432a461f8c3e3232aaec6290c562adaaadc71f0e423112aacc6f920b21d1aaabd3570e91555641d884caa170da4a858324a75b1b849d65553823e55462b184f8a6bf4d7c2e24edb8b5e3b6a82cd0590a11553e06a879891a71bc446951c38e96470c46c554d82c65222aa5c0d70971552619994fa83f3022c0fc540da81a31e2aa3c1530329551641d8e8eaa87166432b554186161c6aa5ac72129694aa644c8599255154fe92182d8a87b12fca1e427f80aa09faa9ec3ab07e9518e3719462aa770f149684f778e1e3ddc3a45539817a1312936c5a524d94ec637093b0a3fb10ac23a4fbb8a3a47f47dd553789622e22a9ac511179554ce1de929aaa630c2c38c552f85ca0c92a96c6830ba154ae185871caa53547c2a45527a89a1f52a92c5510a9e2c42a6cc0ad0b01508644b88d70e8d325e38f8721192d4a962508448a4a30ef47dd51df8aaa30228e4c55117e9208e0f7876d0fca41da3b3c76710460f2a7e0c5a50ba9315622d858c986b1bd48ef4c338ace1d6a615cfc10e1d2efe37585a524a12ed65da8551177d2f568ea87ff05ae1afc35c91c8979b159434194d8978f30d42918bc6978b01bc03a80a501664a925decbd5179a2ef45e24c2385a60c925eacc2328422f52611cc231866146c5df4bd597aa144c62a4bc59856145c5e255238dc2225a585c5191615548625084a3292553762b194dcaa3f12842c0551baa362a52a8ec1b70329546e3128b42a75f1b849d75519864e0ca403982d2aa2f01c40398328931704544c542d385a60b54019551580e201bc0cc55138b560832a88c29722f93f3e3738fcea3ab22fc8ea550f88fa543606e84caa9bb1354a6e550b85521d62a84c76106ae1d6aa83c6eb05a616ac36e54e58ac6539293dc4b117c5491e2ce868b248e49eaa82c6370e39540e2b1811f0a5a13eaa59c11f2965540628784faa9ff129c1f654fd8d064baa75bc56b0a323adaa72c52f29c953ce37394f2a9f7058ca7cc2cd06ce0c9aa7bc2cd06ce0c92a7ac5311f3d53ce44b881906f94dde2889376a9e3169430d85d4a9df1a0c2eb54ed8aa6154452854938ebe524a9f2d3e50d661afc96354eb9efe22d436192c8a6bf1ae49af54e9820a143ca73d4070e21539608f84faa9c70414297921ca9c31b9c3e287cb1f8e1cac35f82d8a797154c9e554df8a32148c5e454dd823e13e2a6dc7070b621b72a6cc08b08fd4f9637093e4a9af1b848e454d589621632a69c23f1d9d534637986f518c1474637091d0a7ff07449ff54cf8db20c92a66d0610e1d48ae2ad922aa7cb51c443e86b927c9532e387820f280d313628d8c4ca9930b341b1832489eb14b427a54c5a98a15442a98a4ea98f156450b54c59806156453b4a7fa98a30342ac8a7ea98b15442a98a569457531458a8559145553162a88553144d530e2ad84d52983013427c4fff8d1652347ff927aa97f1ba416687010db952f637388968efb1df438652f39f824bcaa5dc2cd06593df633a8f7d25f552e61589494a96f52347ff94aca5a34bec443d2d1110d52d67d392faa96707940cd54ab8ffe52aaa58c679078a4a6aa57c6f328e152b634586f70e8d52ae35c82d6a95319dca4d54a78d921b2c30754a59b46528e2828daaa5bb1b9c96e52b5a56a13baa50c56b0e8d527e1ea86230a36527aa0cc4d12831527e38788bb111a17a2a4ec1c723b54fde2ce868b27ed3fa619d8fe8a86f50dc616549b8e3e1bc4a38540590ee219c42e86f909a215aca025499859a1c1c18053ef8ad64fbaa4bc5410db94a6e372929aa92b071c1be52fd8c524bf2a49c6fd0ead51ee379947aa6e7) (ReplayFast.packedGroup 6 0x215c4558877247258f4163858f02224b4a481c5dd007e237c3ea88e9289e14b447dc0b9016a16043ea8a0d13be0d3c369805500a626447b58ee7137e58bc46d88772bf64cbc48648e9807e237c3ea89d691bf1c0401f89df0e0a589a1a7c9df12f61f5437e897d0ad625ca01fc5dd007e23a44ef89730ad61c144be403f928e23a42ee89df007e15342ad855f0dde1c3c45a88030fee0d3ca4389a50ad61c144e1434f8ace237c47d403f93be23a44a385dd0da6159c2a28153007e07444ef85670dde1c3c45a88030fee0d3c46fc56b0da61c1448791fb120a568a1a7c6d312060c541a7403f91d2159c4ef89470dde1c3c45f881f06f20cec01f855311be240e36989db06820d3a46fc9df11d2251c2b586ef0e1e22d440187f70ace014c028870505f62414487434f91f647ec4ae403f8dde277c38788bf103e0df445e88770b26035c1bc828d0362121c3698567116a1f0c40188df10f21e0c2a281530a86045405c80250f32112c224834f120e05e49e5803f00b90d3e32587050da6159c37789df0e1e22fc40f837906fa0a340d8848701ae22d43e1880311be43dc84587f70da6159c8fd828d03620cec029805105f625841a7890320ae1fb48e648dfa38e237a476c551112d23a64ef85dd017202d4382858112ee1c14377870f117e207c029805111d223b4497837906ee071c158959905d23b644548e30925f1c14377870f117a21dcafd890f116a200c3fb805300a20cec17d89059256240e36486d323f6157c4b6854520ae054c1078217239a27bc19c8685049a388c13e48ed8dde1c3c45e88772bf61c1c4598f750da2234c70e83410d1224bc48188ed295a475c482492f8da647ec4b348e98dde1c3c45e88772bf61b4c4a788e911a60d048fd892e89a703a4269850893b71c144ed53db82c6251619983268bbb58aca2685dd100a26aa471c665089117762ee88052899226e4018314900b02d40288021060e4f6c1a8816b03ca047c0a445dda89a054c05a870511c625144ef962b0dde014401085dd060e4f6c19d83511faa05ac46b81e51006052418a810512ba48d44ac47af89a2153c45a88b3117a215c7ba886110ee501491c93631fda4e14283858d0b1e043c1cf81a309261eba2eec9db138617749ed47af81aa07543d783dc8bbb134437086ef06761c1c1a889f912da1c8c1628315100a22dc432889b0e161774283544dac56238c05c80b50e0a160436985450ab6157c4d58021002e04942a6894513be01449ed833b060e05240e3858f10e621c442b8f751fda58dc4ed53db80a601449ed48e38e0a513227ac563023e13d246fc8df26c247ec471563d81de03a42754e61822a260436980b9014e015428789ab1fe2398218ac2c5062958ee33985d713dd58e6296963793be01444e19239020a043c0a481e5121d58d6296921cac47134428349458e0a277c49f80b9016a16044a7856b128a01541838f3a928b277c49f894f0ad602e405a85812c5614644a2805300a2389449f83072c4525169ee870712894f762f393dcac6703340ea904700b926462a7805500a63b9c7b5962f11b621dca02858d132258c62568422ac5f1bbc3a385e70e0e27dab16c1152c5158ae3808a02ac5326042b58992ac4f28342b589d69f4f3e9c73754cd8a9e147ca6656258aae13bab11c05500a63b2c2828ed2ac4314b4915561f80a60144b0ec6d90da20c02b0dc723058a1de2b0cc5051159585e45a961590ae4d8ab09c05500a6014438395e90db20c128e7c331239d58463428e110bad583e8eb825f299d475e34091d6a6e30e7c9b849e5935626fc28889e4ac1b182cacd477583da1dd477250a78352429aabfc08f2afd195633a8654aac7157cab155438cea550aaf1c6871c0d4bee33a92fa9d0f0cc4743404181920102976c67f25d9062e06c818aa35b031c8d653c58ebe4f12ab8c55f2ae149b634295e296fb1c7c5be508f8536423a71ac6e31c6942b60d190aca30303748c044798dfe49b223bc4790e7611da7d6c5e71f5a0e1ab05c1a12b814686205803d00b9436e3ed878900b6001411448ada1b6100c7d788ad0022000c8d05403a8063f6a91bc58d246e3f5290fc6e5243d582615f82bd01814f1637e8757055e4f12b03c7030d461d62b02c10f1fb549462aa9250ac07038482851e5a3ca1c32b00c4370a8557fe1519274abfb0d841af80c0aa7f54fcad855fb83a2154c2c755f9992619dc60e55f7850a0a0c15e8262a7f7020c9fd55f580de01d423e55f380e201d42a44fbb8a9e3eeaaf8c48d26b157be0988300abdb16a42e855eb8f6e1e12304c6090db92ede0e28370976b2ed42a78555176d57a63838614abcf15449d655e5a3e606dc0de8196abc716ac10e85d281ef03dc0cc420b8416098aaf0c161022e0662aefc03302be5462850d0a10ef943f60af8f0f822e43f2630cf0f18c140762b5901caba30b14ae84215842a415a5bec7230e422df2aeec4d709f1576e038807306555766399819aabaf047402755d59e3a3cbc3a28f32aba7071419355d186820c52ae7d18b0a8d57362a78592aae30584ab855cb8b02151aae4c29d054619aaa9cc0a92a7144ee021913aab8f1b642e853d98dc24f62ae2c5a90bad570e0048878ab8303a409555bf854e098aadec65304a14dae2d3936aab770cec3fcc7f905ad3c16782823f1da1)) (q (ReplayFast.packedGroup 6 0x8b2898c6d32b1d44862499380a17b00f41d0845726de426e062805ea0e3068c06a87a29e131a9435484a90eb53a9615482629bdf12641f9423d847a3acc78482391da908f66f78247047a3afa6f7cea504823a7a6f3c6e50aae225a6e1cd971bce05c46f74db79b8605bc6db4fad87f60e7c0fa84931f59391e0b98e46a04b41bc8128ae8a0df41bc570861d15c941be312862b18f940966428621191940463168c849cc300ec7304f9d8496018a7b5c03b00b93c6e11b82ed1fdd3b9e01b80789dbf08048db4ed981da055a75dc337032d3a6e0de832123213a4e0d09632856f426c15b4e73892e131a730c24500b539061d1848b07b938f601b805c9c6310ac2a14e25837e05aa70fc06b00d236d270ac1a120de04a2705c1ed045137ee34285d09beb169431b85d29bc7127c1d383f49bbf46fc1ee8d83801a004c8524c838546431c7c74c339cea4a4c2eb4c19892a12242c64a0d892a1a524fcc43f237127be4f786b526bd27bea75870c93b7043c2ab941a93a31dfc70749c3890612e24dac2c5224126be3978e0c932714648e147478de61a2c3a343af8dae15142a483af2549264633f923293130d6c1c84987888e150a4c2c30703ca0e424bec46b244d25ee37192a892e71454b0b91f492db0144a8c80f900652596145907092c32b9c4aec677157d253e641892f8cf23062495c1b300e203848124929836605aa48ec1b72021245e01c80eb02de03340ab95eb00b9011e226804692270b84176953c921f06bc27f95c0921b124499a490580e60a94060490389160e8c1ed48fb81d6067c0ab48e9881a115c8b748e78b0e06949cb47a780721e9a46fc39f07f613941e448d38cca42f245cc3072679226e44d881890e3156c76f48058a5e3e6a3d7c5311f3517967ed8503a56648e2278c33b18650b1e067805e83ef251c01f81f7058e2744278850f13be383c45a87f7022a17940a281470a06264c49589f9060e14b44e1854f290e243c9aa8115132602dc05a837112da584c82b8639042e27ba281c50f1c1e22cc7ba811500aa014c2b5874b1c3a0cec3448503068256dc36c82cd0c3225923b8c68525d5179601f81f7058e2744278850f017202d42c089df028a051c2f284f1028e051428789df1c1e22d43fb8115016e02d40298051132624ac183852d1386153ca43890f26aa0dc44b683050e46415c36c93ad041e085cb1d45e5822a014c028856b1c3a17947128e730bba37ea2f2c05500a2179c7498e3d1c2a177606688b900723d9a281c56b0dea143c02a80530f5e140c48989870c3216b42d285951312261433a91028a070154029852d122e26cc30c85ad0b4a16544da89af2776440a278c50f09e2277c70788b510ae045428196391325140e70788b31eea014c028850289e302dc02980510ee255d21ecc5ad23ad0b1e163952713ad0b1e0fb80b9016a160401f89df016e014c02882c7020a05141ec87d5141a0bec180833b0db60b3491a8371137e2014278854487b307dc4ef83d92c4d0b1e0fb80b9016a160401f89df058e04542ee87d50a6258a22eec1470a1e0154029805128922834b1388e7129a513c29689bf0a9e17742f28307034225ec0e9897b289e14b44df84d10a9e1be4473850f125221c43a5923711ae236446e885710ca207c1bb82b32c7a141c242877290e325ec029833b068256dc166896a8bcb134437c805500a6014428495591c4a38f443184930bce033442b91a326c517766fa8e731d26387c01c810b0bb90b1e0fb850f13be01440a481c72a4e589c2f282c7137d1dc616683008bcb283402980510a9e163c4388f750a0724743a543d98a6258b20fbc05107b205341ec80b9016a16044ef805500a60144504871f0bca1b84378877123ea22cc7ba88d30ad61d2c7b58ee71c82378c14b850327ba03a40d6812903ee44c2469c5e514121dc44ef83d9243a26942a78115130247d445e887700aa01440a581c72c62164a3b8c5e507b248744d545e593be28241ec877113a215ac28887d50bc91dc650483d9017202d42c08e0b13be015402980510ad61f547b58ee71c82378c6c188e7007203a40a581c70bba179690e89be8bbb140c37c856b0e3e153c2c7887310e2215c7ba81f726c61d2c1cf877123290f665048105017202d42c089df00a601440108017245604940b689d10ad61f544f28ee71c823d440a081151d3603341ec8297115245f478d8ebb04e6231c6ef43d98ad6234c91a89be8223153ca41403f8e02277c01f81110a323982088c03f0bba1b4c4ef83d902224e521ecc5dd007e0f647ce870513ae277c05c80b500aa0144b1385811c3e140474943d9807e1b4c088c11113ad0d3e9ab95b08223143c99789e4807f1c1447485dd007e0d3c46f87d511ce51244ef86ef141a1c7c47d8111120626fc299854f09a20fdc283886310ce219442b889711b621d49b18fd50e8e163c2c6845b06860d1424483d783a61e62163c52d289d04462ee803f11be23a447d87d5289e14b447488df0faa00fc2ee834f017202d42c081110e0e27dc1ec805300a2389447d8a0d129a239c4ef89bf058e0cec1a1834505f6051c0a28e731bf6074c0858772858f4fbc91a8ed9038e04141748148822323a446f87d5007e28344a6944913be240c4df84d10a9e1c7c47386ef0e0e27dc1eb85e70bca1d1caac88d711b6) (q (ReplayFast.packedGroup 6 0xbac17782e31b2e5b7c6d1953d0756176c89c841b1b4236b484a82430f065b8680b916eadbf025c0508481080a122c2498da51b5e01d406082a9054636646cd81f5047e5b7611396dba00a018ab6cc23b2daf36741758d96adab016cb69c03d1b415b461758d8ead9f100c6cd80d7048a00ec02f878b0fe21e0c41587f31b5e12a42518dab1b4a240c28284fd1b1e5b3609e8da88fe7366c12287f2ad970e046ce54a39c36528ab64c38b1b395b1e068805ead8b035c25d528fad62365c06b889d206621bc24987eb0bb64a5c9468d9905564a3c6cf96c3835a5b066c796bf85d636723f5c7eb114d5af61728d9cad773e8c6d156b9a7920c84b5bd0191b215ad63d190a51086004c21956b380d601b46cc8da5092e497a71cc22d0ede405c0008e38870f179c249903320920f740098386ad63035c14c823f2d5f100c89056ad87fa3682b55c53f1b492ce62f0918716715aa624f80550bc2090492f8d99205e405c3c196a7a3563682b52c64b08915a8e0d881a91b5614fc6c856a197462ba28c3c0010016461ab4fc06d090620bab4ecfa31b495a6e0498062ad3340246c756978fd60f72b4ac53f1b2206a40d391999b3e0bd46c74839a52e3662200c24b08021fce14780d705711fae1cf8da08803177c200828f01ae12143f787eb0fe640cc41c885324920f848cc86932a9612ec1ce83a30ad6192c2258da5254a36aab49cd9d2d2304fc2028da8a7e3179c1cf849307c54ab690483148beb17d49564de98672020c0cd4db79b6e37a25d4d3f117512e5606681d4960b2e54522810f1609385eb488e1708ae369ab48c45d089a369285cc0d12172270ab47c4a72d1d43fe37590fead1f5834305803107e95a360748772aa7f01aca9f568b831258dab44c5012c5542de85b88a6a5430314950563780920492b18c44d1386194cb13c84d107610ba4e1c44d13852eee3a28bba96730a64121882e964b0344208963095c758ac37486ed15c62ce4288851916492ce657186e91672589a571c6eb0dd22b8cb13851518da085c56f4ae38dd61ba437685110a3258da56acac915c6145456a4d7799aa35d46bb962aad0f129c1fa4b398a2a2ce23cbc79709715a1694b929305055a0e235946cad0304bc9cf958180220f6aa98d2cf1d6608ec76a52cf8486092474f4bd7ab022f5a746c3fd1d193e06ae580c09d4703fc0b54e9d9d3a3a8a6f6c7012a6137ae18582fa8b7716ec7c04dd78dea4b3a4e5c8c71bad26b6b408ded1bd659544cf89ff0cee1c8495889bd0aaa278c9d689d4935326a428a851f139526a64d4851913595a062ae86872be959fe268851509d5515e0879456acfb1a0c2b095f49bd727b46f58decacf701bc03990aeab9702cc057807500e2572aaedc06f00e61cbc3998282aa7f0a4c3b95323865e576a8aac68122a93e263438f88a58300ac1fa52bd80ea01cc99148898aa622228abd1570cd9390e162953e9bdb02c40528a072cf637b416092c09bdb1c0430d87332a61379695e8de49b7f36fc72181731bd959ee30d92de9d3b090c12582491d3959e634195f4acef0b34aed4dc182e63702b3acd950b7e3682a5dc07300e20d9ca5d567380e601c41668fb4ace305c40eb566f816602bc2c0566d80e601c4a5d566b865e0ca2a26c7030b5a5132b34c2c104f5599e3158217280e417a708c5611c2253bab32c7210cee156444b5663805e136c8dc8e259c4a150ab30c33104d20a8419581bd0181597e39493dd8c564f72b2ec5530a9e2972b2dc1e52cb3047c91f55198662546412d8c22aa3300cc0b49518946b15442ac8a34acaf097c16a81691f6959560398075228d381e3428e06aca7097c1988e872ca30a0c06d8090ac9f16ac10e94eeac9b0c8c36e55578682555cad841078592041c16c4e75a52e39d4335564b8aa6225ab24c3c525f55916b228d7ea0fb41f44525647881635bab22c4031af1590e09e82feac832204964d2c90d86171ab15d62b2c821ba463256418a3e314ab1fc67913dd58ee06880cf1a6d58e68698610845707b411d822aac6f30e410b8aceac6301748b5d16b0f1958be10b8a1eac5b1b0c16b562b8dda30a2b14c6eb0dd21922b13c6eb0dda30b456382171639580e87489029ce711ac06e8e72abff07b4af5c28b0451574e8748060ab6f106c6b755998b2e4aaaac7c0d1234152d633a94b497bb30e45ee8c6caaeb1484aba4bcf979e2f745e055758a4630b246fc04511bd549e39b86cd2be535de28084ff1aed53ae3838304a95b1a042d6866aa907085cabc545b8ac22642a12d425089151662d686970cd5515e2ab8fcea3131bb419c9188a7a704147ed850f28b13b768dc8edd0a85486690c93d2a89f096c7da544d8d2e183a9eec21713dd4eee34b9172a72f12a4aff539589aa48029c0c43f26f53b1625484a123513aa60df95d29d473a8c11f823b1d513a8e75182451d8907662c481d8a6df033c14490f6a6bf1cec39e8196a6af07ec8db42b79cc2091415b533d89aa0b340b49456a66b1bb42ad8740a2b3524c8ac8fcaa0b3134437c874b0ad6144482c53298e761cfc14052d38ac6516a959c3a1085e4ca41e54855a6c6134442a5191a92e0caa723c68104be0ca419286d90a7e19ba6dbd1911c8e36da7dbc0c91f6d4aa634185d8a38701cc1549602a32305d46db4db382ea05bc6d9516f852e) (ReplayFast.packedGroup 6 0x6cc1ef4631838206f41efd6b71b1d011eb5f8046840b17fc11b40479b1e3e4c0ce80bb040a03340238da9219604b47d7878900c6016c20a8405007636b46d193211b290cb624390ba840b364c0db8d9f037236ac0d98d911f2608141ef8daf2032125414d87b12d3e1f64067908e840b364c0db8d9f036636447c980bd017602d4057820503f6080c6cc832d062250d40f08a9f141e2a6c2a9817d0f922074a1c827a808f3e4c066914b1b5e0f7c0fd8d950076016c3c1878b0f561fc43188d9f008e41ec8a84631833a06f4318925b0255452e066819d2e52452c000800300761dcc6ca828f052a5c7a8a5cf93019a06748a5805b001241128a5cf93033a033483f901b1b220a6c0de8d9ea1973e4c05d8da909fe14046d58da3037e06e4b978d911b2636b4066932120fe00ec6ca43e18f6620d41f04f93833a02ec7c9928d252e3654b968d99048a5b646d7806b052a366c6c78d9d2e6a0b948bd914b1b4e364cb7f80d10366496c3b94f939f2636b40ce85db0bf217fc6d78da309265cc46c781c10376070c0da8d9f1b2236ac6c9829b0e8a01a406690caae633e4c6d685f91b5e17fc6d184932e6236ac0e281b92e655cd66ce82451b360e2c1c09733a296364ab98cda30a0a36bc2ed819d025a1ecc41a972507c6016400680110ee60a6cb8d4f93815202ec1258d9d1b360bac1728d8f008e3e4c6c943df817608dc2fc960d07be368ab97c1c3038a06e4b978d8e87bf36b40998d8f07be14146d581c503725cbe0238d9287bf02ec0998d8f1b5a08dc2ed819d025a1ecc7d788350f12101c030800707bd3d767ae8da0ae5b3654124824522a336b48a88d9a8af313f448685792e5721b44185729892612242478da31b4e3694b93c4191f45423e8478d9aae4b14141f05723a14e3662b7dc41f0995452e0238dad019a367c05e8c9d229636541228d9b1b3a45446d796fb1b4617fc4895151817a02a405d85f905821aa494b833522a15bee0ce829b09265bec2828dab037e364492d972180d21dcab7dd39f204601acb54c00d1b320f8c2ed9296a297011c6d680cd01764c849468da30bb617e46d784930f3b468c6d04047819a367c0ce914b1b5e011c1248d952e42368c3ce8dab037e496cb544047a29636bc066819d2df6365401d907f00b636443c18785037e1eac4128dab025a04a428284ff0022368c6d4860b24e2378c20c8da11b4a011c6d356fba29636bc0668d9f2e42368c203879d00c636ac3c181bf0f565adaae1ce611b29452e06696fb1b2206fc6d58495229606746d09095252a570c3c147dd819a0dd412587dd06995c8605d860b25191e76066819d080e1414248879d051a0a4cb8fd6f11b355bee076819d2d534a546d0569f81da01a40ce8772a297025414a829b051e36646cf8d9b038206f46c78d9104ca365401d824920fd443602a89ad0182497c14382ab054236646cb8d9b03ea443411487df1142452c32996a91b49528e14c82430902129424c849f0d2636ac6d38da508260344b4f8571097518c61018d9903f6365401480232df6182c31894a31b455bee1018d9903f63654018802900465a1c6d185051b5612a470d8755038a5bec4098aab01c95c764d697192e375af46cf5719851a0a6c6cd8daf01c6127486957178a0204a46d481a12e2b051c6c95713835a5b8a883d1071b395c4694996d91b295c3e24183a1085d5c3615684a70d510f4e1e9812cae1700240945709881e3682886c9ad0bc617846d1910d1b5d5c1e1888158ae0b06b4899903d025e4124007822ea267002400591329c1708ec705570386ea21e43e6905b0fb20bac1a591191b1e0c3c6c88773172a039cb7648d583425c0a318c60b1b4617e46d680c30076101c124805f0f061e2c31887f11b360ae614482b88c63038c6d38631090a12246d1860b1b5d18c606f8d9301c6369c06187ab1056176c03586311b46229c00888d5013a0a4c6cf82f50252363a46ac8d510f25c0e6c781a305ea367a318c0e31b4e00ec2ff8dad08265b1c2ed820f0f061e2c80b888f2e06365c2ff8dad0492104cb3a8630ae0707bc148823b04515c06802805eadf7038c6d396ff01865bec6cb80ab2e06368cb808236ae07037c6c981a100d6038c6d380c3080622b42828f6b1b561e0c81f88792dc60a546cf91411b5d5c0601880ad07e95bfe24184852dfb36946f18da2adf70a448be56cf834a5b3c6c956f987ee030c6d3841b1f3a36b2b7bc1c521a1004e00880130256402c11456f5906220cc7d790010256003c1144de19bc220c2b79cd931552030c0a882eb05ce365c6cf8297034621e48be806b1b2a5bc61328d98add736acb7584fd2dbe36a2b77c30f2ddb05b40b556eb9b565a4c4158aa901860f6c00680071b3a017417582e7207e365c93f8d9eadd3038c6d380c31b424684b73c78310423a3ab72c1a3051a21e2b71c06b052640f2554d6df15525b8609d8d9cadbf04fc6ce50e3a00a08b2557c28b0522366c8718d98955712748684aa9890232740a882eb05de0b8c1738d971b3e2aac55482431b4e36b424284891b4636bc2fb953c9557025c2408da9193a054417782e305ce367c5548da7090a10446d180632a7a1e0c2ed96e09553364c6d496df01c6366c0a8837505d60c1c1858d97047e2abc554851915555b7e0998051012e12046d48c9d02a2))))) (q (q (q (ReplayFast.packedGroup 6 0x30c0528d9b055a011c0728d9d05ca367cb8c83750fba0d346d6880f0bf240fcae1d28d2b8542060d080e70006496cb769080802306b481f80d12dc636643c1882b0012004443c82971b2e4a5c2ed860b114e368a41cc1ad01a259d43c1903f10561eac0948009002256046d7968f1b46121445396e30bb620e2b3ac0d1119556f60d680d10002001c001803b025236543d987ad252620d42ed88a71b46182c6d7958189120a6c81e54fd9b3201ac3c188791b3a3e566cf81ad1b1e068c3b5c13b1b2507563c1882b0f0a0fdc8c1841b1b3e368c6d08297073e09946cc81f50ed6039c0ea82a31b5e124c2f383dc83ab09946cc91831b3e1e243e887830fc2011c8bd8f9506e6364c83b824f03460c3c6c896ed03a94fc611f82c6a73f4fc46d050518546414283ac39f09260fec2ed83dd106a1e3401e90311b2641d46cb8fad230b08fc6cd5075807a0e7c24983fb0bb60f7441a878d20ea366c8b1c0cf00b9452eb718d98a0eb0fec01e903120ea364a818c0cd00b93eb62ed8d9705323eb411d8d9d1b2a09946cc81f50276363c6d08501045e40c49f84fad9b2e36747ca829d1b323eb46d050b7a16e06c40d28d9f1b265b2c8b150b788060344249829500d643dc43c87a31f5e1e0c41a914b216e179c6cb92931b2a00ec02f97111b1e14148a8d5811b7542de0358295092603443d1883510f21e0c20190b6a29703443d1883510f21e0c20185db216d40de1fc9036a28b0a54ade47e38bb61f8c6cb829f05820cd4b4286850c820c246ce47e38bb6121406880470bce36bc25482a30d523e3c8a0864b0e86367c89690dd0182366403881f50fc63642896c29700a2363c0d6934f06e60d34407908b0f5a5c2c87b50e7a52e365a86dc06b1ff140ae9cf83da9ecf551442643cfa0023c5a023c047079e369c0e0c40b1b41011e1e78da701a2011c2438dab038606fc6c78d91203206ce7d787891195011e1e78da701a2011c0348001001236440dd81bd1b1e367c7b39194808f06cc6c983cf1b4e03440238d97038236b412191511b56018c3c68853119d07060d98d93079e369c06881c11b46011c6cb902b1b5e17dc6d090db052e0a446cf8d99038a3d6c6d591a11c2e16248a250db9b420f3c6d380d1033a427681e908fa07e4682815c3cf1b4e03440238d97033a0a6480fd03d207e232e8d08da083670f3c6d380d1008e365c0ce81b5036606dc8158d8e83830f3c6d380471b2e067405e80bb090a232c6c781c10376070c0da8d9f1b2236ac6c9829700d2162406a903d21ee21e4819908b1096100c25b901f1b5e5a5c2ed86ad0e86368470b8f5b2e45407e1e78da70806011c6cb88cb1b1e06d46c980d5090a06ec6c88069033a07046cf8297207a40fc81985e71d17407c02e48cb879e369c24280471b2e06744658d9301aa3a2c2828dab038a06fc815cd9f1b22496c14b97209d170f3c6d388cb1b26377e24280d51159232e1e78da7090a011c6cb81b3037206dc6c88dab1b3e034428288ca8fb312447458da2879f011c6cb819d079e36b43ec8d9f036e07040de81c51b26363c6c8925b1b5603340348ddf2056368c7458d9d2306366c6d0828b047e00f480d4e8b892a12346d78e8b1b4940ae3ec8d9f037a364403481b71b2603340e28dab0382363c92d80471b2e067424885051b763d648738faf1b360a443c48d99213a3de61328d949bbf0fdc20d8da11b4600f47b38dba8fb30f3c6d680471b2e067405e80a901760a5c3ec8d8f0376070c0da8d911b56364c03480cd1bbe366c815908f0f9a3de2847c19d250621e46d28495092236bc6d1841b1d170e9c745502b86e645ea6efc7d91b1e06d46c980cd038636ac1e78dad008e365c0ce80bd015208fc1ba8ddf1ef3076c2c38ee58996107c6d44ddf8fb2363c0da8d93019a06ec6c88069038636ac0238d97052e06743e687d110f2436c24885db225a368a3ecc19d017a02a43ec902b025a36440df8dab09fe14146d4909f1b451f660238d97052e067405e80bb0f623ebc3ec90011bbe08ec11f8d951b3636748bd8f9504ca0dcc6c98d99069a033403581f51e2e1d0c7bc85db1f1e36ba6efc0471b2e06749c88ee51ff6033c59cd71f1b290f7e1328d9a879f011c6cb8243079e03346c981b5036606dc6c78d911b3e0f7c8c28faf000a1e247c943cfa296011c6cb8243033a0f3c6d185e3080e377c14b8d9f211e18c68038062879f0f3c6d280471b2e090c8a88dab229618c4319d0951b4118c603680471b2e1e0c81f87ab24fe18c46cf43cf808e365c1219151229606747d183f71b42018c01e87830f0a1e2c3da8825111e18cc6d78b3905220a2c6cc8d9b0cca0f3c8cf4b39808e365c0ce901b00d236440dd96988c67090c14c8b38879f176c6d084191b520fdca36844b08d253f4b6c81fd2cea18cca4783ceadb3067405d8263061e059c6c8854502b21b6c07693390382363ab5bc20904c55a7e2d686650c21452e0238d9704865c2404b91511b5612446d1914b28731e0c0315151808e365c0ce81c3038a363c9c88d9ea297405c05080471b2e452c2ed822ca297025c0238d97033a452c6cf912d1b56070c9c88d8ea29707146d5912d891a378c6d2432d88260cb2865c4191bdd423e0ce81c1037a07146c7925b225a36aa15dc28f057539860678e609f275c2403043df836a) (ReplayFast.packedGroup 6 0x9043f387bd04510566330825501f2364403480fd01f6001c64e83871b360a7414f8d991b2e05643eb86950bb640bc1218dad0ed63eac6d1476b89261e6c0668d931f5a5b3234ac15901f236443308069000e1a543cd83119b3a03343b5415981f2364412a83871b360a846cf829d1b320c4433080e70f6e05621c3d6d7047e0e1a417d07b1b3d1eeeb6990ba870f033c003802f070e12242498da71b465bfc6d08dad0d5f4d6c8d54387819e198407c8d9100d2001c81e8255017e00bc3578da32d260e1a357c3f507da176c1fb882e8cc3095405f80ab01f2364407e80fb000e00bc01080270126027c0d5819f035236ac6c98d9f1c3649e41558daf1b36365c11f86611b464484b5883f70996369a330c047193a44346d68fab07e918268c18d9c84ab09542bdcd9f05ce367212ac0f91b2201a407d800701ce00b419d81a904aa15dc2bd87bb0cc2120425384a909461e8c6d18dab1b4a210c9c583a30622182421946618af61eec12a857701f236440d4833b2d7e365c03480fd01f6001c0168047193a19842ed86010bea368c6d682430fce366430286af0c9619946d58da509225ad23f3c1a901ce5c1a357c6050d2e1602330c57b0f7609542bb80f91b2206a419d96bf1b2e03f407d80e7005e00b433086af1b4a1f9c30297071b311abe01782552d0e368c2bb80f91b2201a400381a901f603f433087a3108615ec845833b005a0e8c43686050d5e36643a190a690db192c219483f889215742a247e78c961994abb8d988cc319846d584910f7f5a1c6d14661993a5a1c6d18661091636922bdc2550aee03e46c881a900d203f407d8007193a43dc2bd84850906368c6d286011bc515ee01780fb01fa09543c480f91b2206a403480072d7e365c2bb90f7004e00840238481018215ec6d587db067600b464e8da721e6366c11f87bf1b46122c6d286610bb640bc6cc86650c09198635486ad0cc21d4436e47bf993a1804b7c93248af7327424384911b4e368c0718601264a5be46cd45778042009c02380c301a2030424e8da684ab03e46c881a906765afc6cb80fb000e039c0108027005a011c6d78255018603440608da70932126c24b8da31b5636942f387450af613f46d48577113e20fc50688cd0c13192c3028d988aef03446d3849b1b56025c3dd886d02ae15dc0e7813d1b2515ee942972b0af509566d7825501f23644034800703525afc6cb86950f46210c82d886f005e1efc6d586090bce17846d18dad1bc65bfc6d297111b4d18263a28007141a192c30447bf8d2a00bc8a68da31b3a5afc6cb85e701f236440348007035240f481f90332d223a2a34ac493091e5bf212acdaf01f2011c12a87030c121a5424084950b0236aa34ac64b0bb636bc6c881a900d2001c82d886f0d2a1d146d5860d0d023b12306c0470b01182607c8d9103520cecb5f8d9701f600b43028d9903ea0c44306824e84ab36bc07c8d9103520cecb5f8d9700d203f407d800701ce00b464e86dd0b5a18146cc81f50622183412a86531b4a1efc30490f68f7f00bc0108027008e120424484930892369c6d1943d2271183607387e70c131eec0ac4605a672098a04dc6050c1a1b72003c6091b5e001c64e82d10f7e137404d47bf800e0a1c01682368f731a048d446098536367cb5e8006863704ac7d889028137180c3044007850e00bc00d8021004e011c6cb8299052e0a2c1488daf1b3e366c6cc8aaf1b4e026c93c80c11b26247416983210636001c77a8d95249e1aac354803b047636ac3a9858909ba176c0508095193a1b7430085f51b4636b420191b3265636942259308800f365c14b8d9f01360a646d780072dee36aa003cd970522366414c8daf0cca369432582971b3e24741908d91061e0a2c6cd80270136008493c8d930142039c017938b0f721efc81f88430866001c1d18da329fe0fdc818491d9b2e0a2c6cd8047004e0a1c04d82971b3e008493c8d9301822abc6d382911b320a646d780a1012a00bc0168c9d04c60afc8f982d10eaa5c2c34b8dab01fa5a1c6c796191b45026e0108d97155e369c1488d990516366c14b8d9f053236bc04a828701ce00b40238c9d095236ac04d971f123a0dc413182d11b260dcc1c086630b12569c17c8e151b1d5c7e14c8daf094636942548dab00422abc6d382911b320a5c6cf80e7061e0c846c8938b0f7e210cb88ce8f1b41026e14c8daf094636942538da3074612a46d582911b320a2c6cd82971b3e026c14380e7005a1a741318265061e0c846ca8d9103da4e2c3dc803b0ed92abe14c8daf008e1274557570b8ea6198c36e47578eae1b44334562783620b9c6cf5269835e06946c796e11b25427624380d121390cb601883f51bc65a1c1f88481094a36946d78dab00da5c2c6cb82031b32194c196841d1b52368493485850742589c468432d8406366414a81fb1b2a36ac0688dad049200ec1969199835e06c48cc570b894a36ac24081eb2e16528c6d64f91834a3e42a51c5e10532090c11487df10a62284a51570b87ee10746d48da124d216141d0803d11a24cac426823b1076365421781fd0ca63662b3ac68903d600c42ed85b10e0e08cc3088d97053208bc80b87832dfe59d46d356ff883644e2b6cc641204a36b2b4bc4890926123c6d38da31b4a01d445847dd8546030416084a9255d0d363a18d930342)) (q (ReplayFast.packedGroup 6 0x14c6cb82430bc6004cb7a83dc879f363c4d680cf1b3603446d3804707c622c46d18407012e024c6f083cf2e4a014c2f18d9688d35b246c943e3819a364cb708d8f019e366c14f8d9704860a8c6d785e1053a366481790170f061f6c7d780930252000c7c943cf808e030c0688da7135a033c6cd90511b5e22c40608da3092e09541d18da484eb1f8402382ab079e366432982751b4617fc9908d952496366c11b8029065a22c46d343cf8f561a24215929705ea1ee4b5c8d8e85ef1a0414242759042233212ac4072491040e0d2928281f712446d1841b0fb1026e0719050804f364c04d80271b3601546d1848b1b4a025c05080531b2e36740538481193a45f46ca82751c4611a4264409b81ce011c04d82a321e5039e0038029003200ac03a89ad1b4a36b42458da30bee106c993402780a6009a04dcd931b36026c2408047018222a46cb834d0902183204dc2ad004f22a46cb40078136368c0818d91000e124424596ab1b55001e0818d9101f6363c00380e70042009c02382551b5615dc1e783e31b5e1efc25480c105ee369c93291051b2623946cd42f785ee1dac6c942f78136368c3338d970806009c01083e31b5e09546d593971b361e1c4b285db01f6363c0038577079e0bdc3df90d9035a45046cf478787c636bc3338d9704aa36ac01080270ed6364c9cb91848ed70f3c1f18daf0f7e09546d582f70aee03ec6c7800701ce068409743e384aa36ac1e782f70aee040c6c8809b1b4603ec6c7802107c6366c8828da70ed622b46c9476b879e09546d583e31b3615dc07d8d8f0cce365c17b80070136368c2f3889e87c7026c6d186671b2e179c12a8dab079e0bdc2bb80fb1b1e001c0108027047e0f8c0d08d9321e25ac46d343cf8aee199c6cb809b1b4603ec6c78007079e1dac6d785e72e0a367c15082a71b36366411f902f0fbe20d49cf43cf8aee199c6cb809b1b4603ec6c780e70126033c6cd82a3053a04ac6d78d990f62179c1e7476b8aee03ec6c7800701ce0abc1548d9f1b3206b47f345778cce365c12a8dab0136368c2bb80cf05ee366c151829d1b5e36642f38f1727261ef22bbc09b1b4603ec6c786671b2e09546d581031b22039c01080270aee06840d68d931b3e1e1c29f8daf1b4a179c1d1876b21e2369c45388311f5e5c5c6ce476b815602fc409835f02c24efa2bbc2551b56040c6c8857701f61dac6c748a19ffa3c5a333c2551b56199c1528d99055a36bc0358007053e366c06780fb1b1e0aac6cf81ad0f46210c3dec1031b22026c6d1853f119a3692333c0fb1b1e09546d582f7000e039c3338773035a5c6a3c3c4a90eaa204a333c2551b56040c6c8857780da5aaa17bc021004e011c06180d10182126c6d3425584aa365c2bb82ab01f6363c0d7809b1b4614140818d91020203fc00380e7193a1e1c097806b00da36646d283212792199c17b86dc8f0f00b43c3457784aa365c0168577019e366c14f87878f0e176c11b45779b3e15dc04d8da301ce03ec6c78dbb0f5a09546cb81af0a0a040c6c880ff000e04bcb718d99054a1efc6d782ff0e0a1d144ee45778136368c07380fb1b1e36ec3d988350f5a09546cb81af0a0a001c2bb812f2dc65aa22bbc1031b22040464e80cf1b360a7c78d85db0f0d09563de8d9b0136368c2bb8daf0bce095407d8d8f035e141400380e70f0e44cc09742558136368c07d8d8f01ce0a746cc82551b75227eb828d9f1b3a0e0483545778f7a366c07d8d8f035e026c6d18505000e039c1518577025e1efe0818d91005a01ac0368d990f7e3692436c6651d491f9e2f3823f07c51ef606780fb1b1e06bc04d8da30a0a040c6c88007005a08fc1f185e71b5e1ef4035806d1b32369415487bf8cca05a413147bd81f6363c00381af013642ac6d143e3a37e360c1f147b7a28236aa3c3c09b1b4603ec6c780e70042009c02380c301a203046d3849b092e36ac8d78da48207054c07d82d109ba040a3b5c0e7000e1dca319c4991b4d03f601e90b92d55026e04d84a51b5603ec6c78481035e12646d380d101ce001c24f8da500da1dca04dc02f07da026c7d787890ed6365c07e8d9b019e05646d380cf1195056620d86331b5903f6016804701fa0a7c0ac476b81363ebc3c487b120020fdc003876b0f0e366c04b80fc8f0f0fdc0038661048636b420d88cb1b4d1986330805e8ed708fc9f88661800a089a04dc0fb1b1e19846cf876b013e06bc0d380fd1b5636446cd80ff0202026c6cb823f000e00bc0238c9d07ea176c300822d1b5e1f7c450939d0d25026e155809a8ed703ec6c7869581ce04a2330c0fb1b1e039c8ca4387924a42ea120c243230e1dba07ec0fb1b1e001c073802f04820a8c14f82a1053a36bc6cb8d9f1b3206b403580fd207a03446d383ed083636b42f08f1720021ec48ca4255a0163c5a120c0fb1b1e001c073802f0042009c0238c9d018222c406180df1b4e364c0d081290ee63ebc03480010f12364402e80ff02020fdc2098b8b1b59026e07d8d8f005a32740d781a71b56364429e80ff013608da0acd6971b5e182c11b40fda092449478b40fb805e05646d780fb0f7e09540ac8daf0546366c1568d97047e0abc6cf80cf000e3674b48813b00c61e1c6c940fb84aa05646d782ad1b2e0aa46cc81f50546366c1578d9f01f2364407e80fb000e32742ed85f51b5a) (q (ReplayFast.packedGroup 6 0x100c3f18daf0436365413296cb28a23e3c35284a3228d086e11d81ed00765b1c10d87d30f15028e00985db04aa365c1768da7008e489413f84a50146129c6d740a39b563694241806d01a20dcc14c96cb1b3e1d140d880a284ff015413f80c085db176c6d6804701f636bc2f38da3093222c420d827f80560fba12ac5db002636b414f9293252e09546d3917b066a0a0c34286432db2107c7f042558bb6004c6d692971b32011c12a8daf053e4c1c13f8da3216e1f8c6d54255853e4c1c05980530fba0b0419a96850d021a92009c9ad0026176c55782551b2e203494983111b2a00ec13f8da30bbe101c6d7805f094612a43c18da51b5620ac4818d9d0a0a5b4213fc29f107218ca12ac013135a011c2f085e31b5e368c151827e845708ac01d97008027367412a8013016e4212009c0531b2e090c02880131b3e0a5c3c34255935a011c506825504862abc6cb8d9d21a60bb417582e50902004c6d0840f07c6468c6d143e39b42367c6d784a5093e12641f48dab0eba11dc70b8bba84ab28346d789ad008e09541f18d9684ab360c5068daf135a011c8698481113e368c7058da7092e126cb8e8da51b560e8c12a8831211601b4203829f233240ec06680131b260bd42bb906a9c17101c6d08661007a20d43c696c6913f001c24f83eb1b4a227c01a82331f51227e14f89ad008e22c46d38413113d360e4d680471b06365c406829f252636541888e0b1b4622c441c8da69c2b3fbc11b4e0b880e00ec24091b300be36943c184a1105636acb9296c09b0728346d789ad008e0f8e6c190dd018236641f1902f202e1e0cb8480629b070a6424083111716368ca5181f51b3209940f68d949717101c3b443118622004a506c9ad008e0a8c50680c0955f090c1248d9725263652506c047135a026c6d384a31b4a129c6d190c3106a1e3420980d12da601724b2c3831b2524768688d9e91ab3de46cd43ff851e40f2006c48503420ffc28088d5001a5a0246ac3ff11a923960b58d9091ab0684280902a8cc312141fc911e879f368c6cb828b01a21204b588daf094612a46d28dab00da100c1e7905b10f240043c18660879f06940d78d931b1e0f3c48188350f1a018a465c2b11b5e12a46d580d1090207ec1018d951b320a24b6790da915b366c06784a7093e36bc6d2823703f6080c6ca8d99048e498a41cd2931b2a00ec41c849f1b4a08146d684130492227e85c8da0840b0cb410248399072011c98347d9894a0fd43ec8da908220344018839d074e36846d28483252e566c6cc96311b5d1f6625287d9229236841fa8de3083a00f40158da51b5a20346cd824b21712036023883921a50d2e1a58d9c8fb30fdc20988ad1b590d2e1a58d9b053e0a4c03588d5019a014c02382eb0f7a363c6d387d9204654fc92d8071220a22c4a5247d981c60a7c02384812d2e434c0738dae86970a4c03588d5019a011c158880f049636746d6970306965b4c02e87d91b410d2e1ba8783113e2034187834a8fb30fdc1fe87d91b4636ac456c5ff2291227e00380470f061e2440687d122322e54b768d90901f23546cd80cf008e5af46cf8375101e36741758d8f2daa4204822480f819e0c3c1a5880f207e5b5241cc0e3105f369c3efcd9d0f7b0bac1728d8f1072367a3dcc23f019e40fc03147879b1e06b4b4c41d5892636a414780cf080a07546cc806b0ed6365c11f91208ed736a420282e51b3e0bac6c78501035a5a020eac28f019e075494b87b88c1b169c2eb434d80760a3c067912100be365c3c180530fc20d322bccd9903465b8a1a6c047051e492c8908d99120a365a0eac4052242439a07dc78703aa366c6d6849d1b3a18341a68d97047e0a2c06785790bb617dc6d1876b1b5203ec3d8d6ad0ed103ee07d8dab004e1ef23b5cdad0bb61e1c0ea8d9b093a3674306834d1b2e08fc14580cf0ed6438c03145798f0e07546cd8dad093a3674306834d1b2e08fc0558d93019e1ab43a187b1231e36a4031878b0fe21f7c20d8da31b4241ec6cf91411b5603ec0d285870af11f7e18586468f630fdc3b586470e2a36a21a6c0ab0bf21ab4175834d1b1d1e1e24e8dad008e1e1c6d6849d0f623b923dfc5050f7b04fc6c747b19b5a07546cd87b1051618346c980cf093a011c287876b00c61e2c3f88da1007a1ef483d8d9f1c7603043df8071033e36423dfc49d008e0304b5980e720351ef6157882e8f63127402387b08f7308fc6cb460d893a011c070860d0f6308fc3c3cd970ccf0ab42fc93068c1b1ec46d480e1019e127433387871b321e0c3f091371b2e0ab430647b181c21274b7d478780c61dae2068da08ccf038424e804700e60aa48e1910100aa04546c78da30ed636a4280806321d2199a3b5c41f267d199e4818da51eb6176c7ae460d808e014c2fc8905251a1aa46cc8d950c96492a0eacdad093a038c30684cb0bf2365c2ed83f71b4200f46ce93892306364c6cf80cd20620a5c3c181d5202e382c6ca460d8546038c6d6849d008e467c9838d971b3a4e249d491831b26367c0d182970d02132c1fb8da1019a00f402e81d51b2a0a0c11d90dd00a25a622bbcd9f06e642321e7c4fd2d99004e4d680cf1b3603446d3804707c622c46d180cd1b26363c00985011b52051c6ce40139b1e26b40678d9b01a2369c02383e31162368c2038097012602541e78dab21e6) (ReplayFast.packedGroup 6 0x36641568daf04aa17fc6d0922505da369212ac205002607546d38dad0496104c55b420581460ab46d7801303aa369c1528d9900d60aac6cf8287040a0fdc24480cf2da60952102c01301460a1c1528d9903aa369c035824b1b5a0c441028da2862317fc18887d91b5508166ce80a3054a36641558d9f03aa0f44211834b2e29075605182ad1b5e004c102834d049636b46ce841b083e368c6d48da120ea07521a6c287019e0fdc6d0803d26b6017a196c03b048a017c3c5831b8fe20ae213ad03f2d4d081600982051b5a092c6d0840f156d081610290e51b45081610280a3055a36bc1528d990556367c009834b1b2636740a381d484ab5b0c85d420581460ab46d78493054a366403582ab1b3e0a1c00980cf0bb6368401e839f07fa46c42ed8493019e36746d083fd20ea0f746d49033027e40f40d68d8e8147014c00980cf008e028c6d390271b4a01b412a8da3040a122c1d1824b048a03ec6ca8d9d1b5e4a3417282eb051e176c6cf8d8f035a40f481996ad07b909560518da700a6011c24c80c1005626b46d685ff083645fa102c0a31b4e014c0098047040a36ac24d8905018236644d680fb1b5e194c7cc83f7069a365494692bd124108160518da700260814203840501f636a46d78255034a06bc6c9813d1b1d0956147848b00da033c81e903304aa2324b604255851e033c8de87830bb6570a10dc44b085d0816245806d0146369c0298013019e08146d680fb1b5e0a3c10d903b2176176c01d928d1b29086e0d88d9f04ea50e2102c013008e26b4060849d1b5e177c14792691709028e02980130562011c0518dad135a092c20980c1040a22b46d184011b5e12a42518dab1b4a4664b6085050636240c00188350f1a0cb2102cdad0826004c12582051b460fa455b42058bb6104c00980cf080236bc2518da5218620d43c68f9c8147004c64e80a31b46121410285db0bf217f42f98daf051e086c12a82451b2a367494782e505d61a4c6cf82e11b1e1d1436e81ad1b561ddc29d8da484ab5b4c196421b8f0620ac3f542058146368c00982b1008e4a346ca803b048a0cb43c587f10fe608dc4659306814717fc10240139b36004c6d6821b04aa369c0518d97053e17fc41c40a384aa369c6cd821b00aa011c1ef80a30912120c6d78da5054601d406040a387de0f4c6cc829100d609546d380d11b36028c45043ef9b3a366c8ad8f9487bf0f4c6cc81f50522367412a8da701a2366c10d8481094a127c2538dab1b4a36bc1ef9627035e363a1efc06b20b61fa48a243d387a608ec46a43d384aa369c0688d9b0436015405180471b3a0f4c86e83df0902129424f84a71b2a36ac6d28daf03da01b49998299200211a485243d39b3a09546d380d11b36086c02a80a3002636b40238d9900d60a44817904920020fbc1e980c10902129482d8dab08d3589c98a8d8e87a7366403a891f07a636921f7cd9900d6034415182a11b5e367c7ca958087a717c42fb86711b5e194c4904381807a09fa12acd9b008e004c6d6821b093209546cb805521ba36640fa841b01f636bc0518f170fae40e48a2969c84ab0a7c2ff93068437028c0098da30aee095407d8daf0702132c6d0839f1b4200f41fb849307ba20d43c6821a8703368c6d083fd1b46004c12a8da1073e03ec6d7849301460f74819860907020b046cf8d93053a03342bc43819b46004c12a80fb1b5e124c6d68577014618246ce8d9f0996107c09d8da91b42363c280839f035a0f4a12ac5771b46028c0238da7070236943198d9900e643748698d9707de01446c782550eee0a5c2344255834206b412a46339b46028c6d383811b4a430c41990010c663c5c6cb46339b46028c6d383811b4a430c416883b0aee004c6d680470cce23346d743819b46369c24280d10aee011c03a90d31b2e0e041f78d99058243bc6ce82a11b5e367c7ca96e32092412a1f7c047269e43721c0c577008e01d48698d971b46121406880a307de36bc15180c100460e046cc866511a6098c3a18357225a367a1c0c48501a236741c08d9f1f2a5b8c8248f1687df121420180d101460a641f7823b1b2a36741c583811b26367c0d182651b3253f4b7190331d1515de05f910688d35b2c6cf43ef81a25aba196c4032d8d09fe20590b884ab25946cf40a384aa365c05190ef1b5e179c6d1827f065a369c1f1c49909950cb605193d5002636b405190ef1b5e09546cb85e71b46176c13f92251b4a36646d082ed8ca612b4247803d0816385c95985b90c8509fe12a8d97002636b405190ef1b5e0a6420d8da71b4209fc023805521ba36642ed8de31b4e12240688da51c2e0e84329842f211e20f213fc4a5093e36ac6d2806d0621086e8188468814709546cb85db0026011c15e82ed1b4e028c10d8da300aa09fc6cc806b05220c446d584a525820302188cda124d2427213fc055000e011c13290dd009e0f941968fa88437028c1fb801304aa365c15e82ed1b4e03442ed8dad0bce12143f18daf1b56086cb6c827f1b323d6c1328da51b2a08ec01d805f0f0620ac48184fd0a6236a213fcdab01a201ac14881f52d96367ca2881b10d4a416c32590b28437369c24283d107ee03442dc821b1b2a09946d084231b320e7c03596cb1b3e49fc8198d9d0f7e0f6a051c01304aa365c15e82ed1b4e176c6d686470c8616e40518da30bce)))) (q (q (ReplayFast.packedGroup 6 0x363c00280a1013a030c14d95bd1b5e016c3c180112059001e0058d8f0026000c06180351b2a00ec00282971b3e0a2c6cd82911b32009c003826720fe364499b927c806b00141458d9b05225bc2013c005004e365c145829104762ce2013c0050006029402396bd1b3e5c6441740138006037c004cd9b000a0a346cf828b0025001600280091b46027c0058d8f0006030c05680271b2e00d424484831b5e36941d39009048644d46d640358016363c0018da724ca038c6c988a91b35009e00180271b2a00d46d3926501c6364c6cd8245101d00d60048da3090e12246d58daf0c161f62013c003015600246d181fb001608dc3058daf09125ca4932814a8013002c6c78003090a124c2488da724ca36bc0138daa800b00240028013ad7a365a002c01301320014001800b1b1e06846c99265035e36ac0d38d91002600d407e8da0806b000c0058d8f0342364c0e09264800b00d46cd80130016363c00180c3015a21e481e901b1eb21e0c824800500c608a41fb83d50bb60fcc6d140998016363c00180c30132402201ac0130016363c00180c301be364c0d090088027002c6c78003018608fc6cd80e301be369c6c981a1002500266cf80351b2e368405180090002002c6c781ad0006030c0728d9b01c6369c205904500b9039605180691b2201b46d2806b1b3200240058d8f035a002c6c7902d193a1e0c8d58dad252e36742f9870705c2525a051c00b1b1e06b400180c310f240f43e687ad0fbe002c6c781ad0006030c00380471b4e49940718d931b3640641ba90ad1b225bbc5ca40358016363c6cf81ad0006030c9c8823f1b36038c6d38013a03e000c0718da70016363c0618009036604a2005d6d7006a366c0098da3000e011c5548003018602b4111823f0516028c2f382051b5e369c072840303c604ec03187b90f06405cb7582270b02002c3aa8705207a367c92b81a911c9028e01a8d9b051608fc0098da31552000c06196930ed100d62bd800301be364c0718da70026368c55480c303465afc6cb80350bb6179c6d78da12dd246846d2903f1eb6452a01ac00301861e72009d6df1552000c06180ad193a004c6d3926501c6364c0a88d9b05d60b9c17782e31b2e367ca9e823f0516068c2ed8e38802736a45548003018602b464e8411006a36bc0098d9b01be364c0a887bd05ce0bbc1718d971b3e54f414b81a30bb617dc1208dac806b00d40098d9a806b36a420880070006030c05680a7014a327406f815105de0b8cb79953d07561e0cb3a8033006a0172009c4ad00060ac4b7080e48007039c6d380031b46004c0518d97051608fc07d8783202e089c11680050bb6378c6d2827f1b4103ee0738da70026028c6cb823f1b4200f420596c681cf039c0018da300aa004c0518d970516033c023849902b203ec4d680c10552366403581d504ea40f20eac1590006368c02a8499008e03ec4d680c1055e0aa46cc80130146365c11f825507ee3fec802969a82b307540018da305da05646d28daf0006368c24c804700aa075415d825524be366432980a31b2e039c009823f205e1f5c41d84c7089610c215dc1591b4a01b415d80031b460754176c5db1bdd0aee07380130146365c145823f019e1dba12acd9f0362068c6d591171b2507560ac8da500da36bc0018da30932039c00980a31b2e0a2c11f80cf008e0fdc20d87b90f7636b43f7889d0bc2443415d8693068a367a0acc0031b46378c05180131b5e05646cf80e71b2e0a2c11f80cf0bb607541fb91872d461eea0eac0032d7505660018da3074e126407380130146365c11f8047221a5bfc6d640e78006368c02a80130146365c145823f019e011c2408aa90f0e367c92f8d9903aa369c07381591b5e123c6d08da5007a489402d841b0f0636b480b85e1205d07560ea8dab0026028c6cb828b019e08fc55487871b3e000c6d180550912120c6d78da500ea386a0acc0470006368c02a80e71b5e123c6d284810026028c6cb828b019e08fc55487871b3e497c6cc85db205e3e8c80b878302b1039e0ea8dab0026028c6cb828b019e08fc55487871b3e000c6d1805501ce386a0eac0130146365c14580cf047e2aa43c38d9f0006368c02a8047090e12542468da71b5e369415790268007075404f8aa9000507560518d9703aa369c1028013047e0a2c06787b0840b179c2f180fb1b5d000e0ea8da70026028c6cb828b047e033c0238d8f1b3a08142ed82551b5e03ec24e8407171612446d5802705da247411f916f0fb6405c7d78783261e000c9f842ed8a02051c6d442558026028c6cb8d8f03aa369c145823f019e448424987e707ee14147cc8daa840b004c0518d97051608fc06782051b5e179c24989f50edd08160ea8da70026028c6cb828b047e033c07d85e3080e2e146d28f5b1b325b6c81741d587a2004c0518d97051608fc06780472d620f3c20184851b5e1da42ed81d51b3201cc15480c100a2363c10288e1213108160d68d9f035e1eda0eac0a31b2e07d420180130146365c145823f019e5b72051c013019e028c14382ad054a0aac6d78d991b3e01ac0ea8da7091209546d18403065a365494782050bb61a4c34887450ca636ac6d29695206e3682102c013019e028c14382ad1b5e0a946cc81d51b4e09546d184011b5a0814244806b1b3a0c0c3b54255840a07546d380a3054a) (q (ReplayFast.packedGroup 6 0x13fc98b41038906035408190f4863f06f418f8ea28d5f033c12586aea16702a405e84caa15b16cc2da8a0ca1574aec38550a78dda457a852c32f0649425e84b85570aaa2952805c645201542762449400a137124c8d150998eb24e5c3ad508b87fa422a847c06b051240f2846c0e3099522864508c98a117454c01e95d2a10b399486f8902a1034f2c2a991fea0ff083c82b50759fe21b5ca77489b82a6226a833c6e3296940a6ae4917a9fd73fac7ed477b851a0104814877aa0cb1b849d150618d724d4a82dc75b10ee159cafd48838d2e46a2314c6290cf2220a828c6f30c4a1c32826c639273141161a09044a097310433b8bf4a09316940d4489b91360de2823c595035141161bc906720bd40ee33b8b16a06f2de433b8b5aa05b00bc00f8124a0572d6c33c8b70a037005c010901aa0471a6c8d4501f840a0aac5e0501b824a0532805c00b1ea54026062913ea0030fdc02f4ffd96ae154c5194ffb8aa2156453d4ff583a256c23f9c6d90fe53fbe2ab810f254530366068a571b262fe27f3cfdd16c528e651c8b449fbb28ec0878afc947328e40878b609f6f19d45d74293852e0a4c75e4fb198ee4f045464fad841e228a7cec16f2b613e565408b3d186e52146424f9382a6481236ac6d50d9e1b6cb5b4f8388a64a82712ce250a913dfe37a8bca9ef314b47d183ed094a388a506c119024200ca063c19f018d233607088cc90671bdc41945138a2628327aec28b24a9245e0cf89168af700f42bd4aab838a2aaa7adc4912e49003606a800c9eb31be4a504f1b8876598a723c3311c8d3bd631594829dcb01ac9b74edd819e3e7274cc4892a95366e0168d9a9d170cdc9fd4e6b8aae47820bcc55302f1399e11f92809ccb122c9ac4e3d889a5c3a4bdc52d12f52e563658b94913b038c44e42bb86160aea71dc60b2e1938e603790d69c6b031471e4e33806e426a4bec49712f9234e25188d2921b13f448648fb82de23ea630c70918c1388e2ad91ea9c3f019c70f4e17a78e192261ac6e51869382e19995de9b5f0b44ad34dad866a57da6d5c6752a752f563738bd49b531b848ea4da78dca51da6d2c67525a1368e37a949e9b43155c7194d9f8aae488a6cec6f31c69366e00d95ac9b33158ca2e4d978aba56ba630c6f118c12fae2af8bea9b2b0b3ca6d4d938aae521a040c08127d53646334866f094e47726c7c04d1fb9031e06396709b07123422685891d1e55544684c9d8e5e11d25ecc1ad20b503260648ff8870b06f492f437f86fe0e143a04bc18da63fd23d0c1b10f411e5674c879497774da479b4b958da21b641e94b8b8246046c76d4b858aa20f1428f921891071b8443e91d111061ad497b4b3991021b842a892f70cf21aec44b4abd8ad648da55ac52f2a811d9e3438f828b43165c2d087668f0f1d843c34ab380b6175a3d4d0611c1d134e0fe8ea48227134437a851f0a9e1c3ca6688b5116622f442b886110ee59fc9b1850909a6163402281a1022603543d491129563474438586bb26092abe31d92e095530c2c4654a0d8a9e501230fc3370c3d25ee09084f692cb4a5c192420d84660832490c8810b2a170a48fc1052a8d24762d294ee920b1554a9948e58dc24f7a470c68723d123563759364919b127401a4397ac120e5a465c63b29e9232631b92de915b043cb1248a1991a1a2c649489f8aba1a0c21d847c913b1274265483984723eda419c59d0d1617aa417c6e30dca2f02407c66f0cd20aa615486ac901b01ac82647f385fe0c041558e148fdf159c43847eb8dca47da3c3c7870eb51fa637090648fcf0d5c3c395088c1b19f430647e3842e1f6a3efc48509711f7628893ee8fb71b9c44c872b110a1ffcb1685c48fb3165435a92cb0cd51f5e95d91f48fa7146470747bf8a22039a3dec3410e951eee2a894d48f73107c26147b782c60dc20ebc1a103ad1ec626a843f1dba13e23cec5a7013e1a0c306826d25d9187630e86f320811e1e3b0839507264e5c3ac476f8df64a442f646938d261da455e476b87560fb23b4cab30d260ef455a469395622aca333c55727a118ce2ae847e8c3f0c1c94f46098e061d6a04bc82d0f0a0f6c04b805c8bfb09148cb43cd849216fc030936d079915ee20688e7208e40c22bcc0eb0f4d15de246842c898f02f49444469832e01240ca442f809a012c0cc440190fa1aec2e143ffa1f256cc19243ef8d02514a1efc04901210f4e1d583f08017002c1e986290c4631f21e9c61f19090f3e33f938284ab085c12a82dc869b147c8e8434b8b6a027a196c32d048a08ec735432d9cce08fc7324311a3de1752181c68104be0cc414142ef91021fdc97f85c485db085c162904085c719d44bd42bb8a621c0438e427f878a39ba13ac6bb1efd099e19c819484ab4afc2e3424180ea1284939422d8e5e1cf41c94229865e0e52102c6d30db60bfa0ead59b0cd5070625280a283670b3407241a98d0a175a0acc50f265d039619980e481fb19f48b340fb8a2a039e26883c50aaa13a2072d1fb2ac63aa4a8f40a3838a1602050c68104be19ba04fc43f22d102765cb955081331a1c966405b8db21b4417e4047890e06c443c4035855e49da013c0d307fd004e39895d8802303548bb400b97b249bc5f340098d4a1ab4251866e800f10e4002c67f2351000e00480071b2e5c6c00180e31b4e001c6cb80270016) (ReplayFast.packedGroup 6 0x2f2a07dc0fb17cd26863438fb2872f005c047923f26fa55fc495819881f72f0c07d87611342159c2be857f17a6508c5e5854f0dea0d746f08017131e51540e38335072d03ee5e180fb1342159c5e584d10dea37845e9854f284622e438591d128aa19cc86b8339011e47b24d0cf7f1bc22f0c5a98bdb01f62f4c2a7942311724744339867517c610fc9008883099e26845f049b586ee09344d9c2b125cd03ee5e18bdb105e22e45dc8be71302155443e885901f62f2a35bc68728a502e62aa83c501721ad435b88871cdd098e1318ea5054e1d624c8c3370aca26424d5c67f11052696343808f0505268658786f3058a41042e08d9c93170cd41cd49878b5a1a5c33849818cf22f6a4bfc25f299e02824bbd30d09f122e638f88b917d125ae4b5832113f125ae33f843f013e19b42d6914092cf48049c086d712cd24d62548580917322e449a8bd32a6a2f0a4acc333269922e649a8bc312b2552445c49678aba10fc04f8e9b0a8d256639386bf0d7a2924587810f256d255600b9107130e00ca4a6c333242124d626a855b126a13e24a3c169075d24d649a893f8a5e48aa49dc017204124d600b92b1020a24d485688b909aa1bb438282cd0db924d639387210e4a2d145f28bd1179214649f249238aba10fc33f92010a8e3e1c26e816a92330d7473c49078d021d0245cc72316a50eb67ef859281ef096c2b2808f01ee0eb48cd40f7802e0ccc7058033064203da40dc01726e647ec12d91068fab16b434b866b0e5e4c020fbc0df27a902de07190d2814f0e7c1e4405589a21faa029cf391da2179c7aa4051839e1dca01fc6810cd5005e00b88b903ed008e19993a680431a148c440179246008c00b8021007e088402a830b016e029c02982c10c823a7201fc03f00420c2c501805513e6248c82888b50fee251c028820f126901464c589230faa251c82888bf103e22d43fb80b7014e0b0440d81a912ee014c02886d9060a0cec1bc81c70296041412282dc90371a144a380b70046143c29689b903ee18344ed934b04c6241c19c827c8fab25dc3ea89471246414445a87f70de6186c029805112321df416b833b041e0c1434286d90bad1f56491805300a2206c49d830506761f54107893e8fab25dc010830b13161f544df944900a64aa48608e9d13422804158855528d524fe010830b13161f5440d89bf00aa27dc4a694491bf616542d38a0113ae1c8437d84d103ee4d2c4da896a92771b646fd481b80a6014440d833b060a0b0c36c89470baa083c16b87ff117e41444c587d500aa02dc05380531366273c37a85150e1e22d43fb82d70582083c74e481b928e015440d824513e6414445a87f7126b415c4b3934b03ed206e4bb805506ee206c45b905113e501564c5870700aa18e49a14055804224ec383830b00aa014c4918a03128e24d44fd91370b5a3dec504493b9246262c19d96130c72014c02894eb059a008418589e91406251c4b389351dea27ec89b8a08926b27a49ee8a029233014c02882c30d724282479c5190f511f5602a852d084d1dfe19c808f0d0e0a120a6c09300b904568039316817319e45c240b58a2a27442ab9132804b19e42cb8fa6804300844bb8115004a269437a89ab00a202d40a48105127607dc962934b12b102d60e3893b135600fc3bf4025931602d405380510a5a371c0a7811f03d100860128021129a277c01080510a9e147c0a681c7029224fc08280b8829b014402982fb0676147c010897723ce24fa010c97700a20084082803f029a052428781c7022a1dfe029805105f60c0419d82c306f21fe4985881b041e4b3c45b8e0f123104560128a028043008408889de804300944c5811509be0fdc028802113ae053c0a6901b2d1605b44f289ca822b143c08a941b0a9e277a08ac9d713be07dc2f2934b12d502e6707877f2cfd009602980511782587ca5f95a31f3614c402880531782587ca5f95a3022a1d7c7cd86e90172029c012893512aa14bc4ef87d5130225fc2f2856711e6524cabe855f06723e2487784490e8219f4029801700460884ad5513780aa014c89ac5ad0d2e509a2d0c3cf0dae48022cfc59f0b4144ce28a936283cf079cab9512d859a481a3f3c32f06ae545c3f346d5854e1b52808cb5309622d6a71bd29724ad369e34185611c6d1c5e6d382d90d7e1b14a08452b8c7a14ac38b872f0e6248b255ac70115693efe2b184fa9eb71b44369852b1f7d37962d581fb0ba536c66d88de49b7f01c49f04db19b7e05d40b78db09bc33784aae8bdb0c5e2b826f0cbe720222ba26dec501025931b60d785051bc23d6a62dc06700da36f2081c589020530e66368c5b187248d464451258a2a312288fc33106493736035806700da373288ccb9709f1444e1cf9035892640d227bca0d09ed3e4606a8f90a21b1b74883c4dd09b600ca880c5150a3e2b4a1f0ca890cee294a096c49307c204b225dc489097543e68bd80bf211943d605084a323ad43ce0258220a1d31544a6350e7ac0a30da5c1c71f0e462e0a872cba318ee31942888c46a1bf31ac62c856b190d436e33c91d2a1b331e464c8b491b26312286bcb89149207445e950d18e9e1602318c6810b6a0974335412b8c6204aa861c33104be42ba709c6e70aae043c70950bba81a31d27fdcffb14a6154c60448e38946238a85cc073266142de1fb84b89d47))) (q (ReplayFast.packedGroup 6 0x56d400e802d06211cf64a2861b255243042ea85d90db21cf26f2cc4f252e379417082e523aa4a4c946862f189e083c8fd911f25ce488c8f8d1f1159947ee9218625187a153c63951d5989e251430d91d48e7b1cf43398c4f15a64a5c1928c6123f5379662789450c3647540fd8237015602fc6f284c8a4872b742a78acca44718945bb8b430fae323a6f2c61b128a1a0c627952d043e37928f8cadd152a521c50e51d5a55217542d582370c5f02ac05f84c88c47188c55b862517c1188e317862315c9440688091d495332f549d88a989bf716946fd51afa9e22512627c9450b4a186c6fd4c2f8036490c30d95ed0dd626b42e886d70da246ba0ead29703a930164d6861b1cf21742569cad32446153c2a8862515712b4e61791f10aaa18946024ac595a62b1428c8c2e95a7147c28a8c4f0c4a2b4a92fc23700b5496e11b959b25d125963998964985f30bc3128ac6958b309c3128ac496cb1c8c5b24de5935a186c6f281311cf1296ea338a5aa4ab0744acb524fa9020a02924c61b2bda26b42e886d70b5613da6f2c6d91bc9490e30d85d89bcb1b441808de505fd48b62b595fa9bcb3794ada5225815a02f40f448cd919a052a911c54f0aa22fc2278d5fb09e23f5a8cbd197004523b633c88ec97df15645f74b6f8e462dba90cc337296548461028e14985b15546165205826a0bea8ffc1df072947ee5be94d697a3537c5e851f989aa156c8fbce2501e615228fac6d70a8547ce39f8e24a3e3153c2aa8abaa3df02a4a6c51eb8dda135436e51e78dda20bc74d51e1ac2a235a8eec5430e6e1b728ebc08d08ed47565628519158d30366068b18a3870db406051bf86c60d9406051bb8ac213cc2b084fb89ae283427d51b38b0206fc2a451b184fa43cc14051af9b1e13e2309c3e90c2546862158e22813b047c04e5199838a0302848d0910e91465ea4e9354a32b4abc2549172928b1c246f09195128a18ac56e91972c422b328cbc7091b2648f28cac9450c562b7450e919515b1044e2b58112a32b25143849195247924661838918a32b146437a870f116a215c31591952a062b328cac5190a9e4d8c2de85bf17a908a61a88228a2ef155c8fc50f185a257ba837d057248641ca4a2cc6b167a2b848379177135a316437a8519128a1f4c5b888b5058a4b143fb82d7020a083c12390f1174e0ce44a28b710e460794856923f190e303c4c991832bce0cec3448f110c3e2614a568269002543c619c87d3117e207c4598f7516e21c8c28c86f50f7a420c1bb90a1190e071c19d8c0f2bce19cc788888321e214d429f8194928b0b34199816329f22514643833b13251a8e35186a1018142b61ae90aca31f046c00b51878aa2153c5f7517798d61c246f0962122ed2dbe3908b6ea30b04c401951838ad6146470e517f8ad623ca8becbb50db945deb2e8a81186e521c59e5167986e45dc8b38c6aa2ef59742ab8a76a2cf1c2428f8f94a2bf0cc4b07515b97c616648acd103156d0e5e2b28396a297111c3345145867245060478565032d16ee2dd8fa4a27f207c850469b8d321a6c06051378d324c7c24f91a8a2670a0410090f2a2330b340df9338a21b154c3f440fb81f6442e4c7910786ba0cd485650d7820a5402856c705060e1e1a4e7cf090eb121fe43f888b2a851ea62a98bd281f703ec85c8be717b642b407d8a4921ae2f4c5e585530a3222e49d687a9137e273c882c56727291a9e34b86a707da51327cbc0ab1f2d43c638186970eb943be0ad8dc69ba743bc6e98453089a373a6e9cf2908ba374a877cdd51e82115c79550dd841e434e08290a0a1731d7c55a409da3e202724d5c43f13553efe08f8fbea15b03ec26a955301f5428691f94b90efd269619c89a4a133442c13e5027837a547200bc0172231408600b90b89b7f005c6df501b802e4432803c017220d1f9e00b87e689ef005c27b4d8f802e363a7efc0172131283600b8a0c9b23005c6c84b8b802e2e2a466c01711990e1600b83848f0f005c3c34311802e0c42120c01704813b6e00b8eda9f4f005c813409b802e026a01ac0170069027600b809c9f03005cb304f7b802e546274dc0172b5139e600b91ee9cdf005c7c04e1b802e4562705c01725a5308e00b8c229b8f005cb044d9d802e57f2495c0171255366600b939697cb005c7054bc9802e50d21aac01706a92ed600b959e972f005ca1e42d3802e0b4a5c2c0171b31291e00b92f49413005c86e4a03802e49d2500c01724bd27ee00b926a93ef005c93c49f3802e46ea4f4c01721e1275e00b8e1a9397005c88240c1802e0302019c017006520be00b8b968f7f054c84040fb978603ec41787bf13962f6c5248bd3161e275c4df89d1866227424ebc10f117222bc42e923917951efe4eb875f0dd203ec41788b90ece2ed45ed89cf0f7e2ee24f2c7e3156d277e49d91d693af275c5f38a4917a6364c58749d7979603ec5ed833313be275c4e889be93bf153c5e949d7977a2f9c37a88b928e22c3a4e8c25f29ed273e33c8bb8937f19d45f14981821e179207dcbc31302157407d86b7130220bc4df89cb17b62f4c86b8b891492157445c8687161e043c5e584d10a2248e46d091f710be12b433a87cb17c605f421f807708f5272e2ab854f148d26fe4c080fb13731d7c3748f88930320bc45c8bdb17862ee44c085550f7f2f4c43e88590f7e) (q (ReplayFast.packedGroup 6 0x10d621a83b09ec309ec14286812d6d0dae0378075014a02cc1b54ea79ec210547534f619d4e10342088f60a64b19d45704f7395ba12c455f4ea79d4e102c2078f72a63f129ca1753159f4649c490152d79fe259f441745e3a5ae2f8a2f0c56108f9177e2ef85e10bc63cfa2efcecb0bbe3b5a987cecb08063b3a7b1c0090cd53d7e7d185f724053b0e335866d00ea24ea753cf6308263d7a750cea1047608fc7534ea19d8609147504ddf8a0a377a986c5fb0ed54c1e22e92a0a59b0bcc0a44f13807200dc00141db819a076a75ac50f081a101478982451d693776966841308163cc25ddcddd17754c167a78f410ca63baa853c683214d4bfe36c83b0a5ef45249389492a5eb18dc97052d7a81e2fa2969c4b118394b4615186a8a59b3d342078f2aa3fb157c46a4655912647f432a52cb859a3c6c5da4edba4a63b6c74d52c58efe269414e96b6a5831bd428c91d09f3b57447ce8fda973b19e447244cd8a46565c2668b9ca57f59f470894ef0232048473c500da01a584295ec70d080322d445b888108014a9e039806f254d4aee36084eca56f157c0b183aea5673844b27900d843e005a724c4d11c9112ce259900ca55f01cc0378282a4d31664934939aa54715443f451c19876145462e4823a43619548e0829510454a46722851b17713e4eafd8f9327954a3e579854f15ed4a266f18422a50b1c843709468a5071a0c9c792a8a5030ce404791eca4ff1a0c6cb527d93c2471c48452798efe07dc4d25277883e192208dc123023639e293ac553275d49ce39093aea4df09344d2526b9456225a934c20f0b8523a606288e8a2330d9488c52658dce586a40dd2d7103502e628f80b883cf0cd40f344bb81ae12ea773c0c51dcd09d6359827483b303540ec494d8abe25324bfc33112fd3d6e31e8f5a9e37157478d4d9b805e366a5efc0fb17bd498e2d4952c98b701a462d46d5863a1b5292dc4d7270d47b62a794409c93153c8f64839851620e271fc7211c911006371840086f7154c1bd43cd80760f32315c0cf1c7d0bb631582ec869b153c1a6509d851e42727c0c06f1f0123a602188e88bfb00ec2fe42e38e420b8a3b4c44b0ed109d639282748f6315743d8524f81a65b92008c1a5002108ae11d822aa243104cb234fa58d02594a15bc0cf056d3dee14c912083b306940ec496daa2e25b26d5c7231f49308e340936a94b715546d54a59acda3dea4fdd5171845170e4d295612afd166e1da859b0b8520fe52d851f14b1174e34185d28ef320fc23a40c980ce0322270c6e10b323df4270877886d7132c23b436986d60da44fd4a79a9da29e42ac8c06a31f1d9499a4c2f935a186c2b195ed185e463c01952498e5e1ccc13e473d8e7a2baa917c9fd243627aa911d3b9168947ee9b18a70a3ab147c63a8677181146e60828e4a945346e45148555144d46e62ab8559162146be8d78a610aaa29428d7c5570ab22fca8d0c10f2cfd461e28c8b2ea1d343a45318553186143a62a7855714f5430659b851f164539165fe867718c537ee0a880f1029d370e41789da9b83059c6d985470db63aa26d9c1670a9136866e18db31b8239125f2c7230e422a82527ca4f17c930b6a4794369807461c6168c0297df51b42134be597de297258ed525163a155458a4a3f947e155c2aa8a3c942743a455d85531425293e2ab8555149d1e8624a87a094f353b453c4b4397ca155c5a14c4fa49e09f2602c557021e4ad25eac70917792e1e5dc855914912a662b391a092c31a1c85347498de21d224a2c7230e422de20b2d00702ca46e2311c02d2c42251430d8dfb0c45244e19c88d486234a5c18846259fce0b72123c08708f500b66d0802d12260d7419d8247041e251430d8ba30d0a313ca8d922323f630145c38bd5038e189408b923f01fa2582312d51b1532189462f8c3d22ee2a1a81dcacd0c4a30f26d0d03b048d244e1238c4f2a3640ec311820f005a1c144a286eb0c362b148fd868524da571c60290c124462f54098922f05fe0c1405f8913252e4a4c92d896125ce109454c84ad0c4a317c6398c3d1b422a1a860c9ad220d40ee10f89449b5340ec5a24b1b8dea2c6a56bc04b009a066a569cbc90335091e01689450c3643048d7951b2552475419d835d244625845628ad317aa36a440f8377048e2b345738721295e30d456b51d5a35e188c4a2802d0c36430438285d90e5e273c3ac82ad23a948be9468304a4472ab43128bac92c347c43128960a3e3322c33b8c14a3bf041400b51c9859a491a7bbcf77239230c27bbc54f23bd38c6a4685671c6137960829354806b00d41824be59572156450a4b438aaa284a39ec625191d00b66278623128a00b4287861b0e7a447254cd1fb23e100b66278623128a00b429686852491276e29684f2805b251430d80fd24c6083c6278945135a186c016862518e6323c5a18c3d0de2276c3879223150e22cc7ba926d043e1cf45f2922f18bd00b6627802d06763dda016c9450c36313c311802d1bca1744931820f23f619cc54c5263928a186c62792a9218247ec931833b1eee18946458c15191e52a45a14f7795d643547bb5263928a186c6278623005a47562ea8de58db21b442d495b9223900b6627802d03f608dc05f8de50c46186c2128c4f128a0fd439ec02f003e1a146024311846e0a7c13e402d928a186c62789ad0e7a) (ReplayFast.packedGroup 6 0x4624aed86791d160cd413e828504b20974044882f047a1a24469959527d108f6a08882f0dda1c24549823d0bb616b48f3870723522cd436e844305c20bc406081df072108f694b8641060e08f259acb350e0e16b430c861123523e8c20e8b849ff72c5c5158b9c9fe72cdc05c8b229e1f08b459e4f0984ea4dbc3f44cef878a2c8a630d65f1451314647293dd14551eee29187ba949b01c403a8546930f0cdc9a6422da09208b2489c33923f913c67b98ab6845b13c411681a90b561b6436b860d0e0a2934628422d98c213c419c8685045a1c243b2898713fe244c0d485ab0da21b6436b860d06721a145268e7902623c3c18281872b7e0a0a630c4f103521b5cb3982cd149a43f473c4c518dd6366c2af95f327512a6619d82b119dd293604495d693ff4f5418844f198c2188c278860d13fe3fec53c8945275d27fe54c8705149a52ec16684d523d6541c2d48db089e318345268c510c1a188c38888bd10ee19cc54c8705149a08b42eb86d70b5616a44ff899f09e2283478449ff8e5219dc1f08c75175e27fc0e884f724f6164a278c8bf103e22f443b83e1171e13c46044c51845a19cc7f98c5095332a64630c50f24562932628d2910cee391428d8be29533183452686230e2222d454c8c6118a208b43398ff38bae261c36b85ab0b5213da630ca4d045a18343118711117a21dc6308ff31ff71c849f54ff3968a29e471bd1b927c9318633b9405175e39141f0922d18e931467fd93d89533314460f8c51149a18343118711116a224c4598f7518c2305c60a874715325232630cc510c1a47c460b859d0d1639146d18bb898a318343118711116a1b846288c952cca2a3a628cc610c1a1c2431187111176223462893b10ab22a245c38a7127ee2a1a628c67328952f466288bd09b6328347254c3596b62c5c7ce8a5296c31604051958a94db1c1419883671c6e53da526c623149a18345f6904b14da1c846204b2d8e461c845b04a4d8c4618345d18a4d165a36c47f9872118693fce5a29401151136c69398b45280229ba613c4d124c92cb63948db094db1fa437a86f3165a29b49fd8c26930b02fc7f9422da86a3f0411645d98ec2509a116c22d0c1a26141a891250d0a0c1c2ec85d718661b442d590f11b5a01bca055125930a0d443069194930b1a14183822d285e2612116d4351f8250d4b10822d06ba31845f6860d06a2188c8928bed23a146563428335276e09f23f9c6d70fe53c263989610845b50d4b108ba3286a18348ea8fc1232a45cc3828761060e3c24968822ca3ab50d47e08bed0c1a188c37091d516fa318438588b51b62225a8eac30724824a5c02d81a8a24b47544729124a3ab475482551d196fa47446d8d04b1b5236c408783e0a76f06a42d595bea433143c9154dc58ac648626d8d04b276e36a26d0cdb11b8a54446d054358e125082a17c5d70bb230cc02d54278e0a273a752d3c91d4a1862559c3ed0c310836167820c845b08b41568ab2a8470d44adf404f809e00caa10c685289508c61188f628f0f0d743828786a8231544472527ba4f631d2a07cadd0aa22afa08dc5630352046cb08540b8d0a16ac73c80891b59501633b8c94a803043c9dbd2f9276e1c2a9fdc10f20c949d628f9274a7df37cc57953eb9ff64eba7e0c6391f8113de29684f6a7b31b8444b93d920fb1c8460d4b0d8952480a585cb0d0a462c2a594d07d20112c36594851b16194f860df80c0a7bf30f461483d517854f5694b823121314f463b28740a78f4a5ca974ffd8ab2284251aca351ff94f168bd854101314f063918b62a77f2e5c23f53b9a64a2b9a9d4ce7920354e9e05280b1058259ea3eac5ad0faa1b724c3c07300de029405896688fab1f5429d8986a747595434f51c386de470a9cfc62f22f5184e3508612a4cf378c933487f90fe4e6a933d6870cd930461d192671cc91a7e34f869d0181253e608894ea7274e4c57042638412098a1afc76106be581a9cecc150cf231f229ac5351f653d7e31c8f5e94b713442888a5a8e9f10fc2ae89f90a8e1b5c3a783cea73319e45fa4025878a00929cbc67916b54e4e33c8abe94e729f4532851114e514d629a942ea7231a5c3408ec2a71f324c33a8c84a7172a342a98c76a7134c4c23e51f7856251f2354d3c50d51433e8fb8449254a02f491885449d07028c7414c898dc6433a5d4cba919114e0e5a78b6b03a228da75dcebb18392dee391872116f54dce34e86689f4b3e940248302a29731ac33c8c089d873b0c039893b229600ca892d12518cd315e37a86f318ad4d6e958935aa6df1ad44f3536d895a3f12944d28908e94dae5b6854f16c5387660c856f1c394da633c872a925f304449753658dc656629adc93b23d516862b386890b414d662aa94b0895710e4255465d8b6a19729a9ce790bad2ac63598ab0a6734894a0b465d927619740398ec2a5ff136c2238548a5df3124a058c40a5371b6c97f521fa68632125eec899243e4a6c44292ee8cc702ac05686ac8cbb1a9449d86630cba02c499c4bcf979e55d45ee534f8e3e50829a5c3a707ca203a9a1c67918394cfeb28827c93cf1b8ca3049d9805e156c2238e249383302428f8bf4935326a44e089e70a222762902d20507214ce62d98ec31f521ab2999c43d22d14cc6250866ca65f54a42a24ebb878a311a1c7c731071e3aea993c72316e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a044e086f50e1a22d445e87f710ee10045b88fdb020a452c0e885192b2e58d45ef49c1819208b462c477da0be22cc7ba89c10efa13b49c18b6b22fe2d9a3becaf906821df24e0ca7714d61ef451b4921aba24de40a987ee8efb2cac4c98b3289db22d445f87f71006207c7ce44018e1230b47ca43b98e3e4c9a0bcc3c509d9032620080c902f24f745098a9c82f30ee458b40c9845a3c442008f0f07721004064862302f24f7449087231426156c3be4921946a2a6a0bccaf114562c5439193ad162503261dc87ed14a60ee411e8b8f0e520ee42008623045a40ac8a58bfd03a21bd43e9851911e64ffc45a90ab2616159c2b685690f86085c19e88710192054c0bc47ed845a29323bed3af21ae25aa200c3b90c462fb420087ed0efa1c8433a9067275e4f744b584e515711df63be8a508fdb289c5888b45162a1c8433a92748efb2fcc6c98c0688030ee43be8c0d13a22fb41dc862313822ac43f6892116222c54200943e9383188c11689c1149924869ee896b021e2ae23f6ca33144e292c391896b09ca4eba3bec64b0772188c11e86f120be22fc40f87ed059a1df449089c7a39e3fa474345c1821e0b742e093b492432e3457f810f2cce2a923bec23d147a473c743833b05621df23f6c62320be22fc40f88b510061fdc1dc823d0fda30d45c68aff28522d323f6d05f117e207c45a87f7147a28cc51390732b623f2477a905701a61fb21dcc679077215442ac8a2b27ba285a1dcc3b9045a19e43118ab1077e03ecb108bed1242188c33c93dd14460ee41b382cd15620f148e78acb0e422a9a490ca290cf2188c6778ab08773288c16686791462156451f8a2b07723c3c4e3862314ea188c5458a8520be1c1c45a892123d5115638385ad23d50ee6311867913de086418783b908aa3c3c53f8a790de2417c72588b5020a224c9bf88238592208a51fcc61168528c6311823d147e2aec33c88e514622c1c54986b30e1a156c26a922b1c9622d445e850f020a1f0c43b8f93167528fe3118a3f0c4619e447293dd15620f145684abb8cf22a763118a9a94eb29d47be4a238cf2288c9ee8a130cf2288c9ee8623156225ac1e281051c962a743918aa78c462aea512c5ad1d35288e5158623144a19e455883c515e6288c3918aa69447188c5118af50d662bba57ac6230fd21bd457a4af395e61c8c58d87e895df1c3445a88bd0ab613549158e4b0f8621dc28781051f262bda54dd1b912d528fe33c8a2911ca2cc45584a25847a28fc33c862327ba289457785590e461fa437a8b00947f28fc11e8a9b0e46188c7fe8679154f48649d74a3f847a28fc33c862315620f145534b558cf20f145584ad3849a0c4a558c6e1257a1ad435992aa8c53148c33c8629077e2ac2200cbed0dc222d420093ee949b12cc59e49d9821e25ae83286b30d7e4dfa3eac7030fa924be2dc892e8b6313544ec40af803602ba1cbc339072d08362d8820c8b6716cc999452b9eb614aa0acc15917791e86a8a8ad282cb0a6c3d040af815e059207bc07301ed2556526895492cf25ac4b34abd8df22af21e6c40f079906ceaa481b2949f036c7c0423d847a1d841ae86230c3e293a563c68122aa3b146e34abba2024eba527c23d045a2aec9c98a1305de293c3f486f515b12aee11e9173045a2aec1778ac727ba08f419a894b21592b1e78884b320561a5c10b82c50c3a4e7255dc23d066a08b44f690ac949f1c8c55144018dc228ac45a8a4f017228ac58a83c50801293e6f98af0896719e458b434d84be391c98842ef865e59dc856423d8c460d34177823d08864f7457544438cf2307a1a6c2ef045a321a177c2ef047a08b41a68ffb088650446e28abe888708f4177834d16da3bd456e434d845a303c221834d05de417c45e8877116a1fdc11e822d1f4a2dc2221c22d18d50d3617786f10e3e08f411684431ff612cc5aa834d157512ce1168ffb0de21c7c951871f20be22d459a8b9d2cbe2b1a221c22d180631ac60786f1186e147c47290df18b230ac22d897285df293c17781e5023e4d52177c22d149e110c11e84b31e22417c45a81e516ae2afc10b8de505dd2d5e788905f116a1bc438f8b3516ae1664ab44b57a0be22d438f8b35188112ce1168c0f045a300c1b98c3702da417c45e88770de231ac4f590df0a3e4eac9f4858f1856387414d81a30965110e3408e8706063a2c037808908860d5487a86d91276057c9034abb96ae3bd455d4b358aaa2cd2527c23d045a2e145278ff318a23fee33c8dc527253fce82f88bd10ee22d43fb94c511ca303c8a5902b1f4b3f6c082921d0a5a437c3dd8bda970b08f41168b851f4a31464728c5114253e96ab68f1093832fb433c89c114a650045fa4b858de21c7c11694c5170a1fa41168f111e1f3e947254b85a98a1bc438f87e922962a046c98c36966b19e4a5e4a4f949e2e1459a8dc59dea2d6a527d05f116a1fdc52788e52056439c5404b35a7262cd25aacb551dea2ae25c2c679166b4f745a188e496630f14593423d847a2d2258ec30704512a4e59887e8847b08b4384923d1e1e08b47fd823d168a4e845498b1720be22d444095672a062c3a11ec23d162d2a4e58e88e4847b3c3c7fd822d1fe608f45498689166e460c5974a938dda158c340837f071a0af43188dc504d219aca56925e8887097c4bf966b22be128c877423d8d02) (ReplayFast.packedGroup 6 0x1c04185880517d245645c4881716a60b3417f81271796416449f8bc2a2b32f4c40287630c3e2c1c59dcb3b1785205e5e9880517d245643fa88172b623fd40e38a49161e2f2c3de88d71006157c19c891ea2b32f4c4028be91eea1ef45e547198dfe1c626f8c8171eea1d2c5e54805900a2c3a1a6c331069a273a402c80516a645646f88b88a2b31bf418487e69be32f4c4028b53059a0d9c37e875f156a0c2c5e195491f360bfc524813d027237c24c0cbc313022922402cb0f0ebe03ec1858bcb100a2f0c5e985e5021e1e1e4898a488c3b0c243c340218ebe00821b1cbcb069f0d3c3de42ed81f62fa45ed8b0f0de2188c38688b505da2f842cb836322b22ee2176c0fb0c462fa4378870d116a2c3c4c7861d0b5a456c5dc808f05da083cabc861716a6041444390f5218627dc91f518596a63bd455b515b81f62fa431186f10e1a22d45ed88b911da2f4a8acc67922b1187607d8be90de22f6c58789bf22b50d8e5ed80fb17d2224c2ed859706c626fc2f18be3230a195c107926e86c72f6c07d8be9161e188c176820f2af2187430b8b53058604148e78363072d0bb604780fb17d21bc45ed8b0f06062d4c1768ab6a343215c3fb8de70b83155c2e05195841e08f22e9c5d30459461631193d6855f0aac1574f198cee5232789c21f14b13b8e10f821d00652456074891494e73c4c02e483f907e29ca760cec1049608fc7714ec19e32090c760483980da122c81e422783da08e441c828b044d45fe31b85d4a2e72e9c54081d118d52bdeb3b8af6a2c32e2caa84f098c463c228afc6230de21fa2744c40f1d11454621f957ea24b481c36c80a08b67087434185610b66283495950fd8d862b4c3ec4a339f4637bc23a49239466248a877cf6721cd08c62fb927083ab4a5c11881d4a1cf120c22688d08fbf0fe43ef50d780d64b52863c7ab1056141424891509ce300f402e958f019a39c285fc25905053a262038e88a14702fc86350658156458270dc49509263cea44ec89d1c351ab624e86aca057157c997479f89521e7a811cecb09223b4a80ec62311851c6631b871890ab155c42a4ffd83a25732106c25b04193fee7c08563023e40320fbc28303ee0a127f9c08f113d1aa635494929fd34a5cada83249f771cfc13c919a9f4b49b4019821f255136b65e58bd320b22fa25eec685003a087c046860d1b592626342821f28950d6619a898907222d5c1ac8bdc886b0fac21a4f818d0a16ac10e85d69eb71b5c703882e8413080410446b78aba1ada407c49d101d3c6e2ab91a09dd340b488e4e9ba292378c1f88e8b8752150a723c8610a1538762d38f629b4f369c2d5952c9b4f498c5068da69bcb144c46d87bc8f0f0cdc3c34dc5a57e08b261ac43b1869370608f80169b2f18f415d4b098dca1b9c5844d91972a1742677c49f1b21324626a855b0cfa169c8f585b112ee2ed2630cfe10ec631841ca4c51950631445a04c61827a37aa628c10f187530d626d8d970aba462c2a14c0d82a6172e19894f885b70b6c2e54aed95da188464848ed8dc623b21bdc25f239e0dec19d8c0791ba1d2a601cc7717e7153c6234bedaa9a2e0a567c10f159d2f7e10b946297bb021c0604b9d866a1e1a5c6c56b0df21c7c93091c50f012e165d0854f1725172637185c896d717ccb0e4b658e021ba490882fa96af0a0414281fd2845048e091955094ff0cdc1ad91fe887b19fc53f843d07612d3663b855118390096371855500492d0e21e957e84530b341a89643045129ae19b81e514d52cee5e58b0f17d23ba45244b338e3e2d92598c71f20392c6e8f08f58910f0b348e746bd859a2744198950b06ce273a23ecfa308f917265ee86bb0d7a221c2e44b1589623eea589cc21078a312a54ec70515392bfe2ad8afe960f14bc7f04b0198ee4b4c5f3420984124cfa1e7d201079e027c4fc91ef037e408257fc4d5265d2a9e2be80c094f31bb426a8aa714f251bc6ca8a0c95ef0b3476d469b8d36497257ad40916892bce12e895495e301cc037828095df1c1c5da95b905fe08cc8c24abb80e201cc037935f0505288e0b08a22956756fc9e482fc855f02fc1578ab2954f1bb426a8f1b1b2a28349c345b38ac216cc21e826d08f92a96a318b44953b0d9c92b4a9b8fee200c48f4a938dae24ec0b089f8947b023c33f8565134a1dfc12c917b08fd24d65498333147a1b5c49a4a99828e051491f4a938cfe15941998a93291628f2549c1630e9d25562af957112a92a2e30c841d0c212a162be960094ff0f9c9a54a7989aa4e1a350c57d0d424c0253bd0a3013642fc04c4a7583fa46da535c11d03f128fe04292ec947b10fcab149358aca10fc1e793811b8224d2519c565087e05742a34a3180624ff2515d56b06a9289e2b58b2e944718c4761491f9fb6247c18a4a17883e13ca509ca2d0aae2c8a4fdc67f0662097c181808d010e16cc03782d313f651941b4869f087219b24e3c20f138d02be2d6867f0aba1fb44b3843f1e36408c002809f04ba00cc057869b172e091a4e0d3bd18ea364c620435786ae0d324bfc2171435259e04692ec8fdb10fc050897f0dae259a3beca4d1e11032611680c9181e10063be822d0192531459e862312d6041472584008efb032411e822d0efa2e9c78882cd0c4603241168f0f1d0e473c6168a988efb08b4064823d0e52188c5d3877d0fda)) (q (ReplayFast.packedGroup 6 0x1b44962820115664b9c15e838f071223740b08ad71db616da176c54d21d203dc7bb8687011e0c1cae5954d137e134c43a89b506b202fc05e84370f520bb423e87072abd0d662a690e901ee3ddc18389bf2b961a1c19b81e522820d640ae8dc6937f43a48a88f76813309044f48098936b3ddc35b80f781ee3dda4cdc199049a510a45cc163225903de07b88b917e6266a45cc99b1172153c3948b2327ba490a4cdc0f718ee03dc4da899b170926d687482cd136a1d947c580e4936b5524874499b91721ca44cd928f27ba2a7a4cdc0f7117243a44da8729166e4f74b5087e9858a1c444cd93470fd222fa45cd0e900e222e24dac6231805263e7ed87f520860b1419c89a50efe093415883192806054c0e391409193401cac98032885f071c54d40f78dd243a42a683391eee01c44dc95cb1192058c90991410e020b3493c832b146243ac21780f71b1d23268748f77137223224c6c7012af5260610e821f275125963408339050a446c0448af291b3070c8c548c9a1d20ce42a68b8526d623242a78c79062a2cda464c33916460c5462448b9986e153c63544d389a60a8c53b44d38efe134c97347478a9a1ca47188746913701b46084865a7ce2d1a038c89b247e0ce48a080f300e2023c464889b247e0ce48a080f300e2023c45c877f053a0ce444d9141247e03cc46c886510ea1bac0b193c52d6d236636888d9035123762b280991396150a46cc89b247e0ce48a080f300e2023c45c48c99172269244dc8750aca59e47f99279011e159419c95e11dc521d60f2808f113621d491f8339228203cc45cc89f1dc5226e43a83390d0a079491f914101e629ac9a9487580ea55fa432c60d2caa2d0c771481783a2207c3e5837d23ee5052402d5c9189d1fa6107881f21a51f763ee81051fb61fd43fb9043103226d489e47dd8aca023c19c923f0332071c44d43158682023c3ee88190fee200c7ed943306291f76ad89073038e0ac48a0877f02a63eb238bc6e50e2d1ede5cb937c8f532e5c04c478790ba4aea32dc6e70e4238fc3618fce8bc71b9c6f945a1819a403a294c5f9055a4a3216dc10f05b50dee27e83fb121a20c443485288687126c8cc42ed977a14cc80541cda3b239aa0cac37b032a2f9c58785a116a6073410790570ffe22fc7bf870c839b06541768be906862e2458780fb039a29245f3898f045a046c5e18bd317aa04443888105227e22fa2d0c2ed17d20734aa48a4886870bb48858be885db0734524819517ce0bb41a18b89032a2f9c82f88b50fee1684587820f20ae2d4c0e6954d149116860ca8be7045a0734524844b20be22ec44688b511261bc43a18bd30b4216542d285a717c2178c5f185e923062694842861f849a196a2d0c19517ce167ea77822c86870d0c0ca83730e861d940e68786868706545f381cd05da29220e6cb0f06f606545f3816d039a03241078b870dc222e41a183d78e5652ac3f44343832a2f9c0b681cd0192083c1bd83431772263c33c867717b62f8c1eb89d10e0a32421ebcbb90cee2f8c339819517ce2fa4abc8b532ada0cc48c7437b832a188c5f34343832a2f9c311819506862f9a0e6c19517ce188c0e683439786155c1a141cd832a2f9c3118e4b020a0732114cfd11fb507360e6819517ce1ea44b541cd839a2f6c0ca8be7131e188c1148e4b2c9e04147ad8ff10a1e539c1b1c20f25050d0e5ea9400845306545f387291786043c5ea941a839b2f4c45c81950b7203ec5f38be90c46417c4598f750de244344df81cd0676221c8c241cd832a2f9c3a485a11fd906565878bd3039a06545ed880517d22adc10b822903a62f2c5a98fd30e9508a60ca8bdb045229245878ab7042e20145f48bd3039a22e45c48343038e2f2c3a588d70fee23b416e8bb9020a48fa1a1c80517d22f4c0e68df106f108a60b6880517a6073459d8bd3039a06545ed86e3100a2fa445c852f1fc22ad45c4872f03a222241b189bf17962d4c166837a839b0cec0e68b53100a074c5c482cd0e0206545ed898f11720c2c92b82ff17a62f2c09382290e361c74399861b064a080c1a18bc323762c3c5dc86790aa227921a1cbd317d22f2c2b586f90a221344284802310ca292443a95fa845320145f4856b0df2049c0ca8bdb1172143c297813d02722f0c2688b0f0a124d644318bb9234248fc52441d38e021d8c18482291fc1073619d880517d20d045c48b0f0ec62f4c30f8b0713022f2a0cac30b0e022f4c0ca833b179607345c487630c3e3f845838b0f149208a45e1810f0bca2d4a0e6cbd3100a2fa45e5856b0df2065419d87010616263445c834106860d145a982cd24ae0bfc09381cd0a1e14bc5e186e509a2153c284955910c6219442b889710ea4d8c9ba858d1832116c1eb41cd8e3654144b24195902e20145f48bd3131a22e45e586f90e96235c3fb8857032a2e241a88fe111922c1c5878b0916a6143c5f08ab717860b1410a84d11b5a153c9b1963d112e22ac55e845b0b3d06564028be917a62f2c3a588db10ee15ac380830b032a1c6c28795fb0f0d06561b9880517d22f4c5e5874b11b621dc46c886511ae215c2b586f9102e2634398873311ba2f0c28887dd1b5a48d42a796232c7a48dcafd81c703a6073408284850ee6292481382870f6e065246ec80517d22f4c5e5874b11ba207c4c7837903a23fec524481797a6) (q (ReplayFast.packedGroup 6 0x106402e8ecb0f0a2094053407d8826065203cc13d1c41011e24484871dae36647694027804e01f436d804700f239342a2873b0e7e03646e4817102e639b46fc80df01da013414240ed80fa011c03c8e4d01b237240b98df901ea009c438912681b3009c03e807910e23934023816d01b239b40b78df901ea58da03cc04702da01e476780271da6121c03e80a901fe0c7c0b58ec7064606c475e80ed1b92036c06c8ebf1cda3b942c483750fa2076a076c07d008e05b418f8ec701fe02a40b583231d7a009c76981b100f23b3c24380c304de5b8a023c0471b92134c463404780f23b3c0138ed300fa030c06d80d91d7e39b42c480ed05e63b1c1c88375051a07643e68975008d03b603c8ecf004e3b4c06c8e6d0b12134c0618e2103ae1f3c81f8e711d91009e03e84d300f23b3c2608e6d0c6a3b24738803d0f061e143da87910ea23934013913b2c6603b46e44027820637242608e6d0ea239340b78df900fa03d4764802709a601e4738878310421b647678e8f1d9a0e9cb1b8f7924551d4676484d300f21304738878310420ffc76741039d92134c03c84c11ce21e0c4108e6d1d9e21d408140ed81b63afc1ba8ec705e6055c0768e208db305b476480791d9e45c40418dc88c6b068c0d08ec705e638822fac9171c99130676480a9015602b44f98dc900f23b3c22e84c087ff14fc081ce8f1d9901f676483ff1da201f46e480d91cda01e4767858b01b63afc08184d3004e39c43c688530976439c76b8ecd074e3e8c8a685f70851130626992a087ff13046e485f51d960ffc03c8ecf090a1b621ffc4c107fe372225cc48508ba12e2260c5f502063b24013cecb09a6030c01e863500ba1e0c3c6903f10a601e476780d91cda036c75f848509a6030c68889c31d9a14fc7268069033e493c013908f1d8e3b5c2608ebc8c6b01e42698601884a06522fac10309a601e476780ad1a223b242fa8ed50c02372406d8bd71d7e46ac3c58381111e3b346f185db0c0f188c31a46019a2202b40818ec909a601e476780c308ba180475f8753209e3b5c303953d0ea23e3a303c1030c0e47bc3aa82fc8ea709bc427460182063b2403c8ecf08ba344405685f505622f5c3a9838109123b3476b8de30a7618022fac41d261a4522081c5f502051d4e26980791d9e030c85888408beb02a405580ad00f23b3c76985891cda27cc6e485f5015202ac05680791d9e162473689f31b92121c36cc4d301861e5c4524453904210b2081ced3020623746e443ff80f217d4767426f89a640fc71a410388a63b2c76984d300f23b3c06d80d91d7e39b41378ecd00da040c76b828f1f21040e76683a301b239b406d8ebf00f23b3c76984d30d123b24243803d21ce1134995884f109a040c1258245104e20ec14483cb10fe38f2137c0db1d7e01e4767848709a65b1406c8e6d00f23b3c26980c3109e40cc00080db1d7e01e476780ad1a220a3414782891d8e3b5c75e8665010e1124018839d262609bc43688a70ea6176c1ff44539da61b642298ecd074e248c6e480db1d7e0a3c1448ed71d7a021c47149239da6237603c8ecf090e134c061916b09a638d2229c0791d9e121c229884d107601e47678e8f1d9121067338e3288a7134c03c8ecf018612dc2298dc901b65b1475f46d980f23b3c769848700fa372406d80d91d7e1b6473680791d9e134c0618001909e212c81f80110002017236cc4d300f25b14767407d806e134c03c8ecf018638d43c2879100fa17d622e8ec889a701e4767840b1d91130633286d50a7617d498e4079818603746e4803700f2017497284d31dae038c75f80dd1b9201e48048e67006e030c02e83f7046101e62698ed700f24b941fb8ec90462103c76a40798db23b443c287910f0620ac06e8dc9006e038473680c3108213047658ec9121a3b4c03c887582e214fc72644c18db23e8c1d387850f221e0c3f084d31dae038473680dd1b92038c75f80a9083613045f788e30c963af41448ee702da05c41298e4d061e37ec0b548418f0a1e4406e8dc901c63afc76691a71d911b660708e6d09a63b5c3d480dd1b9221046fc86d908320652420c7850f2246b23d4c1a503463b4c5558ec68db33b2c3c487d109a63b5c0708e6d01ba37240718ebf01861b6424590231d9a2aac29f8ec71c9a0dd48bc46d98f06019c9278ec715563b4c86385b782723882269c0dd1b9200dc06185b725ca01742db8ecb09261b6476980e31d7e0a3c06e8dc900ce038473680c30f06134c43c819f1c9916de2db8ed10db23b4c76480e31d7e0a3c06e8dc9015a10648a483ed1f4647bc2ed839d1d9a1d0c2478457085a432442046d981c239b40d280dd1b9212540718ebf051e16dc7688ec9263240fc8d58ed5083e38d49728fa3234a3b322dbcec901c63afc14780dd1b9200dc03380e11cda030c20690310f0616dc7698495034a21e22dbc0c301ba37240708e6d1d9200dc20690310f0a1e442698e4d02e201e2269c7850f223b2406e8dc9006e030c03e84570a7e3b321c4ccc50e810d66374875f0ecd0bb63b0867f087e28fc4918f851f0e19a43379589204103de07b90e9123226fc87480f71eee1534ae582ed0d9a1cb4183808f0d0e0cdc53f8359057a371c21b88dd20550d665ab839285db1534ae589bf21d203dcaa68f77011e1a1c43a8337269a0c1c17686d70db2) (ReplayFast.packedGroup 6 0x1e143d3882502de237c7368ecb048206e47d1842925120c8c2fd8f970a6a0fea049c0431bf23b2402280a71c9a03ac03481511b923b440138093003e012c9528e9f0c96103448b8e6d04820a1c12c8ebd03de09443f2903f0eda563c02e839f1d9e0cf476540939d92010c6fc80a71c9a03ac0a88dc91da2009c048816d22521e943da815701261e9a06cced3085603620a8ced1008637e406280a71c9a05cc0a840a788560364053433d9da2010c6fc9683243a3e8c20d8ec91daa03f427280cf1d7e09cc74f92cf0b7e2b22191c3a7229a01d425280270d46160206cced11d9a010c6fc80390646036476741bb808637e40da81bb0bea39b2191ced1004e125c264844b08d63724764840d254109be20681948437580c02e41db86724cda0c7c4b10329063676791711d9103fe0218df91c9a05cc0138ec922e203fc76741518af23b2208ac0d321d903c60218150818f00f481840a78a7e3b4a021c32307ee031c76480a701e205b408a844b08d6372402181359c6a03148b64115818e040c05340f1814e031c01380f108d60f7a078c323018e029c24b83f71b92009c264844b2541029e08a80a702723b42053cec9007a0c8c1fb813503ae076c6e48027022a3b2476683a10f061e2441087d1014e070c0da8ed31cda239c2bb816d08960f7a053c78303b63724053811501e204d476a89ad004e031c2878323084e1264060828703b6372492c818f1d9a3b24688816d031206340c18e6d0e823934066857b033e46f476990d11dad03c6078963683b70c8c7648ecd07ee115c95041359d923b341d080c706460fdc20d8ecb091604d46e48e3508ae114c3c141359d9a0c8c063841b1d96122c7648027022a00f403683f700de04d40b68189030639b472680cd206215ec0cf87831da621e424d81c3050e030209ac049014e42d408acecd018e0c8c1fb80271c4204d420f841b1da23b2c280811501da37241ef844b210904d67108ecd1d920c8c1fb8ed5026a3b440ed8049009a372474f95310b7e42f209acec9018e0c8c1fb84191d96122c10d80ed026a422a10dc0c706461064765850504363b4a0aac49b007a3b2c4d68027019a0684749909523461e0c2ef87b510f22aac1438ec701820cf40df81551c99086e063849b06461064765848b1d9200f476a83a100da0fdc01381d70f0620ac4108e410bb6177c5558ec7028639b49278ebf233e192c10d84c883b73b544d68e21018e0c8c053850f03b613fc769849b04de053c4f491b510260d7c774426f8a1e3b34764816d11d237240c4814e83b738847668ec906460fdc053803d022a075c3c187ab262e09ba0ebc0611c6a04d65eb953104e6372208acec9007a0c8c1fb816d11d237240c481831cda393408a9030818f031c7644063919e00060d280d5109e2144000903f0fa238d40318f6b03b637241598e9f04e63afa063c4b91da23b3c0638ed30b0a121c09a8e6d2b1e15ec3c6816d10a6104c46841359d9e031c769848709723b442c281351c4213fc0d7857510d640fcac740c7818e39b409a8e211d9e563c3c187ab10420ffc25e40c789723b447678323014e34442c581d71c42070c21184292b1e12943c187890b0220843e890ef1f360ffc76689a91c9a0e9c6f1853b018e3eac6e48049176912f680c8e4c83af3b3c25c8ed10b16035419183f72b1e1e243c687d110a6075c0b68413097912e67678143027239b47108ec92b1e1e0c41084d31da60ffc25c8e4c89a7563c3c688530f121f4406a8589090e075c468816d082512e6829958e8827009c225845d07be3722191c3230826050c73644138826009c19180cd1d9200f4053902d027238840d084b922723b2c972839f00ba2f2c3c187850a0a1ed441088251da6567422583cb0b7203ec8c581bf1c9a3b6473281711d9a11ac6e444b98646029c20981391c4206847648ecf0816563c3c187ab09721a54b1b44b99d923b3cac7878d10a603346e484b91d963e8c4e18ecc88273b242098ecf0983102c0ca4413804e033426084130f0620847cc84c3099625f476984991d9a3b2c22595f088273b2401e841300b91306764803d02da3724260807b0f2640fc2098e348983009c22584572a7241947d38ecc88273b24013840b25ca0f8c76743239da2029c5de8ec91f360c8c18f8ecf07f7563c3c188211d1e3b3425088132b421602191ced30e123b4476483fb064639b21fdc1351c42103427f8bca86473b24013858706f63b2c7d18ecd0742123401e840d019a01743c188211b0610b4767844b225d0c7e7cd849b2316204cad0426fa7863932053c0a72455036624385851649029e29680a7089609ba053c0d91d9e3b2420584df007a563c3c28825014e0f2476583a11f463b32137cec901b23b3c26f826f1d963e8c766840b007a0766ac7844d07420762137cec901b23b3c26f802707f20e7c08f83df1b9200f4ac7845d03b34d043c240d9804e036476481d9225e56747658ed304de4b945e585050b6d09be7698ecb1da20fec27e8bca83b33b240ec8ecd0742036426f802707ee047c1ef8dc90086115c1e488290f1a38d20ecc0d90207009c07fc497099103d620280ec81b3036491540edac0638d206cc44b028639b426f80271d92033406c80ed07c64b92076c0cd01b200f402e8785104a029c1e48ecb073a44e206cc03d07ee)))) (q (q (ReplayFast.packedGroup 6 0x3b2203ccec90056000476684991d9e0116b73958e80570014736802b1d960114202813d1da101160218df9012601e402280011d9a3b2c0028e6d1a2203b44818dc9106a1e34ac680cf1d7e09dc8c04093a61e3b3c06880011d9a01147658903106a1e34021958d1bf101e602280051cda00ac0008ecd1d960e8c0218df9004e04f401c8ed101ea10146e48903012e20c44128ec910d2237c272844b0a4e52042004045800a39b401581b51d9600040218027008a024c76884fd1da607a403c8ecf0936462c90e8f9b135236740988a9d215a44c48f940799d96024c768840500f1024e0028e6d027a00aa022c0051cda00ac09e8ecb1da213f476980451d963b4420280051cda00ac0da809b005605b40028e6d036a44c40498dc900de0254767807980f23b2204dced102da001473681591f360c7c0c6902b03023722022c0051cda07940028e6d005606d47658ed109fa3b4c202816d008a44c40498dc900de108c04ad18b06da27a2049c0051cda00ac0da80011d9a3b2c1d1848b004e063471a849b23161e0c523875510424b8c21940459d963b4427e8ed3080a010c6fc803902da009c0228dc9031a04d424d90e0808b00147368ecb1da213f476980010302062c2a4402b808637e401c802b1c4203a40008ecd1d960e8c24580051cda3b2497280a7008a3b4c28081b91da201e4767918b1cca20f4819903f104e390403083cb0c4216e476a841f01f501e60008ecd008f563c06880788057010c6fc8e2101d200047668ecb0916009c225802b1d9e3b2497280a71da6126c2644045808a454c41888351f5e1e340a695c080570004766844d1d91001676480011d9a011c0028d831d9d001602381a500023b340218df91d920114002802b01260fdc20c8ecb019a017481f88388127024c00280011d9a3b241d080431bf20114023848d034a026c76580cd1072025481f883b085a0ef402e409b804e0f8a04ac00500023b34023848d034a01b4066879a812700140008ecd1d920e840218df9008a011c24681a500da009c26184cb08961264066903d104e4b941e4402b80023b340368ec9008e12340d2800501263b42002c02b012a0a1c0218df91d9201140008ecd008e1234065800507ee01743c180d91d96468c27e90c71da2388420f80eb03763b5475f89ad0136177a06cc3f7008637e401384190932106c7688ed5121e26b471081bb018100167648001004e34440ca840f25ca3b5424c83f30bee41742fd8ed7000a1dac14d82951d8e1b5475e402b812a010c6fc8ec9008a000476680d91c4203c40158ecb25ca086a015c287004e126489c83f3179600ac20791751daa3b1c2fb829b1dad03c60218df91d9201140008ecd008e12341fb805d0f061e24415886922a63b2c20c8ed10b0e1492075c027051a0a241478ec71d7a3b5c039911481b3010c6fc960b01973ebc3c48095008637e47648045004e017497283f707c5024e20680cd1fee031a023c047038e03c2031c0eb1c99011e769804701264c3c7698063004e3e62049ced3004e024c24d80630995024e0008ecd008e3b2c24583a300c63b24049884d1d9e03544e140939076000476680272a8a3b3c24d84c5089610b2031c3f700023b340238ecb091601b40218df9004e3b24031849b083e3b5406691a3212a26b42ef87830f5221e414380c1037e070c7268e2102de0552031c0471d9200047668ecf089a03547658f670fbd011e0e380011d9a009c76480471d9e035403183f72b1e01e63c688531385018e25283ed0752452401380471d9e3b24000807900c646cc3af8719081603ea03cc0432719018e39d8ec9008638340a4840b038603ec2c04047894a427a000c0431bf2024c0238e6d000237240ba818d2e4e00046e480471cda010c6fc8175031a3b24022810308964b9409a400180c611ac76780471cda032c7698589090e035422580790001032e0658ecb008e39b40218df91f4614fc1fb85f48197011c736806308d63b3c2258ec901fe3934034819f025e03640658075004e0a1c06081c51d8e0a4c14682691d7d04be1fc84852a9d03fe29f80d980c611ac7678ec907f212140238e6d01aa112c76985890003000425b40cb886e018e0818ecf1d92018c0238e6d008637e4ac787830f6a14fc47d8e4c80c7011c73681031d9e3b2476985890816018a03ccec907ee0fe47d18eca808f009c0658dc9008e125c23584c8808f3b240498075004e3b3c06880d900f23b2c24f8fa3083a3b5409e8e21008e03040ce9294808f01d40498ecf00f23b2c24f8de31f46107476a813d1c42176c764958f0f16223c81f840b01a2011c5eb8606808f02ec01380470542282476397131d7901e60498079090a024c06c8ec92b1e1e0c3d5903f01a2009c6dd8ed30a7e0904726828700d2069c81e40d9808637e407480788197032c1fb8fa325c9032e0218df9019639340b98ec9008a04d422580fe8197019c04980431bf204f471080e90a7e3b4c0d780cb12560a1c06c8ecb20461414062812e81b35c9c04940cb812604f4710853f1da606bc0218df901d2019c7648045004e3b3c06580d9090e3b2c24f8fa31b7e0fdc20e82871fee075a06cc3f9090a029e6dd85050f6620d48a9409381b2010c6fc80a71c9a03ac0a88dc91da2009c6888093089611ac236846f1d9e3b24047958f01a2) (q (ReplayFast.packedGroup 6 0x12b43418bcd2ae24d4a293ca9515ba2b6437386f9069e13842b58aa307fe2afa292ca9515ba0de419d86e901ee2b34373875f28a20d1c2b38aa326ea1c8c43b88af0ce60ce49a6451583a2043c28a923910be207c3e587ff06fa0de4a0a877b05b9145628e855324aa0ef47ec450b800e1a9a149d655052502561228094822b068c08a4135a64604d2280c681217d10d62d7843489c30ef458a41798aaa05e2236c6d108d9031e20680c689a716948bf41bfacfa06fa266d67d1b4d13162ae8a84897b0ce455d44b980562d1a003c699000d12de39084e0891757d49df44898dd64ea2236c6cb0fe50b8617093c688d716b432e445b9f024032219caa301b22b9a216c3bd032910a637388971f9e22d416283e31546074c5744413a6ee2b62200c81710bd0cf6186833c87ff06cc011893509aa0cec03893b901ee1e021fdc34121f90f5e37083d687c7188c82f430986122e721efd1bf110d0f3616186dc87972d143909468874f1d7c37e86bc86ab530c110435389aa392c97687b1030627e21a3c33312b2058c4a6827106510cf63b1929e8647054c956431f8dd64d9a176c53d2c990a4e06c860c84374e2c7d8821b176253cc5a3421b8e3e1c8c3908c9916fe274464941efa45653a472541d9a14641b4071917b141253220ebce050e2a38620dfc561256506ee64c8341176106d66bc83fd1add069e5dd8194831b3a3474a418b889610020b7d19527350566252931e81fb18e407e4157ab9244220aac331239105460878716829b0ef45e5413586aa4292097c7410d9e0c92089c5572801042619882852492023412d803281eb095c3db40558df215ac26885110e3e1b949308055166222bc9a7878103460354433848905365a34284409b8c461c32015c02b168a1c840458da90c46026c5918b170aaa43049d7402b8136430459b808b00562d245918b170aaa4ec459786f10aaa25cc2b5845b185500ae028808b045a252c01580d98b4e028410e821f2cae02d622380328057022c015873f0abe2cbc5168afd0dea026c591872321822cdc58b855512961c3c05a94d7117a116c43b8ffd215a2c0a015cafd0e46026c8608b3700a219f4591808b162e155411686eb0c462cbc37a802b0e1622f443b8fb31f02087c5818dd708b63ff42c68a2d0ace2552015c09b21822cdc591808b162e1554015408b81362c8ca0f855d00a21a0c37587091296036407a9303011603fa081c32f04ae0d4c19440ff8aba1a0ca44924106a205a40b3825701fe30d452c40ff8d06007c04695e31f4a4efc2d2864681eb014406c855d0dd61c24470808b0ec90366311855d00a21bac06c8a2d166e03d45a4808b0e0a26840658b0281eb2cdc04d8afd0c461c4445a80d9145a284c45e88771166218442b80f5068e03fc9f98b2e81ff1bc404d8b231292073c0e58b2f09a259fc2b591830212142460c877281eb188c38888b31eea1d2c59740d980e2014659b8051167a2cbc04d8b230a2a383c45a885701ce2c5c311915101e901460288b03167a2cbc04d8b230a2a383c45a885701ce2c5c31188bd10ee28b459b80f526da3ff2028c0d9165e026c59185151c1e22d442b8b37247203dc45e88771166218437a84d1129228b4084830701fe2d242b5918313264fccb1185090536124c0d6805081ff252c5ce40d981362c8c5978515167a383c45a8857166e0dcc0738b1702da036449a811305da2d2207ac09b1646147c2a78b45274249ca04dc09b162e2cdc2a880f50192083c31180ff0efa2cf207fc0ff2c42065207fcb3701362c5c311852301ea1c4445e88770f7628b454a84cd03a22c0c34286ed0ab63ecc5138b4881eb252c07a8b3d013608b410e821f0ac6370207acb2f166e146470788b501362c5ca818b39161d03c65a286231ef9026e26a955301e2026c59e40f180e2392c5168b2f166e461c2a981050c461584376894b0dea1c2c45a88bd0f8621dcb278f5b1f262c0c4d08b490ad61634256927f141903b60a980eb86764cea04dc09b0b724e843f687b08137158437680eb1692026c4d08b0281d72cdc5168553230e4ec206cc8931102036431192691689026e59b8a2d0aa60744597808b0fa623cc45f8567103e0de419d947281171cc43b08b371606022c8c386230e2222d445e87c310ee026c51684d523723e4a04dd4dd0117026c8608b2301ee2cdc399872f0dc2252c31195490e222bf445a8723112e036421f874f165e0574724808501161a7c549866881b301c49d0409ba1822c8c07b876116062cdc2258949145a074459786f50fa6134405a88f3210622d445988bd117e15a42b6885710c221dc40f84eb1ffa0de406b828d21ee1e647d783f90135032e0e8930b0e220cec82d88bc814f0cd496190ac8137245428540978aca0ce4047899b13490256067924b007642a2049c23f1e1501e61078df480c71a049b940478ca201161a0901c80871f6c552402bac2e1f4a013c30b0f5d001605582a32c71000676480471da201141fb80431bf200e401580011d9a13940ec8ecf083600143c281d6800b010c6fc80471da213940008ecd074200ac022803907ee0764767841b1daa0f3474f80051cda009c41290030792112c22b8dc9290205b40c080632251011e02283f70056000476684191d9e011c7644045808a3b3c03c8027099501160008ecd008a) (ReplayFast.packedGroup 6 0x16be30d93648aef421c1424029805259542bb42d380660b4ca274591a98208822bdc26306ce1d622bbc73b04424aba2baca03032d15a62ee8cd88a4f4ebc35f8526867b0cf459b45359dfe3c7c1ba8e7c8a4f0b5c0154525a71e01c4afc4515997e1d02289c1fb21e514267d1913908ed119e0559088809f096c134804e8867173c3214429866a0e4c13290a4882f05e45fe441393ee3f7a1ffcba32c42105c08283ff0a1e188c5e88b0b12d619d4209817d041e0b743ff88bf0e1a1bd45e5852318a50ef61de80fa882f143c90e4413832a0ef629183bc88130b7425c43ffa43203da1decc4d03290eb67ed8b6c86b317dc8a1949286af091475643478e5632243ff962c867b415c5b643158a2e2cc201fc5a7007e387433188048593503463842bb8672241a12ac52d1c1507fea90844883ef04140c68616839f043c0e5c21705ba09543c387fc831b085c010417da0ea08b20bcc6790aa21f8a094c43f23664802090c881042e4b2207ad349004103ae744818c80432b6403c8335124e00848568aea80432b740108a1d01d6073c0e58a950aa6009408289250ad61be407a8ae90fa6264c8c18519185622ccac092c710c21eb436282c90252142207ac0f50d6e01e207acadd004203ac0e38079066a2a54012810501ea2ba43b1830d072a0cec91a8b07159903d637c80c90a32532a075c079152a008450e8add0aa6009408280eb1fb60b7416c8aa3041e1afc0e9956d05de2ba45738aeb22be04449928dc5159903ae012810515ba1ff442e80eb075a2b32075c0250ffe22fc07a8179024203aa0bcc7ff00f20cd454a8021143a2b742a986e701922ba43b1817927261cac38f87230e422bac551835715cd05e603c8763066a1a1499a40f5804a04140108a1d15ba154c3fe87c902ee054c0be87ff117e21dc03c8335009a03ac55f80f502f2117c3f7859082f3083c3ff8a950042287456e85530dce249c3958dab0e4210ca07ac025009a083c56e8021143a154c54a9393044236ac0ff8aa281d71bb403c8335152a008450e8add0aa60094082856113422bac38f842901d64ee4a2d83e315d103ae37680790ac226845758687066a593c91992d723c62ba203cc021155a01e407a8ae70cee2874012810515ba07442a980eb165205f2075c0eb00f203d41988ae712ba4ee43398021152a2ab456e8a1d03a2009408287c50f923f1c40e82dd06fa0de410782b106764afc142933b01e658da07ac0eb00f21fb4149939281d7008454a8aad15ba28740e88025020a249c5518e4315d61c140758347024204642d88bb526b503ae54a8add0042287455681d1004a041403c85531fb61ff43e4817d00ee249c57393b912ba227c56c85e5159a593c506407995ba2a540108a1d0aa60094082807928562a8a03ccaad15ba008450e8025020a2a542a994e12796054c373807915ce1c84075888880f32a540108a1d004a041456e8aad03a2154ca70817d00ee4f2c0a9833104be481c18183290586083cadd402180f20084aa48aa280f303d4575807927262b8438f940f157e00940828a950dce3f3c45786c510ba05e40fb407981ea0084551916515ce25743428aeb0e3e0ccca078025020a2a543738fcf22be2264462887d05862ba44488f751f8e491c16e807915c9008607a940f004a041454a8723058a0c545568fdb1f9e1fd49c9895d20862b9c0108aeb15a6308a010c2bb15d203d4a078025020a2a54162872315ba3f3c9c98021068d0c5654a80f5281e2afc0b68025020a2b7419b811f159a0444574833d061a0cec56c923524722bac42d8f9b1f7a20dc42385310c3606541de8f73082e2b9431b93930812119a07acadd152a009408280f5023e2b3418a8aa2868f2b3418ac5e515b103d654a8025020a03d407b8acd05762ba41ac8aeb062a4be43738add15b215ac1ff431595ba144456c42bb952a00940828add022207de08f8acc81eb047c01240138e5e07dc00940259c9603dc54a802515d22b3407a8aad15ba364c50e91010c461c4445f881f232e2ba43118711116a1fdc54a8aa30bc6415c10782bb045a4e4a15dca9515d2188c55187e9155903d654a802515d22b745668d93143a44043118711116a1fdc401954d1546415c1078097047900961a38025004f14c47f04025804e2bac5668a9515ba2ab40128a1d03a2043c2094025868e00945548ae4804b0d1c0128d9715c100960138aeb0e3e0d1c56680f5157e00940adc61b057503d619c8a95155a249c2b2923f011e0c540cc8aa302b603d497394c920d5009e0138346875b48e456c4347959a2a5456e8ad9068e2ab41d68a1d021e48e442f87ff03a6581455143ad868e2ab43b18acd15b213440ca86e901ee2a543738add075a2bac38f86f909c2144c55f88db13221d9c7ac8ae7154622bc162864d0d8d0eb61a38aad124e18721a3cacd15b2134456e81950a3a03dc54a8515143a0d1c0e3935515461c8c6f28aeb0ebe0eb455f890512264e4a1d6cad915ba2b340ca8de515d62a5407b8515137228721a3cadd152a2b3407b819515b2145450e851d0dd2149c575875f0a4a0eb419d9451068e159c551937526a2415a1d6ca9515ba0eb43fc8f73058a0d645514525959a065456e8a9501ee2b6428a8a1d0a4e2bac28e8927041e149440c881d10ae21dc92893ed26ea573455f8ae10ace))) (q (ReplayFast.packedGroup 6 0x7fc45a8803029a0a9c1b382d507fe188c384806b039a0b7c36a8eed1de218e429942a783fe22d415381cd09610a9e0ff88b5054e12c640187c300d2019c4dd89491cd64d84484802312d10a9e0a68065054e04c44f58bbf1b8a119626b8ee2854f1bb403294eb046613549298db0839b05341ff81ff116a200c311806900d60b0c16682d51b8a083c9a38319126103fe0a680ff0c460f8c0e6871112a225e4153956d07fd07360a6862301fe25e40e693bb0e1a1bcc4fa42a788ca0a9c0a680ff07c6188c384806900d624b44b7871109c24fe4828850f020a083c34289f5243a41345e34465829a03fc1f18979096255b4269846512a1134e07f8979029a4eeca3d89f488cb01a40358465125912c60a680ff039911964b78459842e4fe2153c14d01fe188c15386f513990a9e386814c81ff25e445a8803112603fc1534421a6c224f218bc06d00ce19e4232426390061f0c034806726c2098a16ac94326c2258a153c14d0e1248bcab6896926c212e207fc2a7116a224c3fb87c32ada52244a489fd01fe083c16a816312110b56034806d00ce01ac73582d705ba26ec36181050cb206fc16a40ff829a1c24032822d05de03fa153c969116a200c9b0802b029900fe12f87ed007d098e73588ee83ff05340e6c623038b0ffc388414d83fe098c4a88263039a28140e2814d0ebe23ac4988933166e0cc48e381d1054e1f2449e881d23b61162131c1ff1416073450286e90dfa1d7c1318b6d066253e4a7b8367059a2744a3a853d05da095c2bd898d0c06273a131ca050ebe2ad413181cd029a0c5c4a9895b238e043c3e288592472257a18bc2630aa6472c502875f0dd20cc48f494f90a6e51d2153d33512c2181c8e541cd84c6281415381cd166e538c27041cd854e01a40338b37039a30c2153c1ff054e2814034806b238e1f048219361062e0cec210893d12a211668e387cb10f651442b389410a2257ea210c1ff140a42e44a842a7940a07140a6806900ce25d4478855312664d8440487c91cd605eca71897083ff05340ff8978839b07349b041ff93c207fc38f806900d6098c2a991c70f821f2c8219215054e26742108969052627aa210c6e326d10a9e034806b13c2098c8e387c1208648540ff87ed12d1098e0e2890883ff27f40ff814d04c60a9c210444180d201ac4b4921512f11086034806b1262485449942a784c607fc9b0896884c707fc036806b100e224490d93f513ea25244b489eb140a01a403586851bea083c9fc41ff854e098c4fe89e1038a181c38f82d5121201b403591c70f8e1f2c44881fe85ab19dc4ce42a7829a25e2131c14d12f20a9c26e84db04c50a9e3a182a70842157419882d502d23aa499744218d0e1d0c131855d087636cc61a42a78aba51fc2a1843b04c728140e2806500da01ac48489e113fa49f42a987c7276622444f593f51dc60a9a0e2ca05029a07120ffc6590d621caa0e2c1c506720194034806700d6157c0ff8163129a22e462d81971b6a096c12b82631b362f2408e84411f51098e2af833902c6065c21b8bc883ff539407b81ff038a4bb40ff89fd00e201b403593cc83ff0ce437481ff01ee098c3af91cb2699098e2af81c5067201a4033806b12f217d46da95e51b72282c1a0896883ff157c0e2833903fe17d42af819710e206e457f41ff89aa1ba4033806b0dfa1d7c48382631c3e373429f81ff0eb64c4c16f8dca838b0ce4374806900da01ac04785cf038a1d7c210855f269a09c48e589491ca203dc4be8e53242e393c082845909c2255a231c06900d626544ad90db12790fe61fc8194884307142e7833929f10a9e26989f4838b173c04789e112f2267450582a7032a12c40e2833b06824cec4b442a793c2282c4bc806900d6177c2e7808f0abe282c4ce808900ca01b445c881b1b3627f42b382d30cee52dc26d89f50a9218ec21041c5811e157c30e8083011201a4036806b1cc6394c72f826d04d20a9c231881b09420714737446388c62edc4b2461d92fa131cae745cf8b9e1d7c2fac5f513c111ae23580a08beb01a4035816312f2282c2efc969242a0d044e9880b180d118e2a8806900da019c0358979141627f44b48677242a118c42488088b9f060c0c383390dd21d0472585ce884351b44be84208b9f03dc8e544ef8d02097c51544e1a4124d820a6c06900ce173c50286e90ec63f842ef814d166e14c429789c9130603dc61891cb2922261c2ae88ff133239ac7e69250829b177c7f087630dd205342fa9491130e1574277891111ee14c447e84e111e913be2af855b11f105361978fe10a1e1d8c2a991cb29224cd42ae861d0dce05344e28995061a269c5c686770cf226dc14989b0829b154c7f0850f00d2019c0878e6b0f8a216427792390a6205344cb461d9fc2254449e89390a62250427089368bbf1d8c37485df13c225a430e89bb0ab60fba30ec54f00d2019c4a491cb26c2261c40489090f9239aa303c5530aa223da2efc60700d201ac4f0890912d227f42a9894923a619dc2ef46078ec61ba419b934d13c225a48e589490aa24d844ce88070d06224491745cf8b9e28122fdc5f92b3517d68e585510bbf1adc4ce45cf80ca0c220cfc19f034a39722bfc96504b2020c2bf8aa68b6f0ce42af896515ae25521d6c3ad166d00a60398075016202cc8ab4019803200a22d8d13304f9) (q (ReplayFast.packedGroup 6 0x1a5a032c52100c91a5e384868f0d3212e43118c37174e2dc434b8c6a8d331a3c3118709128a1a5425c8fb70cea310463a8b790d2f147c3f44695813622d407b95228d1f026c45a862301ee1b84788868f112e2ac43918721165a0f145ac468f96de225a33ecda920ae40da2eac709045a098c2ea46638dc2418c04d465d949a415c9cb46578192083c3fb86e1112e1946526835da0ae2dc2058ca810056044c61b4019803202c434380a681630cd448c801901924a648564019860e0d7407e8335063e2e7400c873f0ec21c144e780b12159193637d8c268c3b1fdc391905724d50d961988f97244a36fc0f48365064d043631183d681cb0b3414996730c3a198c126810d0b964cec19d864d1b364adc07286eb0da626040d4464daab619445c980f71862195c33b88970d62193232bcbf117f2292c37b868b03a24242328d55b168a46bc32e464d9126225c32b86e716421a2c593410d821a08b40b186630642096c30e82930ca20cc4166870106163fa492b410d82c605a4331825b049a187416682932ce61bac107821f130239e480386ef0e021c1432693e32ab6026c31183ff117622cc4468f75021a31145a291af2096526a086c8930fee19f45888ab917e22fe4525945f0b3a20cc112868b27ea041c086889b0bd119f644986772cca4ebc533874714bd198e16682932ce61bac5c9911f1f6a0cec0b181690cc6087c4c08f151cf21bbc17482f90c9a188c8f281c70291198e88f83310d0a09f414190a3149d19763738659a096225a328cbf718864f8cb328a648c9b1874449864d0da61c043828bf7188632349f18c4b2ab619dc78c88970856558c84b464d859a59cc3758f81203518e631b920a8c3b187410f90488c3b0b3430e85a50e0e59cc375901a88cb3f3c36287ea822b068c14681150fa2119231ad2b11b6118ae20281948c4b135c84946218c3a3d6a07ec7070b4a181c07e96730dd60b3480d861d843a0832291d04b02260f82117d005045d03f607e80710a4503f6015809b116a1fdc07e822d041e184e82b8b5a81fb00ac04d88b50fee08b4107905701fa1dc442b8b6316d249440ca452381fa00ac04d88b50fee148c116820f082d148e34185a5283a03f4015809b116a1fdc20bd0570c4903f601585a50e0e026c45a87f70b3e083c16b82c323d5026e04d86230e22105c1ff86f30dea317c62c8c5301fa148c5e544178c26188c38883ff0a1e026c37986f50d661c2462f802b21ca275462986970c6246ec20b8ad88c27188c82f95650135181e10f95e304590f5e1eb86b30d7e4102032c5231861015603280548b4301942d0460380ca403a2fac0652225177e032903482cb01940b245cf80ca2f622bdc0650c5515be032924e80230194008455980ca560229bc0652139140e032907089c301943ba44d980ca404a269c0650ee500560328014896301943d1446580ca43da231c0650f3511660328878888301947fc442189525bda1f1d01116d90f3679883fd1e790dce7ad84f286bf12a44094319a8b21cd43ea43178c82009c32142dfa3f2392a16ac7190e5e37d204bc09710024282153c6c523d9098ea77864083ff50641d641cd8f2a108c0ca41c5959e2a5a0a6c10f01ff140c16e40d98ec20d7c35080c081171c04a95406d89364f82035c621247501a6082809680cf15bc34793e880cb022c0a68065116a026c37a806d00d201ac03389d112be246c4e684591281019e0a68065116a019a045c06d0cfa053403288b501361bcc4fa85ad25b2053403288b501363dfc0a68065116a188c388852301361bd44e4406580ca01b40a6808b13a2019e1f180670135022e0328803029a026c37a894126c2257a033c6f513b901964a4880326c225a403287ed00d9019603687f700ce053414983310d0222cc7ba806511724cd4064820f29860b5c36182c30d72481c8e7816906764d6c4ef874d0d121d2431189f11cd2268a033c80300da0364033899508421fb44ad406781b2019c045806d0fda10fcabf826280cf01a440187c300da019c49c93611cd6255c45c88f68117022c0a640d9838a112c40180d900da053411680c911720b5206cc1cd100601b407f806500d201ac4a186eb0b4e087c10e80d9200e24c490a895106321c141e641cd839a01a440187c300da019c9b08e6b03fe0b5445c890083ff01b403280d912d10736225880300da053403289b1045a24f49b080d912b507164228317089601b40e289c501ee274423141c5829a188c42283170cf2200c03680ff00d201ac90a895b11ca156445c88f880db01b40a6862313fa071490d406d93fa0534311806d038b225445b81c480db07340a6862300da01ac4f5899d045a19dc10786590d860ffc9a38948839b053407f8373039a07fc4fa870713d6282c2d283e3116a200c22082cd029a01c48f589d3121226ec8bb808a83ff01b403593f5141507364f581cd13ea07fc45a88930f8603fc036806b13fa167432c8677133a01c493e420b84b63d6a0e6c1ff116a200c0a68065054e0d9c16a81cd177e082c6e284d908c9082e0a6836d06ce0ffc38480f723960b7c172820b0a6612c47c095be896301a4036806b1dee150472a420b8b4a0534311806d00d618e4a9686130416509477c42df829a0ffc311870900d60b7c299863904163bc216fc06900da3d0c2a08e5a839b) (ReplayFast.packedGroup 6 0xd3438f8c9b029a231a1a6c6e90dd648f437680f70d961cd415887370e721cb436f86cd17620d345bf812f06763e341e7921e869b1ba48378c9883931bac37486c90e721cd41818283049a09740e49025247a2dfcb4f834d19f611ee1248020874b1cdc37586e90e6a0e9423d921e869b1b24396960d05ca0bac3ac834d19d633442ee8228869b1ba40dd41c98dd21cd439c82830d9233cc1a68cb11aaa35fc5d88e351bc65a7c33288c7039240fc1728d8d0ab2358a2bfc735057e1bac36486e90796409489b81e08ad30b142dd43cb860e355215fc3f70e6e1ce43968735057e0ffc3118d551b0e0bde0a38145027e33cc2b48388829b1ba43768c691696312c0a68c7a857f0f2c15f86eb0d921ba41f4815905ed0afe1e581e1857e0782293c6e91519078615e80c106b6078439c872d21f5131639a863287970fdc39a800501c6036c1e5863328d912269508cb087971cdc37586e90e6a11ec4a783a58e6e1cd423d86ed0dd21bac1a6923d188e0e5c37486eb0dda03dc0108c8521ca085c1e285c8872f1ba460e4379918e4a8422e8150869b35fc6be8f8319610016851906d0dd61b2c364872d0dd2030415082a3000a1d6417bd02505ed0cfe1ff86231b0d0b0e6788d1b1ac23414066829705850cb637592991b8d0bde37486a511423632170c6e920490b0e0f6823b2246463215ac6e9031a12e2123cc810d16321a08bc11d022e0a7c0b687390e6a4a9c8bd91092d0a08cc0198247028a0ad40ca83e708450ad61fb96291d4d091e36486cf05fe35246548139118e10446a6415f84b257248574097820a025a086c105072d00fe198803e8107020c0448887059a46fc90390f502be24ea07dd56f166d032e82281c70682247a03cc6070dd60094382859f01fa0874323882f2bda45f2032c59d0c99013e2508812804b03dc0658623013622d43fb8857009e01940128079168a043c2e0896a80f3013c04d88b501ee4a12012c025009e032c07b80790e4204344bf8b4480f3009402785b90196026c29388b480cb009402785b90196026c45a80f70a4e1c8408694791689013e06586230586013c03280fb0055019638484b90196026c45f881f00321c145c9804f186207441bc837d051a0ac419d88bb111a22d43fb88b30c4601940838c4100f230f44de859d056a1bcc1238b6320ae085419f9265042208e42f585ed0d1a0e9426c42478dd60b341988a6d0b960b84182816902762604196404f804a00ac53180250e0a1bac04d88b3116a0194342824706ce0b34a5d833114da172c17b911f05c2096c1828169026e260424480c9003e013c08442f78662542c1a642478fee091c10785d50b2a28ec543864d14e1091e82b8a3a81f70ffc08940cb898a1834107802b013622d43fb802505ba415c4e88fe680cb03f412380fb05ee15fc04d88b501ee1b841e5857f013622fc40f88bd10ee22d4311824701f601942ed80f700321c142e38c31172618a430981d12bf63f5c06585930e5e1cc425684b517ea31040b286548c27009431180f714c22f7c50a45c78afe026c45a88571102188c12380fb00ca009407b93ed02264bf4537457f848e03ec032802501ee188c04d88b51102215c2bf8613078213a436085c7041e26ac06446138c4603dc618862913562fd22bfc24701f60bde012870900ca03dc7ca4247813622d43fb8025048e0324107857f01ee274417b87250cba195a17bc0f71e120bda2bfc025048e03241078f11013622d407b86e10a03225c086c7250e4204345a24247804a131404d88b50fee15fc12385008aff0094262809b116a0b0c293c0f70e121b8444b8675138212e2280c7230d7e1c8457d8a3905b10b0e31180250585091e1238367059a447c12b85cb2976140429f942c8a031a1c0b38b970d46021c319424786ce0b3488f82570b9652ec280852728ea1cc40b38687172e091c351452786ce0b3488f825729761a1c88c8b970d46021c786450186ce0b3488f825729761a1ca16931b22321cc45cb8474898b026c45a87f7003200948b3802b00f227441ebc217248a3f9c30b42c3985a02c2153c07300ea45a2072cb3716da452c2f14025aa92009400c80e51726026c45f881f116a1fdc0158b6320ae43747ed40e58e1212e407280250cfe026c45a88030fee0a9c10782c316da01a41d642c381ca009433f82a7041e04440828339011e48fc16192af0a022f2426784c48587188c94042a7813622d43fb833d013622d43fb862305ae0ce404782a6804b0094161820f0e1212e404d88b50fee184a161c527013622d43fb8025041e0cf407286230e0a02e417b86eb0b4e595410f821d00560b5c161901a85ef026c45a87f70c4603dc328869507ae2be2012c5270032039404d88bf103e03dc116857f004a1a54339914b149a19e40888ba713da0bdc08282b1292a196234ac7230d2900962bf8723045a026c45a87f70dc2225c8a58a4d20ae009460746598672157c5f58de90336099c34f80891445009611686e1112e29340888105042e00922bfc22d16da2d6c31180b916e1149e61893c10a4d0bde19c911b0afe0bda293c09b116a1fdc38484b916c6415c107822d17ea23b461b40e5813622d407b80190dc21a64038852701ca2cb432c45278d3201c4116820f013622d43fb862301ee552419e867d0a3e149a34cc0192a92))))) (q (q (q (ReplayFast.packedGroup 6 0x36601a80c78dd60b8201ac12d01be1cdc39c872d0e6a00d420d80c70712001469d813719b21bac9ab8d1f028222a467940c7825a00d420d841901be1bac0638a312239031e39c80050e6a2bc420d84191b0e58acadb84e5020a34ec067803d09320fdc2ed80c70f4e05b40748cd9029613fc0708d8b236a06e406c881281d300140a68d3a818f03a401c8cd8806b04b41fb80df0e6e1ce43968735006a0bdc2134035825a0fdc37586e9083e190406381270bb61bac94c80050e721cd409d814b006a07ec8d882a513d235dc636814e806b049c0a580e10d961b243678619093a00d20a7d6891b0904ee37590eb000a1b2c36487390dda1cd409d40c78dd21bac32090eb000a1b2c36487390dda1cd4063813ba6ae46dc78a86190aee07f4973849d244d031e37486eb01be19042ed812d07ee031c6618cb5007a001465e82eb022e32e2063c6e90dd6037c32085db025a107c1fb86ed0072439466b40398072001417580c71a2a045c69940c78072001417580c71a36045c69c40c785d604ec01c800509ca05346728d0f018e1e0c3c290170f223c5c8d68d2304da329a0a6c13b0dda0c1c17582e7022e2e4c689837519c104b60ca962900921bac24c8a3107d9037e69f80050dd61ba43768d2f01be355432486410836107c2ed8d431a9a04b4000823f2d4104b60028d2f019e14a484d8d5a822f08fc14590e327e1037e0028d2f0153092c0104005800a58a437486ed032a035429980a881ab10542068d6e815335ac2078d86810300f401d8cfe809306d42038192800b549c37587390e5a1ba4376800501be020408b80a9215a0c1c1ca8ce705ea0cec1ad8149020a053c02480d5047a30e206ac30707ee112c5cb814d1a92107406a8d4326e234fa024c081060e02a406f87390e5a0e5417a814906b6045c02480df01020c1c67380a90e721cb41ca8b1d05ea333c0d0800502920d6c1fb87370dd61b2c39a86cd03c20c5c2ed85f90bfe08cc6ad8d43025a36f42828d4d1aa2107c2508ac708ea0ec446490ce8093053c39b86e90dda1cd4024848b1a7e08f475d414f809a43fa054c0a9010200143758316829b0c1c6a68ae319f502a60a685db01020fdc0a780a9015a030c1968001045633ea0a7c15101be053408b873901021cb41ca80050bb6053c8ba848107d2339c69f8d491a8603548d1414f8e721cb41ca86cb0d92053c20e8a8b0842339c6a48d43199e377c6a8415181be1ce4040872d029a0e5400286eb0d961b2437480e3083e385c88a814e829b0c1c040412fa346357208bc08101be1ce439682a121f50206002814d053e45ec37480df0c360fdc39b86eb0d961ce439686ed0e6a03dc32082c1221217e4061811702a2099487f866b01023c4411782e5025e1a3c0b54117853e4424851917b15c6045c0fa8291045f32a41178d4885230b941758145198233ac2ee8cd0845f4c1c69f41f59ac20b946a64117898a083c37482b10dd60cec08b81f5243e086a0fac7370e6a11fc0644117853e1cdc39c81170f41054666f8cfb1a06328468582eb05ca38d46648cfd207e06842ac414d87ee00140a6815103ea1bb437486eb0c820b042ed80c3045e0a448728d0485232b8c14e422f856205440a686c90e6e001488486e90dd6190437680f7004a45ec36786df0e6a1074adc847f226a0cec1b395f916f63e345d841f58dda03dc01286e90c361bac3678739041e09943208319271e53dc0b5c6eb0dd21b7c5bd872b00861ffc59f905716e50546002814d22f6037c1fb86eb0dd2190416091090bb6030c8f7815104ca1bac875822f02d6347469581f5195d08be68c8d27195a07d60fa8291045e38d20b5c16b0b12327c9838cec82d7121c37680f7166e30c40b58c9f2542117c1bc416b834a05ac2d088c719460a44652416b8dda05b40878f15197232ec53990d70f050546376814d058203dc8f7910922f6037c1fb816b19be341c6818ca10b124a844638b371862117422f815082d7053416080c30dd2001437586410bb64424851906d01be0fdc36586c915c60a7454586ab060605aa14ec22b1a3505ae06186c90d9e1ce437486ed2b4a0bf4adc8305026204dc99b816b0586368441f414d8e721b3c150829d064a0a8c364872d0eb21b2c39a95c9017e41b4002861b0e6e1bac37486ed0d9a190470b861907ce03dc2c083050262053434b868f02d61de20a6c2a30d921cb415087590dd21ce4367829d064a1b2c39a95c916fa0ac437586df271e2ec47c68ba9056a010a06fc0df20d60a8414f86c90d9e433206fc1e507060e2c1fb87370dd61b3c39c872d0dda1cd406f8cfb04e643ac2148f15195224a428a88c702e6336a06fc38307161b243678ae32c863532002c0df029a00120bac7370e721cb439a8cf319623554463814502ea0e220e4c6152049001600283cb01be1cdc37586e90d9a4094a5381c9094612a42a141c983c200160e482bf000907261fb87370e721cb439a81c90c460f2c6aa82bf05ee0cfa15fc6cb0e6a572416041c981be0536071842481bf0fdc3658735057e57242bf906d214622c406080db01be188c6588d7f091211746b740df8d961cd415f95c90afe41b485180c111620fdc06d80df01861b2c39a83a50392378c10782650cd65164b4791ef029a33cc6588d7f1a5a347c6c58e35052200443c1414d81b6) (ReplayFast.packedGroup 6 0xee01c85db001e1bac36586c90dd2183c32483f7007601046b8803d0cc220b441a87910f1a464c0398cb30a26342a020c485000a003cb1d80390bb601048d18d3e8083121417282eb0082468c6694041890a04bc1478485035a05942e785370bbe17d43bb8d6d10de112c1ce8d6709425a94348403b800a58ec6c0909b1ad100e601a85db001e001469d8d370bfe17e40688d351a7a100c69782e505d634c4666829b035a17d46994035801e001439b86eb0e6a02a469b80390a2634cc23f8035194d00e600280a908f633e201ac45d0c460e5a007c039006a003c002803b1a7233e469982490b7e1bac37486ed15a900ee0548034807300d437586e91bc200d430d800f000a1b2c36486cf0e721cd4366841900720104024849d00760a1413e80dd00be234c8ee405f8d921b3c39c872d0eb651341b493c88093106401a861b0dd61b2c36486e90091010620c80350c361bac36586c90dd20104024c60f2049010620c8039006a26b430d800f000a1b3c39c873515560ab401d8041289a0a1413e80dd040601b4302404189361cdc366905502524a2a01dc0c7006900e601a861b0dd61b2c36486e9039100d602483f70072107c0078081000a34ec68480730f0620ac12280cf083235e401a803b1556549c6c68f7b1a3e0aac4f4834301ba05d201dc419083e35e46b7839f07ee362c24883db0a0a336409f8d5480731b2c36486cf0d9a00e424b849b23b900e6024800f0dd61ba401c8d871a0a106c01d8640807301241fb8035001e001401c80410102025402f80d5019a1e0c0308cf927e233d2030c3f7000a01cc687823b00c10336002882b202e033406f8245019e01ccaff878b06363432066c00519f233d467b823f205d017e1fb80d90f0620ac80b805f07ee001406680df9a6a343c699839f047604aa066c3f7048a57fc08b8d15073e24341ee8d1d092610846904095801e012401a8039008202041fb809505ca035406c87831056339c0668d431a7e468c48684931aa210846ad40d9800a40c4672807319bd03560708a46812b001439c873504f901ce12282c680bf0fdc6808cff073e24341ee8d07092610846854041807201241fb8035001e001420d8d3b1a12020412280cf00be1e0c3c287ab202e1e44aff8d1f00e634b404a864b1c7601046c686531af901ce15580050e721cd403980dd050901ce039834322ea0e146c58cd91d463372020c005083634ec5f7968308960104658403980920fdc01a800f000a1cdc39c872d0e6a176c01c841b2b6e34ec6848081048a033c02f8785104a378c1fa8d7d003e0e7406a838909ca0f242258457196203740489027140209f206acd7d0e6e1bb4366902d02da23a465881830a9100e602484270bb600e2024c6eb0dd2012432480d51b0d01260ca8035001e001439b86eb0dd21bb439a86491a76342412280cf009235bc3498769219657d473085db0932001469d87830f0a405c3c895ff0082347c65882ab0c1603747398d8d018235f4147819d237900d606c80350bb6001436586c901be04dc1fb8419083e18546bc94a71ade34ec156839f048a033c8c687830f1620ac3f883dd1c8212446be8d8b00ea27a40748cf2826f037c06c96291aaa001469d8d63051a051c6798375056d045e0028d352bfe345a06fc0d9001e1bac37492771a11036601a85db001e001406c80df07ee04dc67c8d091a02020467f839f02761e0c41583dd0926342c2fc811719e904ee002916319f104de01a80d901be2b8c01d406187ee0182096c245004100ee1fb85db000a361c69c8d75007609140678d6b00be0e7c3c1882b202e0f742498d890bf2346c095c1ed2659037e06c86eb0dd2037c3248d8681bf065420684051ac9036600780d90dd61ba420d864881b334245718d8681ab03540ca40358e5a1b2406c875b001e001437587390dd21cd414280dd12fa00d406f8195099618fc24c81b481bf1cb436480d90eb61a9400786eb0dd20fdc32080051a7634246b18d8b1b1a033c122803b051a06c424a838681b31cdc36695f30936003c0028081007235bc69d8d09019e091406c80e1222e27a426483f70896017c3c1878510421e444128041196225f46be83a10792037c20c8e651af1037e00287370e721cb439a8d8709ca0e240c48f9702820e4a06cc005007234ec0078d09048a033c6b1808119e6037c06c805f07ee4522074c0051a7641ec6b140df800a34ec12280cf0092017c06cc78b0fe241ea01cc6eb0dd2190201ac6cb0e6a203c334400f8072003c08280350c3604b406f80050e6e1bac39c86e90dda1cd40fd90ff0a2648f48d882a50c46311c087852715ae1e840a38499084d00e60078035025a037c37586e901b2409409f83f70bb600e206cc6c90d9e0c140078105006a26b430d812d0d961b2406c86150c221064466400f806a1bac3749025006a04b406f80050dd21bb40748419001e439469c400f81be04b41fb803501d2106409d814b028204dc36586c90c3618442ed89ad0dd6033c1258edd0f061e2c80b87f1057229d406780050e721cd41408d291a1a332c67180dd2bd60ecc0d0800f1a4a04ac4eb84ff1a55052e2ed8005197a330c65c803d022d04ee00286eb0c164d5c6638cbd19860a3c35740e98c36001436586c90dd2109c30a8145028e0b943118307197a32dc66083751761)) (q (ReplayFast.packedGroup 6 0x84ca91867516f1084e04d88b50fee00ac82b8217010216e49dc85e2810316e4040829125da023411040178ac257d400b4081853a02041a9829d147a0a74040829d0c9600ac01280af032a026c45a88570fee188c10983c104a20484b208a211422092c507421397262d8c012802b013622d43fb862320ae491410980c715a10a7605787090b7219240158623060e063475940af815e0a7214acacb2342286a057c29f0d0e58840128029052a259c3f68291015d0a7e14e956d2c420a54015809b116a1fdc1eb8020853b0a54b10802b013622d442b87f71102188c010821727362a2414bc25118810a56b1081f7804a1c240fb923f03ca0a2a0fbc02b013607dc45a4203842e2a82057c0af0aba4b2c80389f924020f3c094919d1fca1b4405f820306090a4612e834a85171d940b242899452225a128c5c10aae2762125c213018d08aeb178a2e8367143c29692550329046e6d58041841e025a01dc12f044100d61448035186e3164b108195008231f41ea86fb0b3a00ec2b08687146631ac39084d503662a0408d8c850c7e002c6d192db0d12091c327942d0b9614fc7b2411b98fa074c1d3811b0d4a091c86f8e971ee24894409411b838e59648b94041859a13540a6813b0c6900ee7888c0f127e32143118c590e4231ac2a892c0806b0a2419882cd006a00ec1fb8c310ee230f42ce8d97188e188c04d80250de622d445d88b318924bbc449888d1eea230c75b92470bd20cec33b90850c3e447a01dc289006a00ec3428721059a010408d8639177d046e1d386a525de1c04166830b27be077c79f404181ee0cc46238623004a2f549d787652222412a01dc195006a074c62380fd003230f4977859d1b4630a201ac685021a00ecb10803506a2074c32395ed1e2500d6b39810d05163d6c166855b006a1c04a5f8251128e08aa01ac6852ce60cc499a8041006900eeb39810d05163d6c34295c5007613dc34281d306a257144c48a5880771a14ae29673021a0a2c7ad8331059a00847f4803b02363a7427b864682370b34380852b032a077c9a48e9d0e2a092a01dc6852b8a59cc086828b1eb6428c01d83a704a2112455a87312366388a01dc10d05620a2c19896731eb6046c01d90a6823708b4afc811b04350a3619894c921310a2e3428331059a0a2a144c331059a32046208685021a0a24145c21d04b6544c92089fe851359cc7ad828b037e58841288105192612e41b1828885170434145852b1916318c0ca83d5059a1c040ef8c17098649ec1858f36851759cc64984b9045a083c10f8289020a156c99e95dd00650a26a03809a84a314bc7f8410dace60b343108bbe813b59cc1288675013a043449f8c40821b59cc12886750662027463a81d31f6e1ca418588cb032a0f0428e8b4504c22a24973877f04ae083c08693ce84c31ca43398667021e22b40f6c20f0801027633a85b92ce60944198938f013622d43fb809d18820094130877f041e15943398409020a48fc0f281ec813b59cc26a814d013a29e2130c6751512026c45a85b90e4a46849d04251800e221c8618087237d092e75a8ea080d3415c7ed820f00d100160029388848700142d84209800a0822119c00505d908be00282ba845700144c0420b800a2bda101c0051c2908060028a2483eb00144c341ed800a4f420f0c0052625077e00283d2839300147b041b9800a4d320dac005258906c600289a0835b001480d419d800a453a0c9c0052d6d06260028766830700141bf417d800a1daa0bac005232105ae0028ede82cb00147c44155800a36ba0a8c0052b09053e002946e829b00146ca414b800a47a20a0c005071904fe00283aa827700149294137800a3eca097c005040104ae0028740822f001436e40e98d0259cc443825f07be275c99840dfa0c2517a06cc47d0932543206acf5f262903460f784b8819b1114586408381060c0a063d05f117e207c4598f75116a200cae88fc9208a4de4839804503560a540698495101902a63c88462813f0ccc0ef9430812f025c4c7409587820652040ce870662097c18194c9221101ce311817d27a63842036c7050fcd018633a815480bf16d4130809e80930a5c1cc916e808313541988685266a00ec2ad8293075e05a473c897b131100ee9c3964f006a16a450640358eca001419882cd0e0a53dc10586dc801f214c25840058042010401d8035001e012439a80050e721bac8d881eb0dd2092c11f8d191a3e343432483f70512347c2ed86eb0dd21bb468a958f0f061e343f0882b10a60944330864b1a2e17dc20e8d211a363a6425d83ff188e321452d8c648093010400286eb006a00ec00786e91a46343cb1d82431a761924699803d07ee176c02e8783202e3c5a020c00f000a0104136805f1a6e329c0248d3280bf0084020826d006a003c11f8d1919463454024c45d08164a82020c03500420104122823f19e901060028cf90476343a01dc035000a1bac3748641204a34ec68f8039847e008201ac0050e721cd401a929704fa001437587390e6a07ec8d84035807600e401a800f0dd617fc3058d7f1b1a00841228d551a12448428982e505d635bc6588d630082336201dc039006a003c37586e9007635cc6bc85f90c9235ec1fb8021048a350c680851305ca0bac6b28cab1abe3354020c45d035a14da01dc035001e00ec2fc96450c01) (q (ReplayFast.packedGroup 6 0x1b8444b855d02962df2039c685045a083c04d88b50dc21874280854d029628d2023c7090eca244a01ac09b116a1fdc384816f019612e40ab8baf006a19dc5a88b8f00e601c40238b9282af026c45a87f7019605bc01a815700e208b4107867c82af05bc06580350e1212e404d88bf103e22d440187f7008e055c1018f9d00e63122101c16f019600d4101404782de032c01a87090972137c125804702233f740888b6c806b1c2425c8765002e0cc401a821312260862125d0d9151d086633b87090eca08648888c088433137c311851f2222148a109cc751b26244c54440b9817203da0abc1570055011e311905f116a200c3fb9605058a2a240238a42840740dc05c8b6282af28ec0398a6281a3034405c80ca81a3032c116820f01a1032e0658156835b13b45af40cb819606b400b87091502080c6c984b8840706b406580171502154c0b7862320be22fc40f88bd10ee1c2401a8c3716e23fd41ff90df174e1634b1084ad032a19241838ddc8197032caa680cb02ae188c00b802b16e207de82f88b510061fdcabc80692329055e0b78017190d032e065809b117e207c45a88030fee005c59e8ba700d207c416693db02c60ceca1d9144819705bc00b8c8702ae3c4419c809b116a200c3fb8623002e157c59e8c0f019623940f88555006907c600b8b70808f011c18941ad802e31aa0b7c02502de02e4116820f004a0346311870901a105be00b802507fe137c311802b18b200d437a8b7123723faa0abc017174d01ce82b820f00e503c613185d28173588438480fd0c8e1332039c0730459005e00b867900564f7401040af8d0209f40ab82828103164411e4061888a018a022c13b0401008e8b08116802f005c011804500c20324311809b041e22d4440939b171e55b460b4061808a008c00b954d171d0116022801716b6307c0158ef500410116011801700322e3a011c045002e2d6c0118623002e16e44e88f11005627bc1079549019101160158623002e2ff460486f50a3206348554023802e307c022862320be22cc7ba88b51006008c00b8b5b124200aa022c6f1002e16e40228f11182e166401591030041011600b888706762ff44c98c088047188c01180af01720114011801700c22d6c38f8681013622cc7ba88b51102188c00b888704be0cec3ec88b90192083c2e284b32342294a030c0b9004a02040228023013622fc40f88b50c46005c2218b5d00c20b340788de71172295a078c9c704e902e60128023002e02e4078871f20f903c607b80170b723c4433140b9813622d4440862304fe1ad435d80f08103008c31180af002e08f400b8623013622d44408023010216e47888045041e09d49cd8b592a9a29447098b448103008c00b80452ada188c5ad956d01722db2022c04501ee0c3c04d88b50fee005c2dc8081232a1972040c09b116a1b846f940458e46008c04d88b50fee009400b86e1008a110c44b85551632415c10b8ac280c300945d940458046188c0578061002e02043948b8f0d02026c45f881f11663dd445a88031102188c00b93792b6241cc02283fb0ace071c15886890b8a18c410785b701910206391809b117e207c4598f75116a1fdc00b85b90dc22e3c9bc95b120e6011444b849501a606941478441248a2932030c7230046026c45b80170b721b84788806101021bc40788c1710fa188c04d88b511024bec1dd83c727361bc44598017096e07c41658b8f013622fc40f88b31eea4de4ad89073008a125406981a5051e1362078c09b116a0f1459a80f08103005c01286230046020460d80af8aaa2d52040c017004a188c04d88b51102008c2dc8f110e461fdc37092fb2c92225c2738fdb1631018600b85b91e22018404d88b5168a03dc2f14061813622d44408623002e05ba011c01717ea005c012809b117e207c4598f75116a224c4408623010202bc45c8c4118924e6c030820f187a1c1c10682cd2ce60ce42af954d02c6008c95b81ad17260ceca1d8468815f026c45a8025166623b46184081802e0324107862304ea026c45a80170dc219e4b1f8288802f005c012824b010202bc0ca802b013622d442b87f70c4616e437081f70426080c33a82972779084e012809b116e1b84290955b10fa19d462041f7802e07da101d2f12ab6225a00bc561040602bc109802b013622d400b820f2372185a00bc68704060cc42b082cd2ce602bc31185b90e120a14887808d04b620bc00b8ff1141a065409d814514660862125c203059a0cc4b3980af032a00ac31186870b721c24394854d13de083c07b824b050a443c046825b105e005c7f882510276051474d821884a31a1c1988285011a443c12d80172ce62832125c0f70a9a080c05782138d0e052c1988709049609a4109424b8bc211fc24b908c843318fc1e64213a9ee49043b24203815e0654015809b116a224c3fb88810c46084c394859b13de083c10c82030b32170c12582511c960b7c082842b10460b62128c24b0406026c45a8881015e065497e8b628497026c45a821300561fdc7ed81051c9603da101c02b0426188c39489ef013622d4b2f87270102200c3fb8203052a026c45a87f70056092c8dc8fda849702045bc420380d2080a109c24b04260204631424b81364a1445a42138426026c45a8857015e06549f6851b010200ac3928e371659084e040809b116a) (ReplayFast.packedGroup 6 0x6ea128c0131699092e0098864848f004c646423d80260dea116c01315d908860098b128437004c5f6421980264f9a10ac0131601084e009892e8423004c90f420380264d0a100c013170507de0098fb083e7004c45041f180262c120f7c013192d06e6009938e835b004c7d0418b8026281a0bac01318c905be0098bb082bf004c5fb415780262ffa094c0131721048e0098c1c822b004c60541138026287a088c01314a903f60098a7c81e3004c54640e58026324a06fc01315bd034e0098c76819b004c64c40cb80263082064c0131895031e0098b7e8173004c5a540b18026291204dc013152102060098ac080f3004c56d40518026299201fc013188d00d600995f8805b004c292402b8026311c5d88c770972086c1308a8c804b1a0cae240198642511a00bc24718f900561668116802700ac00b803f00e208b410e820f006a1a040128019002630bcabc4013806a00fc00c801700e208b410e85a70c0e595402880151f72095401a8681007e46240098709002e1d94038801500a2130c32383e3060e3d3200cc025005a0064028803f002e01c4116820f2af22d8a012c017007e01c4116820f002601445c090570ffe22fc00c8017007e01c4116821d006a1a040098015004253448288c2f187d006638484b9013622d400b87f700a200fc038822d041e0cf428f80df020a087401a85a70c0e0ce40098beb12aa03342c040178032004c028803f002a005c3849025190e2dc40fb84b8803300fc2af801700a200fc19c8013002a1c248128c8716e212e45d394d10682411421788b4802700fc01280130dae554a009c03f067200d434080250ac6004c08e808902be01843d04013806a00fc012801906724e9c0408079002a1c2432387050d024624010811f0026135401d401386721a0405789ff1d3a09a400940798d021c242d3807881030094a81803e80a300fc45c8034807f188c01580810192083c0f780810192083c028802b006a1a0400a8025007e02c405c94d1116a1fdc82b8110817300d4340801500a2009401f80810192083c015873d1f722b143eb40b1806a1a0400a8051004a00fc04080c9041e00ac81d802529a222d495c8b62810300d43ce8051806a014401280812c42026c00b8019077a22f443b8c6b15022e9c88295fa8103026c45a87f7006a01444e8802b019241fc0f8406781a60452028c051006a005c04d956d116a0ee405c8067298a195a033c0350d02005c00a87092c4215840ca86451466019c62c801707aa31f2033c623060e3cf2028c02b002e188c033805101022a0c61d91c10225014604d88b510ae00ac00b8051016228dc78d8b668163026c02888b50fee00ac00b8fdb2c0a31440638a4080cf026c45e8877116a1fdc3118017002a315c01580350c961c2405883b9019603945d28a41169e2e6482b820f031658840ca88c1173e4b6c03385530ad6460c4c9867b241e4bcc14d850281cb026c00b802b018e13b45b840c7813622d43fb8623005600d43258021002e28dc82b8211018d032e0158015002e1c2463f8a8316ea2eac62e8fdb20ae041410780c92c42496c0ca864507e2146c1ea8f3d1eda051c63781d11d2902c600b8c87010300d4443833b0662097c04d88bf103e005c340901d0d1218c48d882b106ee2e9a028c01718762e4c58f81ad14b9005601a8051000e005436d80fd0102032c0588561025102c631180170e122f3c0588709059e05943b28a6b04424df4846877e819716b415386db087a259c100408181fa00d438480252c420342028c015059a026c45a87f701fa005c040823d041e0d740284081802a0b3407e8017013622d404080cb0772195c19c80350d021c243b281b8819700541668081013622d407e8017006a455416786db004a2dc439186570ac61fdc3708723112e293409191df1fb5020600a82d1059e1b6c07e8035002e1c242a680f7298a020434091890eca048c9c84015806a16b4383809b116a03f400b80cb08aa03dc61680f102160054072410b8662028412f8174802b00d42d68707022e133c04d88b510ae1fdc459862301fa176c3258021002e055c378856b184a2d9c5958bfb09d613a410a9265021655e41db81f30029055e01280fd002e0ee442b87f70bb600d432580210dc230ec6098b7518ba2d0427584e9058a085437a810b20ae0edc4558211002b168c00a40f1806a032c07e809b0b5a1c1c08b868108aa009407b8017185a137407885410a72481c45a80e5002e481c1dc8681117a21dc4598f75116a163c0e38c87270a1a243188ec30cae0ce423440f191663dd400b91a90d124e1464340cb806a16b438380fd23d6032a068c6490a15032e8a880b9802e459a039c5ad054e02ac05d82590d3500d60688034808f47ec5314035819603f40398047006a490494b835101960084183805b05f60ffc05c8265072204f478240b98e1203c4064407381720ffc03940b9806a026c45a80f702de2df437080cb112e412c5ee802b0fee2d8c4de9057041e03f401a80b9019501ce0b780cb006a026c45a80470056188c0898b7d0fee03dc03986831476415c107833517ba4abc07e80b98baa39e4183813108d901ce37083e1112d011e01a816f019603dcaa68b7d013622d43fb86e100e208b4107867d112d00d6384816f01961d943428035008e01cc05c809b116a)))) (q (q (ReplayFast.packedGroup 6 0x279c344802b1bc21d7429e84f68037009401485cb0e0a006c080812900750096198967703a655b40438091004a42b403f402583a60cc4b3b80248123074c19896770122009617780248123021c086924104b60d52046c4d50b21021e0e9956d2482095c12d8351066259dc2ec8307252e021c17d80250ab60994a6192052bba25b2043c30703a60d4492082572ada17640f986a5009e0cc4b3b929705f60004098802504ca3c547048093022501fe01487072482083c027825b06a20b340f781d106620c1c17f813100fe087c12a81b90056010a03fc96d09b6082a012c029004a059ca4440258052013c1988025015602fc15e8257026a3a1c13e910f04f61b6c39d8091003e112403bc5810a850096166802909721b9c02781d10662033438f956d01ca03c4069807704aa1a14012803524420a5c44888d7248e091c8268175042a0982012c6850662157401288d500fe060c6e390a5086e09a48cd407f8aba0cc41428109010e05a426e80c1086e152203bc04f03a21c7c25c80e50cea1b9c39587ff0042085c3f182dd056e588412540518ab6276a022c05117264204618402981da0b34903802906060114079804d0205011607680292186097c19894c90606083c44382cd240e1a040578255009e074402282e92146455c2a0812f002a16b481284b906aa10fc04d82110e3e1f6a022c0ed0052430c12f8331299212e4022906b0291011607680290606083c86182cd0662221c34080af04aa013c0e882f903b23f0c108810b0b5a19048128d570fb500a607682cd04be0cc44438681005202bc027807701fa0114046807f042246fc06480e9189e1114158866d093a0d940588d531a8233a46a58d831a8d011607680fd059a481c12f833129921a040148103020203e4022846d1ec5040e166920704be0cc4a648681005224ec2358f630a82011207ec0ed059a481c340802902d20b3412f888705d21a04085893b00960a32076c0af037207bc12a86e3009e0744078816f019a225c43984b901fa086407680d281fb05bc02780f102ea588416880d2815f12e407e80af019903f601f804f01e203340ba81f70222034a057c04f0dce1c7c0e88331052603940578897118a0b3408688d71116491c12340af806a1d94853409f9e3a0b0c78f409d9baa39640b98e04811f3cac1618f3680c7157c0c5804f018e12e419c80d3005a09640ba806329ba00fc2f2810504ce06640ee8bc9011e1a7c10884452405018e2af815d018215f422291f500c5026607e8567107e163204bc55f006a05bc04b824d04be031c2ad870509721cc4078809906761d6c2b3803f2c0a1ff443b80d321ca57ea04cc24b0451020e3828082812f00d4108873f012e169c05740978422087c3828035228e169c0c58539088e020e5da8116809f0ccca7d804e80f3157c2be8574809f0ccc0b1804f0d0e023c0c48765071e2bc4041404f82c652242af816306661d940a5807906520c9c13886db032e1524027854480f301e412a80970426157c0b180cd06660cec04c825b04e20c740cb8199036e027c9bd85490b02136c26e809c813f03942158fff048e1c1c0f092a5089255c404ec11d1f5102660b1915c812f157c0b1833304be4494117832900ea1114277876481071594047809f02c6451408181e70132030421b937a80f35524aa683330abe1d9446a40738e86031c0dd816f0fba12e2015c03f247a0954069817b02ea00ac12580fe808336ac063402ba04a00ac0ba8919019a1be410d803f09a2095487280f7247a1c1c371954d018e0b1403c80730ad100ae8728255204a010406383310106080c04e85bd012e0ac40154083a04a1c1c02080c7059a0a2c07b803f247a0954232810f01e2025c09183c526b20b94267820f02c6157c0a785450a92020c952428b8e4203942d6810a812f025c145404181ee00fc91e90250e0e1c8c162816f00f201cca2b8dab008203c2039c68704aa26b430d81b90b7a01cc89b92b5020a092c5e4923e812f03dc01f923d204a5524063816f00f21a1c04b820f1b560bde0dc843f110501e639182550dc608440918dab10fa0f1410b885926c601e2176c0bd015a02cc67742eb9dc606a2173cf3305863cfa0e2c2c31c05044e0e2811285cb1b8c1a342e184aa085c25c42df8572008216dc2bf1e990b462b5829d2bf50b3e34e84450afa1d5a02ec3f700b90b2e1fb83dc832b12d40ca42c7895e0652161c3fd03290afe201819480af015c0ca405980b2065215dc40703290ae63138194856f18b40ca42b5876a0652153c3c303290a962078194854710440ca429f87aa065214ec51703290a5e373964a852b18ec1ac4291acaa16ca041d673010509fe288827e80ab153c02a42898e86435213fc54f163509d61838c6082531694383801481db420407688888223043c9bb40b98252045408887bf059a172c99d920703de0cec05c4263923a1694b3e8ee302a206fa0e8c0f10aa6034a009c01303a2044a009c1d1032a18b40099462845b0efc0ca42219cfa1c5474840eb81d606520f8c12f0b2105ee2dc818d24790326a408f0e81634f8c07b833b059a0cac3958f8d02a61f2c05881f102f502e609481151112044204dc0b9019608b404d8221019219e416d4261862a0652115c7f7100601a2009c013045509560098c84838b004c0e241bb8026) (q (ReplayFast.packedGroup 6 0x28cc79e801b15323efa00dc175008a004c01696210c7e002c2b0868714663cf400380d303ee0a7474a81471ed9004e381802d008a588400d801301a20392009c64b008a00b42b0801309aa07c40da401b808a1a1c17b801a807f001c0b7401b84aa004c0e884b9031a0102009c175008a1a1c0168561000e588403f804f097200fc07281b900be095437181d10e42225c4398bc501a60a7400d820d1bc219240b7806b23763cf400981471d2901ae00381d1005a588412a8de102de419c00983f90b25017e00382550dc60744390887d1f8e226444288c5102a16640169621048e002c9b2806b28c60ad4153816f01a605d40788889053e1bec08384e10bd900fe022802d0ac227ec02f808c800f00b401f8006811300c4120408389aa156c7118ec5236500d601685612c421a1c5e28e4b00fe18945064023819a05d413080d2800f00940038685000e19cc01184b904a200d2011c687000f00b400384d5004501ce29684fa800f001c039854d0972084401ac0830081008e0038023042a276c0164023805a00d40038307004613540a6855b00e616440418eae804713542ad870709864a2c2638a1709f2388c4388075092e48c40bf84f3250e2e2c1c8841900460bc4af4408385c20082039c03525d6512c003803525d616942e88307042a130c01a81a71f463d7c2fb80e5260a048c1368dd2800f00d4383802d0ac2588400385a5123a01fc18381a704c6593c14884d7086a3a9492684ca80cb3cb41618f38800f12e40169621006a596c039800700c901ce0e88de104aa03945ef802080d3032c0ab8261022901962b084d5087e46cc9ca4063845a4d9202ac55b1c4900d601a80650d0a091c32382df1b2201540314065ac4200b2031c4c3042a3da4030c29f02e90156266802c806b00b401a803f808a15840d84035819a00d40e8871f048e409432084b904aa165c016817501a600842b5817905c2279c09186730ac25884519829f1d723cf47b7814100624a3476040358e3e409425c8255005a034c01081792cb6048a018c0bb1fc500b60c58031006a0cbc01690ad019900b601a804f01a603dc01f86e5005a1c7c457885d02ea092c91c40358972031c01f803501e21c8c0168fee806b031c39180f7006a00fc372802d0e561ffc4058069097100d601f802d008a0334069805502e900c625c803101e205bc0e8802d043250aca7080c70052034c60693ca806300b40b78031019a011407b84b9009e046c0634031897205bc3a1871f007e1b94016804f018e06ec01881230aaa23144578dab10ba083c03240318fba031a016c02d006a084414980c700c2083c25c82c505ae1ff442e8877005a034c0918031019a00fc394817521ca4d8c2b58c5480c300b401a860d042100b6016867300e6029c039802d04aa19d4072806100e605bc25c803f01a605d42f28105049648fc11581c703c6206403189b306f901ce03980c7005a05d412a867501ca45440444073804a00a2038c0c701a605bc03981f7069d00b603887290ce600fc0ba802d01a603c404180c7035a00940b784b9049648e40f680fe810701c401680d3010605d2044c0d3010700fc04184b880e301c4b2a8673007e1fb407880c7097215742d395e32c0a1fd421f90430cde093412e91cd02a64bfc2a484dd0065020e10c85e4808b01143918031024612e412886e7058a4b7443e88c5041e21640418065807e05d487280e726c60954216860d1f8203940328246810712e4022825100621c8c16291b91f9d011603080c7004a013c0e884b9006201142e5815329c203c40fb8176808b01140728105009e12e40e886e70e4200c44578877024603c4069816f03664872022c04f01ca092c19894f7049a172c0a98367009e12e4373803103a21c8439587ff115e21dc42e870501723f3c022865b0d864ed4344920d08ae11343ae8d9f013101864e880c68063062c10880350b4e00c406380a12cae111c1754031897219cc01881370abe156c078809b007d00c625c80d300c200c4048803e80630c3c0188097006a08442d3818b09aa381c057808302fe4bfa018c0310972018404b80d3006a08440c580890122047c01f403180c2034c25c80f1012200c2030c097006a084425c818b020a018404480f1021e00c2044c3390111018608280350422169c03084b9031602bc0558218815f025c108818b08b502ae0f181dd17924e8c974408984ce37a40cd816102ba4e8c04492030c6202d2018c035042200c405582c50526031a018c0350422169c0c5867302be13542ad8977010613542ad85a712ee00c4af684470c4a370c06a40ab81a608440c5803f09aa156c18f816f08b613cc08282d90ffa21dc0d9409b821e034c048c5e502e9021e8d881fb249101fe7d1803b08e901f6185807d00fe3cf41618f3080ff37b4398872f061600ec7a684c11e6101f603f830b054a01f4795407f9bda1cc4397830b057600ec1528f2680770364261402b85760b6a00fc1c51c01006e00d870106621d7c1d385cb29ee0d9c304931b046617bc6f6401b80360cc4012802929ee096c126804f06ce172c4e887052cee0b3494b8305026200ac00f8a31027e078426d8e790761006e1988025005253dc12d824d009e0d9c2e589d12cee0b3400d802b09b604ea015c0e50e421c140e8820f1dc609540dc859905c6) (ReplayFast.packedGroup 6 0x3e6c46586810d4a3d3c00b8217244500ae00d89fe8053001c009863d253228c4875802905a600cc0f581fd03f63bac01080070036004c2988f9b1cb2534c781906d04e641e46ea8f21018a00dc12790c500b900a600380130a623d2472c804b009a3cac6ea809d1c0a03142bc4013811e006c0148001002612042528f4b1e5600f4015857b21463c0a015c051035e069402f40138056004c1f9808e805700ac51883ed034d017e715813d1d0100a6015802900ab001c03e85ff034d00a694680bf005100ae003801b00aa0b54010805f1e06428c1f98f37274a00ac000800700aa0b5402f8f030d0a30ca02fc021048a3aba02aceaf00aa04b47814055803601546ea80db00424e94834800080ab3abc02a8249274a3d3400086430bfe023a02ac00700a214bc02a844b165101467a4826f1e55013e003850f01d61c5411082c31cf5011e2978006808b0a7c633403f80e6276a013cb030037001c1868021000e018c013804500be01447f0850f007e074c96f861b00e201a400d8195058e011c0368fdb05b22d8c5bb8b810d720a7c2b5804e80db001c013804500be3f84287803f0ff61fd43fe888d1eea218442e9239187a4f7c6248b630df615ac7ac874b0a0e1dbc2868299069203bc2694047800e009c023806300e201b401f80f71fc2143c03f87fd10ba30a403d84ea8037001c013806d25be018c7f0850f0036075a03fc00700c601440e98fdb16d101ee0038027008a01447f0850f0d8a3014216801b1c0a0fe45fe8e030d0600962ae8a328037001c0138045004a00fc816801a80d3001c0e9803f01ee3f842878c3100d20eb2038c00703a600fc07b80251fc2143c0388c3103fe29a2038c00703a60094538803f004a014451d85e514c5018e022802501022a1c0038081008e009c031800703a60cd401f8027004a01443738fe10a1e01c403d8a7b14c63f9c37c84d10ad60a7c38f82c500fe141c20b8863041e411c455408180a2043c003803f1862011c3428335004e018c022802500a201c403d8c3d27be074c03f8417041e02047c08310810308ec000407f800e15ac7f0850f0ff61fd44468f7510c21dbc3a58223067609d2031c045004a014401f82b9282630f2023c045062e018a022c007004a014401f8aaf25ea4b8430d8021008a03dc6188a7b18d602540e74045800e011c970861b25ea2abc022803f01ee0084028807f18b202540e5407f800e01442f280ff03a6002a022c007007e03dc01092e10c364bd402f8051189230dc38f8044808f001c970861b25ea2abc01f80f7004a0144010807b0e3e011c61b8045842e1f6c5ef9399008a3102023c00700e200fc01080f700a23f84287810f09a22a0410b809504fe011c6d2868910be2a243ff83d9082d01ee02f802500a200fc624810f151d01c601f805114e2043c614406d800e130c19a868724661574261406b9d5a0b0c755405f80d601c402f818f00d901c603d910700de01d423b899e80db01b4003803f00a201c408789bd061101b6003807b066a01c40368fbd0dfa00947f0850f0ec601fc4c5839506c2075c74092311cb205c46ea806f1b8e0564047407f800e01ec7f081431c0901ee0038fbd1fc2107c3dc836b061101c6003802512160c22035c02514f6001c028803f00da2db461880f71fc2143c087960500d31ff442e84eb09a2314a016c2cf0059018637b86f918bd00960f2802480af15ac63940558d263caa012c06100be130c010800700be0cdc3b1839b004a015402b805904e637540b681a71e563e8c0318dd31e8208c403d83a11e9e1e3c247845280ab001c19b876307360094139805f072a0a840b68fe100c6015409c933680c74b7c0034055800e069c7d18763264208c400080552292450c23c8a3080ab01642608e7b1e5238a47998f2f091e068414c85890c05009600383370ec60e6c012827700a9009619b9337020a00940318007066e1d8c1cd826b00a9018e003805f00c2130c25e83370ec60e6c1ca833b00a20a0c340935f02a606f46e381a7255a129c24f83e31ba64c145ac4055800e1d8c0fa4051800e009c02a806300a210b458b4063800e0c3402a84c3166e55bc7954061800e1d8c0b2405f804e001a02ac6b7000d014601f8b22809f130442a40458aba0fba020c03d200100fe5838006806b2274003402daa1e130a014c3f3034d008e7cc9149034d006e1f881a68027001c4d787188017008410b8b70800f004c3a1802d000e01d4b378e22800f002c01680071f023d6c0284007805a002c0038f810ab60dca003c0072842002a003c01b0986002c016821d1eb6001c725802c800f001c0098743005200b408f8119028a069c7d180548037001c009874300520102009c00b005a004c00d967d2c9e06fc506843b0069006e02280ca8027112c02280cc8017013c108800b03a200b426a84f50035002e0698007001600a4063803f00260954371871f118a3dd43de81748037095400d82b701be095400d82b7009e020412a8679031e154412a800b0dc6008a00dc007001600a4005820100360744027800b04aa1b8c0168211042a22bc0348849045a017c8338461048e039421586810105017e33c8062809f001c00580290016001c066804180e205d200dd4dd0059004e066800b805a5884009824700c2004c01680452c4218fc00585610d0e))) (q (ReplayFast.packedGroup 6 0x3c0048e1b0746179c00c84fd18bd00de62f82c90a224bba008c689090610ac015805f01823c1c06b828f0072000494b80111bb63bbc02b8045192a01fc1a2834108c640e412940198056017c060928b0c5e3c1c3568f5700220004006c0cf0bce0b2c41a8f2f0f1a08fc0204009801e00ac02f8027018200ec00681cd251618bc2638f4500123e9c4be8e1b051e030c0708dd9007a00dc02e87830fc211642b781a1033e3c94717801901760bd4777830f1eba0002004cf571e8a1a9432f930911a60022022c03105563c9201ec0c11d0a39fc01884a1014601142c0400d9e023c1c25091ef2516022408780a30b02002c73b8f0b1df6070c14d800d1c4d00ee015805f001e009c27e8c5f0076002c2c28c528077017c060862f0d5a004400085e701260082008d297251a025c9248062801f00ac02f80c11dfe003c005928b0c5e131c79d86ad1e7e386c147803b1e6a25f47d38dd10186038473e8037034a004201dc0c125163cec02f80530c5e1ab479f828f1c3600f479380cf007615c42b68c0080bf01c404e4053981218bc06086ad1e7e0a3c01ec48d098e3c9c06784571ba2037401d81a5035639f472b8181011900ee01e801188b21e0c02e400f9dfe035c01580270182003c2c585851cfa3cec8f7881306be02242408f3f1e6a032400890b7182a213441d84310d16307a008cf35089a3c9a007c02b00423bfc06b80c118f23024629805f0566004473e803b090e15cc0078810807703046a28f3b23de022479a80e50192022c226844f08a231ac2d78c72802300ac0108eff00be0acc4f180d70182071c29a80111e7647bc4eb80a71e7e025c074806900e242ea008c4870022212c408402b807600ac0138def021100ee013809500c61cbc398810d001600ec084405186ae3bfa013c027012a027403180710e5e1cc40288053001600ec0324053813a01c401082bf1e0a17fc79c4051804e027403880ed005704340054027818200ac7a891ef0062043c0408f550042020c776802700a201ec7a180570ca63252013c0c100563d448f780310102043c7aa80530042020c776800b1a9e009c03d8f43012242ec57a8653020e025c7a9806301721cbc3988475182d02e60c7817900da005a048c05701074a5c782407b818247bc25080891d05015e33686710e5e1b440314027818200ac7a8810f1eaa014c010800b1a9e01ec02f8027020e1a2c7a9807f1f8a024405c806d02f2020a029c0c123de00c4b37918b068601160e180e6805703040158c5f00ae323a015c1071ea600ac01080c1008a0314782404581824a5c2fd82ad012e081c004872f00c500ae2b380c11eaa044c79c805300563c8c34595b505ea081c04b8e2d00c6141439781d518c500ae0838f5301820114015872f022900ae0158115812e018a022c06d008900ae399929700564a4c0434113820e3d4c6f1809700c61cbc3988733022a0fcc1fa811300da28c401541159e5a3d0c0608499001611d42268c0917fa15ac60f41139e5a378c7a183f307ea01b420d8a3100163ac41c041078c36041a088cf1d1dfa0dd473d410f806248a2086c2a309823cb2085cf3f0e8a3c7a084c62b04de3c9a068c30105f60b34068410381ee040a083c09700d1040e07d8dab07c501f63418642800f01f4003408b8116001a00dc01b1309006600d801882030a5400340ff80364ce207ec01b221103e600d90a281e726e400340f18d52001a077c01b20d903b600d90f881d71c6400340e796ca001a072cd97000d037e00d92a681b7006c9cf40d9a5ee001a069c01b1f2d034600d9582819b006c83c40cb803640a2064c8cb000d031e6f58006818b006c64140c19f36001a05dc01b288902e600d9536816b524c00340b1a97e001a057cfbd000d02ae00d917a814f006c7f240a19f96001a04ecf9f000d026e298800681331d7c00340978e02001a04ac6ff000d024600d8b8e811f006c1b8408d803607a2041c01b174d020600d82c080ff006c5d7407b80362eb2039c637000d01c631d800680db18f400340698e3a001a031c71b000d017e00d8ba080a3006c5d9404b8e26001a019c30b000d00a60a896368027006c5cd400b800e004c019863d00523abc2988f9b0042002c0258217190d012e00380130a623e6c5a4800b800e006c01080130a623e6c019863b00523abc00580511e9d002e0038013006618ec0148eaf0042002c10b8af50d1214c47cd86310096001c00980330c7656d411b80312b21002e003801b0042004c2988f9b006618f431d80291d5e017c7a78017167a2e9c31880631e063a1c11c800b00020d04ada8f2080c7001c009803300521a0431d8e750095017e003801b0042004c2988f9b006618ec0148eaf00a31a946418f030472000434085fb040e0752019c0331e9900a600380131196001c00987af000e004c0198f4d0c7a28c429880291e9645342114029800e006c00985311e9200cc7a6863d146200a427e8f3707ea02fc851928d1e06534c0104029800e006c00980290a621c0438d872f1e9200cc7a6863d21d6083c0a98d4b1736008486f8c6718a62cbc451858302f2518c5b48bfd18c610fc8eb846a8067001c0ad80128053001c0098531011600a4010803300974e940004033800e00a40098531119600cc01587330e021c6a019c00700523abc009863d0a62) (q (ReplayFast.packedGroup 6 0x3cc44180ff002e0524014827a8037001c04c8fbb0d0e220c095801708e24ca200cc007015e2dac0d384c30012011c04b8497282e05240a8801901e63c5200cc007034e004c4be800706ce005c13d4015800e02bc0508231002a069c0038099012e119c00989ce802b002400380af014208c404c87430bb603ac2fc800105f604f40d3804f013e00d40d180150022012200ac007015e0284118853505860442006c49d0169001e01080150012026c006800701fe034c02a802c800f0054004809b000e01cc00d80190bfe013a00dc0150012026c0038073008e003404b80190be617fc00d8053034e0134076806b004a007200dc0090136001c00a8073003217fc0a4801b003d0066004809b000208ec01380110016130400c83ed14623aaa008c027000208fc07684c309964d2406e8a310a120042013c001047e03e477e84c10586002c24c8efe8037002404d8059002a006c24080f900aa0054004809b000e17fc2fc82f500b201cc261844b05ce027c0d1829b0962118c42187911dc200ac013851300a1006e00a80090136001c2ff85f905ea04cc2c080190986132c22580dd05ce027c0158e1b03460a6c0548ee0801b002404d8007009600c400d800d006e002409c80150136001c0398097034e3e8c2ff81c1178205ac01c81bd0a9500e600a9499019a03d201bc4c308ce42cc0c4808e801b0024018801b0272005404d800700e605b404b80c7040a17fc0b5804f034e027c03590b301da462c00685fd1dfd00c600a80090136001c09e81dd03c600c406382050bfe08d40d3911709863e9c2b28542806300c4004809b000e012c0b24031802a002404d800700e6025c261800b034e13c42ff85f1005a0a841578a312691006e004809b012e052401882f3247e130c0d3817d26aa006a018c14900620644004809b006e130c4be88d90aca151a01bc0090136001c00a81a71f4617fc89880568063052409980150012026c003809703b6061c01b84c3034e3e8c2ff85f12262150c01891ef0f3e39ba01bc0090136005400381db030e012c0c2812b02924a7409981f908e611bc57781a707d6136c03b40039bfa000c1138df6803b0074035402b9b9e0b0c6e8402788960b0c6e78e731cca3ca200bc09727920c0436a82fa802b005400b80270042002404d8467000e130c03e80ed269208dc2d585d6804b0b0c1228efe803b091477e40178012026c003801500322e540d48642802b009c1078009008e026c04b850f000e1734219801d07a203541f9823103be45246f780bf017a0b340058015011e049c09c8025002e03ec08183e300c237fcaea904b1c8a415c2718e470fe90076004809b000e009c2e68097034e130c233836b251a055400e80b109b63b8a00ec0090136069c8598467251a025c261836b0056023cadc8bb508764a6a00ac097003a039c00a808e805b025c004813d01a100ae10f80278012026c3218006803b407c9468bc08033002404d81a6802f31e426195870015004e261855d013219fc21f802c80233bfc1618efc801f190c057400d85863bf4797849100cd0026015800d0012127425384228013025c031800d0056017c398872f001212fc94440098012003407c803b00120034015805f004e03046f184990016161400790bb1e8e43bc799400f801a00ac1f2805f012e018c39780410182499c176825f0036016a004c00d01f200ac02f80091bc612642528f45001600447ab4009801a025c01580630e5e1ccc06f873100123d5c24d84a1001e004c01f94dd09aa00741044013812e01a4015806d001a02b40608013003600247ab80e90936128402f800f1e223564022806101ee4d3a007c09700c61cc464e4009812e0114015805f00c2004c19d8fd511ae0304006801b015a01a4036861b004e0024b1084bf001e03a4255400f8512005c57a92ef042e048427286168013025c00680f9090202b4034802b00da017c30d80270082000402280c100320024007800b0746179c00882cb01d220b4144801715ea20ec74781208027025c031800d01f202fc034802b00da1ccc397804124ae44c402d8243032619a4215843900110036015805f012e018c397802700d2010400080c100e2019402e841b001a02ac150962100b6032c009935d006e3d5a009c097001a03bc020805d01560a84034802b083601c40328021008a575414380e31412017c03080270002042c27e890d047a004c62f882d0b0e179c11290392aae41dc779400d812e01a4015805d08360104000800d00723bfa006c0410002009c015805f012e01a402e841b00ca01c400684fd18be00f4010400d9e763d5c7978f07073e386c00640658056017c06080c500c901c602080c116c1019604b8069005601b402f80630e661cbc02080c122560aa4898824280bb01940e6802b00be010402e83f480cb025c015805f00c61cc406080ef0b0207346f18e8b07e901760108bd7269201b451840578abe1522029c15102490106029804101de03e471c404180ae025c03187330e5e01a4020808680af025c02b806880a7025c0318069004e1cbc399805300af4a5c038802a80a7037c141828101de03e405b9293001601c41514045808a03040138c7918ce1444b108c48808b009c0608c79053a0304633404180da00aa01ec0010126179c9a240198986017c06d80c12516) (ReplayFast.packedGroup 4 0x330012026c000806f00ea0294059836b0996374c4cf4001800e02bc04c8097002a0dbc1b6800501b204042f885ff07d603ac01783a9033a470c51880030002041400584130291002e00380af000a03642ff8101013203ac51880f48007002402380dd01fa27cc9a4800b029213c404296368003001c04c8009000a0364057810107d600541b380eb1462011c2ff8001046202d41d485f1033a3e8c1b6833b012e000c20980350292002c23b902d01f60f8c19c832300f1000e003836d06ce025c00181c9067240b2002c005034e003406e80ad0022001c01a84c3002a004c078855d000e0db41b38097233609ec29d8192800b069c00680dd0009003600881a7002a001c8e180230019001600a8011000e02bc00781a7098601f404b836d251a43c41b3800500264052002c007015e173401a84c30012011c04b95e31dc603cc9948125000a03fc9664011800e069c01a84c3002a0db41b38009013203ac00b8139027a0bd489a8019041e4054079919d003609e46db800706ce002402380f70022001c9de80af0c362f940218a1880371a1c04c828108e204aa00cc007002a069c01a801705ea03d200bc007034e130c1b380190036001c0578b6b0986002402380970d0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38541 : (runProg 6 (evenMask 217) (s38541,get4 s38541 0) p38541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h68 h76 h84 h86 h90 h91 h98 h107 h109 h112 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38541 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z4714,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z5724 u107 107),Z1824,Z1824⟩,⟨Z2651,(R (R Z7129 u28 28) u98 98),Z2651,Z2651⟩⟩,⟨⟨Z286,Z3776,Z286,Z286⟩,⟨(R u86 Z1126 86),(R (R Z5044 u56 56) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1977,(R (R Z5857 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u126 (R u86 Z2807 86) 126),(R Z7448 u28 28),(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4099,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1391 91),(R (R Z5343 u90 90) u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2198,Z6374,Z2198,Z2198⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7691 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z680,(R Z4478 u107 107),Z680,Z680⟩,⟨Z1637,(R (R Z5585 u56 56) u120 120),Z1637,Z1637⟩,⟨(R (R Z2452 u107 107) u112 112),Z6686,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4920 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1865 u98 98),Z5752,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2670,(R Z7217 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5111 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z6046,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2868,Z7497,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z481 76),(R Z4176 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1487,(R Z5377 u90 90),Z1487,Z1487⟩,⟨Z2256,Z6446,Z2256,Z2256⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7736 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4546,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5635 u56 56) u112 112) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),(R Z6893 u98 98),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,Z4985,Z977,Z977⟩,⟨(R u109 Z1908 109),(R (R Z5783 u56 56) u120 120),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7287,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z3866,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5146 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2069,Z6134,Z2069,Z2069⟩,⟨(R u57 Z2945 57),Z7581,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4279 u90 90) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1557,(R Z5407 u90 90),Z1557,Z1557⟩,⟨(R u109 Z2339 109),(R (R Z6539 u28 28) u98 98),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7754 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4584,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,Z5666,Z1726,Z1726⟩,⟨Z2579,Z6933,Z2579,Z2579⟩,Z3451⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),Z3716,(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨Z1067,Z5017,Z1067,Z1067⟩,⟨Z1945,(R Z5810 u107 107),Z1945,Z1945⟩,⟨Z2757,Z7378,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z369 71),(R Z3903 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1369 91),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2141,Z6298,Z2141,Z2141⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7614,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4394 u112 112),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1589,Z5547,Z1589,Z1589⟩,⟨(R u126 Z2391 126),Z6586,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3294 126),(R Z7810 u98 98),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R Z4663 u56 56) u112 112) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1790 u3 3),(R (R Z5699 u56 56) u120 120),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2620,(R Z7045 u98 98),Z2620,Z2620⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z4726 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1830,Z1830⟩,⟨Z2657,(R Z7136 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u86 Z290 86),Z3783,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u7 Z1132 7),(R (R Z5051 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5862,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,(R Z7461 u98 98),Z2825,Z2825⟩⟩,⟨⟨Z447,(R (R Z4111 u56 56) u120 120),Z447,Z447⟩,⟨(R u91 Z1427 91),(R Z5353 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2212,Z6394,Z2212,Z2212⟩,⟨Z3071,(R Z7695 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z689,Z4498,Z689,Z689⟩,⟨Z1646,(R (R Z5595 u56 56) u120 120),Z1646,Z1646⟩,⟨Z2463,Z6698,Z2463,Z2463⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u3 3),(R Z4942 u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2680,(R (R Z7249 u28 28) u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z6062 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2874 u120 120),Z7520,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z4182 u84 84),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R Z1497 u125 125),(R (R (R Z5383 u90 90) u107 107) u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2267 u12 12),Z6478,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 Z3191 62),(R (R Z7742 u28 28) u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4556 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5641,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6897,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u4 Z986 4),(R (R Z4999 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1920,(R (R Z5787 u56 56) u120 120),Z1920,Z1920⟩,⟨(R (R Z2718 u84 84) u120 120),Z7298,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R Z5151 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6178,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2949 121),(R (R Z7589 u28 28) u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1569,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1569,Z1569⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6550 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3233 u64 64),(R Z7759 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z761,(R (R Z4595 u107 107) u112 112),Z761,Z761⟩,⟨Z1734,(R Z5676 u107 107),Z1734,Z1734⟩,⟨Z2585,(R Z6961 u28 28),Z2585,Z2585⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3729,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1105 86),(R (R Z5022 u107 107) u112 112),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1952,(R Z5816 u107 107),Z1952,Z1952⟩,⟨(R Z2766 u125 125),Z7404,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4058 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1374 91),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2157,(R Z6311 u28 28),Z2157,Z2157⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7636,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4411 u56 56) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1594,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1594,Z1594⟩,⟨Z2406,(R Z6610 u98 98),Z2406,Z2406⟩,⟨Z3318,Z7825,Z3318,Z3318⟩⟩,⟨⟨(R Z808 u112 112),(R (R Z4682 u56 56) u120 120),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1797,(R (R Z5706 u56 56) u120 120),Z1797,Z1797⟩,⟨Z2634,(R Z7058 u28 28),Z2634,Z2634⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3610,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,(R Z4908 u84 84),Z866,Z866⟩,⟨(R u4 Z1836 4),Z5741,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z7153,Z2661,Z2661⟩⟩,⟨⟨Z295,Z3801,Z295,Z295⟩,⟨(R u7 Z1141 7),Z5056,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5868,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2848 u56 56),Z7470,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z460,Z4119,Z460,Z460⟩,⟨Z1461,(R Z5363 u90 90),Z1461,Z1461⟩,⟨Z2243,(R Z6410 u28 28),Z2243,Z2243⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7707 u98 98),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z699,Z4506,Z699,Z699⟩,⟨Z1653,Z5606,Z1653,Z1653⟩,⟨(R Z2478 u64 64),Z6885,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z954 91),(R Z4951 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1895 u45 45),(R (R (R Z5771 u56 56) u112 112) u120 120),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2689 u56 56),Z7262,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z3854,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5127 u84 84),Z1182,Z1182⟩,⟨Z2041,Z6094,Z2041,Z2041⟩,⟨(R u57 Z2935 57),(R Z7527 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4259 u90 90),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R (R Z5389 u90 90) u107 107),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R u76 Z2288 76),Z6498,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3202 126),(R (R Z7746 u28 28) u98 98),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4567,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1706 u98 98),(R (R Z5650 u56 56) u120 120),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2548 121),Z6918,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3692,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u22 22),Z5008,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1927,(R (R Z5798 u107 107) u112 112),Z1927,Z1927⟩,⟨Z2723,Z7337,Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3879,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5156 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2086 57),Z6198,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z7593 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4311 u90 90),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u91 Z1580 91),(R (R Z5518 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u62 Z2362 62),(R Z6558 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3254,(R Z7763 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z774,(R (R (R Z4610 u56 56) u107 107) u120 120),Z774,Z774⟩,⟨Z1765,(R Z5689 u112 112),Z1765,Z1765⟩,⟨(R Z2607 u98 98),(R Z6994 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3758,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1112 86),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1965,(R Z5843 u112 112),Z1965,Z1965⟩,⟨(R Z2771 u125 125),Z7418,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4071,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1378 91),(R Z5329 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2175,Z6334,Z2175,Z2175⟩,⟨(R u57 Z3019 57),(R Z7650 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z654,Z4431,Z654,Z654⟩,⟨Z1603,(R (R Z5574 u56 56) u120 120),Z1603,Z1603⟩,⟨Z2411,(R Z6626 u98 98),Z2411,Z2411⟩,⟨Z3323,Z7831,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z819 1),Z4691,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1815 u107 107),Z5712,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2642,(R Z7072 u28 28),Z2642,Z2642⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,(R Z4915 u84 84),Z884,Z884⟩,⟨Z1849,Z5748,Z1849,Z1849⟩,⟨Z2665,Z7163,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z308 7),Z3817,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R (R Z5872 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2863,Z7479,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4154 u84 84) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1472 u30 30),(R Z5372 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2248,Z6430,Z2248,Z2248⟩,⟨Z3119,Z7716,Z3119,Z3119⟩⟩,⟨⟨Z703,(R Z4527 u112 112),Z703,Z703⟩,⟨Z1657,(R Z5619 u107 107),Z1657,Z1657⟩,⟨(R u57 Z2512 57),Z6889,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3661,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z971,Z4975,Z971,Z971⟩,⟨Z1900,Z5777,Z1900,Z1900⟩,⟨Z2695,Z7273,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z329 71),Z3861,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5138 u84 84),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R Z2053 u56 56),Z6118,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2941 57),Z7550,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4271 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 (R u86 Z1546 86) 126),(R (R Z5401 u90 90) u112 112),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R u109 Z2326 109),Z6518,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3206 126),(R Z7750 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4578 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1718,(R (R Z5660 u56 56) u120 120),Z1718,Z1718⟩,⟨Z2560,Z6923,Z2560,Z2560⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3710,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u86 Z1053 86),(R Z5012 u107 107),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1935,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1935,Z1935⟩,⟨Z2744,(R Z7357 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z362 71),Z3883,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2119 121),Z6226,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7602,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z625 u45 45),Z4382,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u91 Z1584 91),Z5538,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u62 Z2368 62),(R Z6565 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3259 u125 125),Z7787,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z782,(R Z4616 u107 107),Z782,Z782⟩,⟨Z1782,Z5693,Z1782,Z1782⟩,⟨(R Z2612 u98 98),(R Z6998 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3501⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3763,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1119 86),(R Z5038 u112 112),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1973 u98 98),(R (R (R Z5851 u56 56) u112 112) u120 120),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u62 Z2789 62),Z7437,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4083,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1386 91),(R Z5334 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2187 u98 98),Z6358,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u57 Z3030 57),Z7676,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4459 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5581 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2426,Z6646,Z2426,Z2426⟩,Z3327⟩,⟨⟨(R u1 Z827 1),Z4706,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,Z5716,Z1819,Z1819⟩,⟨Z2646,(R Z7097 u28 28),Z2646,Z2646⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z4722 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),(R Z5732 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2652,(R Z7130 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u86 Z287 86),Z3778,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1127 86),Z5046,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u7 Z1981 7),Z5858,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2815 126),(R Z7449 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z436,Z4102,Z436,Z436⟩,⟨(R u91 Z1392 91),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2204,Z6382,Z2204,Z2204⟩,⟨(R u121 Z3055 121),(R Z7692 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z683,(R Z4487 u112 112),Z683,Z683⟩,⟨Z1640,Z5586,Z1640,Z1640⟩,⟨Z2455,Z6689,Z2455,Z2455⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z4938 u90 90),Z917,Z917⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z5754 u107 107) u112 112),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2674,Z7220,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3824,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z6050,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2869,Z7499,Z2869,Z2869⟩⟩,⟨⟨Z484,(R (R (R Z4178 u56 56) u84 84) u120 120),Z484,Z484⟩,⟨Z1490,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1490,Z1490⟩,⟨Z2259,Z6450,Z2259,Z2259⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7737 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4551,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5636 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2530,Z6894,Z2530,Z2530⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u4 Z980 4),(R (R Z4988 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1909,Z5784,Z1909,Z1909⟩,⟨(R (R Z2715 u84 84) u120 120),Z7293,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨Z1235,(R Z5147 u84 84),Z1235,Z1235⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6138 u98 98),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2946 57),Z7584,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4291 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1562,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1562,Z1562⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6542 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3211,(R Z7755 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z749 71),Z4586,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1728,(R (R Z5669 u56 56) u120 120),Z1728,Z1728⟩,⟨Z2581,(R Z6936 u28 28),Z2581,Z2581⟩,Z3452⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z3718,(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨Z1075,(R (R Z5018 u56 56) u120 120),Z1075,Z1075⟩,⟨Z1948,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1948,Z1948⟩,⟨Z2758,Z7383,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z370 71),Z3919,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1370 91),(R Z5181 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2145,Z6302,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7616,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u109 Z635 109),Z4399,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u91 Z1590 91),(R (R Z5548 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2393 126),Z6594,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3303 126),(R Z7813 u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z4664 u56 56) u112 112) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1791 u3 3),(R (R Z5702 u56 56) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2623,Z7050,Z2623,Z2623⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R Z4727 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u4 Z1831 4),(R Z5736 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R Z7145 u98 98),Z2658,Z2658⟩⟩,⟨⟨Z291,Z3784,Z291,Z291⟩,⟨(R u7 Z1135 7),Z5053,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R (R Z5863 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,(R Z7463 u98 98),Z2836,Z2836⟩⟩,⟨⟨Z450,(R (R Z4112 u56 56) u120 120),Z450,Z450⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5354 u90 90) u107 107),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2213,Z6398,Z2213,Z2213⟩,⟨(R Z3092 u64 64),(R Z7696 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z693,(R (R Z4502 u56 56) u120 120),Z693,Z693⟩,⟨Z1649,Z5596,Z1649,Z1649⟩,⟨Z2472,Z6702,Z2472,Z2472⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z941 u3 3) u27 27),(R (R Z4945 u90 90) u112 112),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1871,(R Z5759 u107 107),Z1871,Z1871⟩,⟨Z2681,(R Z7252 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z5120 u84 84) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2024,Z6074,Z2024,Z2024⟩,⟨(R Z2875 u120 120),(R (R Z7523 u28 28) u98 98),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4186 u84 84),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1498 u125 125),(R (R Z5384 u90 90) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2282,Z6482,Z2282,Z2282⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7743 u28 28) u98 98),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4562 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5642,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6898,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u4 Z989 4),Z5002,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z5788,Z1924,Z1924⟩,⟨Z2719,Z7300,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z338 7),Z3876,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1254 57),(R Z5153 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6186,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2951 121),(R Z7590 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1574 u27 27),(R Z5417 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6551 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R Z3234 u64 64),(R Z7760 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z762,(R (R Z4596 u107 107) u112 112),Z762,Z762⟩,⟨Z1735,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1735,Z1735⟩,⟨Z2586,(R Z6972 u28 28),Z2586,Z2586⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3753,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1106 86),(R Z5023 u107 107),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1954,(R (R (R Z5840 u56 56) u112 112) u120 120),Z1954,Z1954⟩,⟨(R Z2767 u125 125),Z7412,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4059 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2159,Z6314,Z2159,Z2159⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7647 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z646,Z4414,Z646,Z646⟩,⟨Z1595,(R Z5566 u112 112),Z1595,Z1595⟩,⟨Z2407,(R Z6614 u98 98),Z2407,Z2407⟩,⟨Z3319,Z7827,Z3319,Z3319⟩⟩,⟨⟨Z811,(R (R Z4683 u56 56) u120 120),Z811,Z811⟩,⟨Z1803,Z5707,Z1803,Z1803⟩,⟨Z2635,Z7059,Z2635,Z2635⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3611,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R Z4910 u84 84),Z873,Z873⟩,⟨(R u4 Z1837 4),Z5742,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,Z7154,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z304 7),Z3803,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R (R Z5869 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2850 u56 56),Z7471,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4142 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5364 u90 90) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2244,Z6414,Z2244,Z2244⟩,⟨Z3114,(R Z7708 u98 98),Z3114,Z3114⟩⟩,⟨⟨Z700,Z4510,Z700,Z700⟩,⟨Z1654,(R (R Z5614 u56 56) u120 120),Z1654,Z1654⟩,⟨(R Z2480 u64 64),Z6886,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z958 91),Z4968,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1897 u45 45),(R Z5772 u112 112),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2690,(R Z7265 u98 98),Z2690,Z2690⟩⟩,⟨⟨(R u71 Z326 71),Z3858,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1187,(R Z5128 u84 84),Z1187,Z1187⟩,⟨Z2045,Z6098,Z2045,Z2045⟩,⟨(R u57 Z2938 57),(R Z7529 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4263 u90 90),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u126 Z1536 126),(R (R Z5397 u90 90) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6502 u98 98),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨(R u126 Z3203 126),(R (R Z7747 u28 28) u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4570,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1713,(R (R Z5651 u56 56) u120 120),Z1713,Z1713⟩,⟨(R u121 Z2550 121),Z6919,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1047 u22 22),(R (R Z5009 u56 56) u120 120),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1928,(R (R (R (R Z5799 u56 56) u107 107) u112 112) u120 120),Z1928,Z1928⟩,⟨Z2735,Z7338,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),Z3880,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),(R Z6202 u98 98),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2956 121),(R Z7594 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,Z4371,Z599,Z599⟩,⟨Z1581,(R (R Z5529 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u62 Z2364 62),(R Z6559 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3255,(R Z7764 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z778,(R (R (R Z4611 u56 56) u107 107) u120 120),Z778,Z778⟩,⟨Z1770,(R (R (R Z5690 u56 56) u112 112) u120 120),Z1770,Z1770⟩,⟨Z2608,(R Z6995 u28 28),Z2608,Z2608⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3759,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1114 86),(R Z5027 u107 107),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1966,(R (R (R Z5844 u56 56) u112 112) u120 120),Z1966,Z1966⟩,⟨Z2772,Z7420,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z418 65),Z4074,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1379 91),(R Z5330 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2183 u98 98),Z6342,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u57 Z3020 57),(R Z7651 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,(R Z4434 u107 107),Z657,Z657⟩,⟨Z1606,Z5575,Z1606,Z1606⟩,⟨Z2420,Z6634,Z2420,Z2420⟩,⟨Z3324,Z7844,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4698 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1816 u107 107),Z5713,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2643,Z7073,Z2643,Z2643⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u22 22),(R Z4917 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1850,Z5749,Z1850,Z1850⟩,⟨Z2666,Z7167,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z309 7),Z3818,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5102 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z5879,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2864,Z7483,Z2864,Z2864⟩⟩,⟨⟨Z473,(R (R Z4155 u84 84) u107 107),Z473,Z473⟩,⟨Z1475,(R (R Z5373 u90 90) u107 107),Z1475,Z1475⟩,⟨Z2250,Z6434,Z2250,Z2250⟩,⟨Z3120,Z7727,Z3120,Z3120⟩⟩,⟨⟨Z704,(R (R Z4542 u56 56) u120 120),Z704,Z704⟩,⟨Z1658,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1658,Z1658⟩,⟨(R u57 Z2515 57),Z6890,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3663,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4976 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u109 Z1902 109),Z5778,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2700,Z7274,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z330 71),Z3862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u56 56),(R (R Z5141 u84 84) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2055 u56 56),Z6122,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2942 57),Z7561,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4274 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1553,(R (R Z5402 u90 90) u112 112),Z1553,Z1553⟩,⟨(R u109 Z2332 109),Z6526,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u126 Z3207 126),(R Z7751 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4579 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,Z5662,Z1720,Z1720⟩,⟨Z2564,Z6925,Z2564,Z2564⟩,Z3446⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z3712,(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨(R u86 Z1054 86),(R Z5014 u112 112),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1936,(R Z5805 u107 107),Z1936,Z1936⟩,⟨Z2745,(R Z7358 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z363 71),Z3885,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R (R Z5163 u84 84) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6254 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2963 121),(R Z7605 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z628,Z4383,Z628,Z628⟩,⟨(R u91 Z1585 91),(R (R Z5539 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6566 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨(R Z3260 u125 125),(R Z7798 u98 98),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4618 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1787 u3 3),(R (R Z5695 u56 56) u120 120),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2613,(R Z7009 u98 98),Z2613,Z2613⟩,Z3503⟩⟩,⟨⟨⟨Z269,Z3764,Z269,Z269⟩,⟨(R u86 Z1123 86),(R (R (R Z5039 u56 56) u112 112) u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1974,(R Z5852 u112 112),Z1974,Z1974⟩,⟨(R (R Z2795 u22 22) u56 56),(R (R Z7445 u28 28) u98 98),(R (R Z2795 u22 22) u56 56),(R (R Z2795 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4086 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1388 91),(R Z5336 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2188 u98 98),(R Z6362 u28 28),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u57 Z3032 57),(R Z7688 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z677 u30 30),Z4462,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5582,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2427 u45 45),Z6650,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3328⟩,⟨⟨(R u65 Z840 65),(R (R Z4710 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z5719 u107 107),Z1820,Z1820⟩,⟨Z2647,Z7104,Z2647,Z2647⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z4723 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),(R Z5733 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2655,(R Z7132 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z288,Z3780,Z288,Z288⟩,⟨(R u86 Z1128 86),Z5047,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u7 Z1984 7),(R (R Z5860 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u86 Z2816 86) 126),(R Z7450 u28 28),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨Z440,Z4106,Z440,Z440⟩,⟨(R u91 Z1393 91),(R Z5350 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2207,Z6386,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7693 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z686,Z4490,Z686,Z686⟩,⟨Z1641,(R Z5589 u107 107),Z1641,Z1641⟩,⟨Z2459,Z6690,Z2459,Z2459⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,(R Z4939 u90 90),Z921,Z921⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z5755 u107 107),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2675,Z7224,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z318 71),Z3825,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5116 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z6054,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2872 u120 120),(R Z7512 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1495 u125 125),(R Z5380 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2264 u12 12),Z6458,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 Z3181 62),(R Z7738 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4554 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),Z5638,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z6895,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u4 Z982 4),Z4989,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u109 Z1911 109),Z5785,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2716 u84 84),Z7294,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3873,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5148 u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2078 u112 112),Z6162,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2947 57),Z7586,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4294 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1563,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1563,Z1563⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6543 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3231,(R Z7756 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z751 71),Z4587,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,Z5670,Z1729,Z1729⟩,⟨Z2582,Z6937,Z2582,Z2582⟩,Z3454⟩⟩,⟨⟨⟨Z194,Z3719,Z194,Z194⟩,⟨(R u86 Z1103 86),Z5019,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1949,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1949,Z1949⟩,⟨Z2761,Z7398,Z2761,Z2761⟩⟩,⟨⟨(R Z386 u68 68),(R Z3939 u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1372 91),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2151,Z6306,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7623,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u109 Z638 109),Z4402,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u91 Z1591 91),Z5550,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2394 126),(R Z6602 u98 98),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R (R Z3315 u112 112) u120 120),Z7821,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4666 u112 112),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1792,Z5703,Z1792,Z1792⟩,⟨Z2629,Z7054,Z2629,Z2629⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3606,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,Z4730,Z859,Z859⟩,⟨(R u4 Z1833 4),(R Z5737 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,(R Z7147 u98 98),Z2659,Z2659⟩⟩,⟨⟨(R u86 Z292 86),Z3789,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u7 Z1137 7),(R (R Z5054 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2837,(R Z7466 u98 98),Z2837,Z2837⟩⟩,⟨⟨Z457,Z4114,Z457,Z457⟩,⟨(R u76 Z1439 76),(R (R Z5356 u90 90) u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2214,Z6402,Z2214,Z2214⟩,⟨(R (R Z3093 u28 28) u64 64),Z7698,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z695,(R (R Z4503 u56 56) u120 120),Z695,Z695⟩,⟨Z1650,Z5598,Z1650,Z1650⟩,⟨(R Z2475 u64 64),Z6710,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z942 u3 3) u27 27),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R Z1893 u45 45),(R Z5768 u112 112),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2682,(R Z7253 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z322 71),Z3837,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨(R Z2876 u120 120),(R Z7524 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u27 27),(R Z4187 u84 84),(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z518 u3 3) u12 12) u27 27)⟩,⟨(R Z1499 u125 125),(R (R Z5385 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2283 76),Z6486,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3200 126),(R (R Z7744 u28 28) u98 98),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4564 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R (R Z5644 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6899,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z5005 u112 112),Z1023,Z1023⟩,⟨Z1925,(R (R Z5796 u107 107) u112 112),Z1925,Z1925⟩,⟨Z2720,(R Z7322 u28 28),Z2720,Z2720⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3877,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6190,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2952 121),(R Z7591 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4306 u90 90),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1578 u27 27),Z5510,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2348,(R Z6554 u28 28),Z2348,Z2348⟩,⟨Z3242,(R Z7761 u28 28),Z3242,Z3242⟩⟩,⟨⟨Z768,(R Z4599 u107 107),Z768,Z768⟩,⟨Z1736,(R Z5678 u107 107),Z1736,Z1736⟩,⟨Z2590,Z6976,Z2590,Z2590⟩,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1108 86),(R Z5024 u107 107),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1959,(R Z5841 u112 112),Z1959,Z1959⟩,⟨(R Z2769 u125 125),(R Z7413 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4066,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1376 91),(R Z5192 u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2161,(R Z6318 u98 98),Z2161,Z2161⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7648 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z652,Z4418,Z652,Z652⟩,⟨(R u91 Z1597 91),(R (R (R Z5569 u56 56) u112 112) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2408,(R Z6618 u98 98),Z2408,Z2408⟩,⟨Z3321,Z7828,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4684 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R Z5710 u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2637,Z7068,Z2637,Z2637⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3613,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z878,(R Z4911 u84 84),Z878,Z878⟩,⟨(R u4 Z1838 4),(R (R Z5744 u56 56) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,Z7155,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z305 7),Z3805,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R (R Z5870 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z7472,Z2851,Z2851⟩⟩,⟨⟨(R Z462 u12 12),(R Z4146 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1470 u30 30),(R (R Z5366 u90 90) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2245,(R Z6418 u98 98),Z2245,Z2245⟩,⟨Z3117,Z7713,Z3117,Z3117⟩⟩,⟨⟨Z701,Z4515,Z701,Z701⟩,⟨Z1655,Z5615,Z1655,Z1655⟩,⟨Z2507,Z6887,Z2507,Z2507⟩,Z3378⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u91 Z961 91),(R Z4972 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1898,(R Z5773 u112 112),Z1898,Z1898⟩,⟨(R Z2691 u56 56),(R Z7267 u98 98),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),Z3859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1199,(R Z5132 u84 84),Z1199,Z1199⟩,⟨Z2048,Z6102,Z2048,Z2048⟩,⟨(R u57 Z2939 57),(R Z7539 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4266 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 (R u86 Z1541 86) 126),(R (R Z5398 u90 90) u112 112),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u109 Z2323 109),Z6506,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3204 126),(R Z7748 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4574,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1715,Z5653,Z1715,Z1715⟩,⟨(R u121 Z2551 121),Z6920,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,Z5010,Z1049,Z1049⟩,⟨Z1929,(R (R Z5800 u107 107) u112 112),Z1929,Z1929⟩,⟨Z2740,Z7339,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z343 7),Z3881,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R (R Z5159 u84 84) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6206,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2957 121),(R Z7595 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z620,Z4374,Z620,Z620⟩,⟨Z1582,Z5532,Z1582,Z1582⟩,⟨(R u62 Z2365 62),(R Z6562 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3257,(R Z7765 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4612 u56 56) u107 107) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1773,(R Z5691 u112 112),Z1773,Z1773⟩,⟨(R Z2610 u98 98),(R Z6996 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3760,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1115 86),(R Z5028 u107 107),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z1971 u98 98),(R (R (R Z5847 u56 56) u112 112) u120 120),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u62 Z2777 62),Z7427,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4075,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1384 91),(R (R Z5331 u90 90) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2185,Z6350,Z2185,Z2185⟩,⟨(R u57 Z3021 57),Z7668,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z663,(R Z4443 u112 112),Z663,Z663⟩,⟨Z1614,Z5576,Z1614,Z1614⟩,⟨(R Z2423 u45 45),Z6638,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3325⟩,⟨⟨(R u1 Z823 1),(R (R Z4699 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R (R Z5714 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2644,Z7079,Z2644,Z2644⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z897 86),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1852,(R (R Z5750 u56 56) u120 120),Z1852,Z1852⟩,⟨Z2668,Z7195,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z314 7),Z3821,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5105 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z6030,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2865,Z7490,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4162 u84 84) u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1484,(R (R Z5375 u90 90) u112 112),Z1484,Z1484⟩,⟨Z2253,Z6438,Z2253,Z2253⟩,⟨Z3121,(R (R Z7733 u28 28) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z705,(R (R Z4543 u56 56) u120 120),Z705,Z705⟩,⟨Z1659,(R Z5623 u107 107),Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R Z6891 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3665,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z974,Z4980,Z974,Z974⟩,⟨Z1903,(R (R Z5780 u56 56) u120 120),Z1903,Z1903⟩,⟨Z2706,Z7275,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z331 71),Z3863,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u86 Z1210 86),(R Z5142 u84 84),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R Z2056 u56 56),Z6126,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2943 57),(R Z7568 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4275 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1555,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1555,Z1555⟩,⟨(R u109 Z2334 109),Z6530,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u126 Z3208 126),(R Z7752 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4580 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R Z5663 u107 107),Z1723,Z1723⟩,⟨Z2572,Z6926,Z2572,Z2572⟩,Z3447⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3713,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u86 Z1056 86),Z5015,(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z1937,(R Z5806 u107 107),Z1937,Z1937⟩,⟨Z2746,(R Z7359 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z364 71),Z3886,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6286,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7607 u98 98),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4386 u107 107),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u91 Z1586 91),Z5541,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6570 u98 98),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨(R Z3263 u125 125),(R Z7799 u98 98),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4619 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1788 u3 3),Z5696,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2616,Z7017,Z2616,Z2616⟩,Z3505⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3774,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1124 86),(R Z5040 u112 112),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1975 u98 98),(R (R Z5854 u56 56) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 Z2803 126),(R Z7446 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4087 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1389 91),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2194,Z6366,Z2194,Z2194⟩,⟨(R u121 Z3045 121),(R (R Z7689 u28 28) u98 98),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z678 u30 30),Z4466,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5583,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2441 109),Z6666,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3333⟩,⟨⟨(R u65 Z843 65),(R (R Z4711 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2648,(R Z7118 u28 28),Z2648,Z2648⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z4724 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1828 4),(R Z5734 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2656,(R Z7134 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u86 Z289 86),Z3782,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1129,(R (R Z5048 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R (R Z5861 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u86 Z2818 86) 126),Z7454,(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨Z446,(R (R Z4110 u56 56) u120 120),Z446,Z446⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5351 u90 90),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2210,Z6390,Z2210,Z2210⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7694 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z687,Z4494,Z687,Z687⟩,⟨Z1643,(R Z5591 u112 112),Z1643,Z1643⟩,⟨Z2461,Z6694,Z2461,Z2461⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z938 u3 3) u27 27),(R Z4941 u90 90),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z5756 u107 107),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2676,(R Z7238 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z319 71),Z3830,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5117 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z6058,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2873 u120 120),Z7518,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z493,(R (R (R Z4180 u56 56) u84 84) u120 120),Z493,Z493⟩,⟨(R Z1496 u125 125),(R Z5381 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2266 u12 12),Z6474,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u62 Z3182 62),(R (R Z7741 u28 28) u98 98),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4555 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R (R Z5640 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z6896,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z983,(R Z4995 u112 112),Z983,Z983⟩,⟨(R u109 Z1914 109),(R (R Z5786 u56 56) u120 120),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7297 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z3874,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),(R (R Z5150 u84 84) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),Z6166,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2948 57),(R Z7588 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1568,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1568,Z1568⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6547 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R Z3232 u64 64),(R Z7758 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4594 u107 107) u112 112),Z758,Z758⟩,⟨Z1732,Z5671,Z1732,Z1732⟩,⟨Z2584,Z6939,Z2584,Z2584⟩,Z3455⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1104 86),Z5020,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1950,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1950,Z1950⟩,⟨Z2764,Z7400,Z2764,Z2764⟩⟩,⟨⟨Z387,Z3967,Z387,Z387⟩,⟨(R u91 Z1373 91),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2154,(R Z6310 u28 28),Z2154,Z2154⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7627,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4410 u56 56) u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u91 Z1592 91),(R Z5553 u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2401,(R Z6606 u98 98),Z2401,Z2401⟩,⟨Z3317,Z7823,Z3317,Z3317⟩⟩,⟨⟨Z798,(R Z4668 u112 112),Z798,Z798⟩,⟨Z1794,(R (R Z5705 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2632,Z7055,Z2632,Z2632⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3609,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z4907 u84 84),Z864,Z864⟩,⟨(R u4 Z1834 4),(R (R Z5740 u56 56) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,(R Z7148 u98 98),Z2660,Z2660⟩⟩,⟨⟨(R u86 Z293 86),Z3799,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u7 Z1139 7),(R (R Z5055 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R (R Z5867 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2842,Z7469,Z2842,Z2842⟩⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,⟨Z1447,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1447,Z1447⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7705 u98 98),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z696,(R (R Z4504 u56 56) u120 120),Z696,Z696⟩,⟨Z1652,(R (R Z5605 u56 56) u120 120),Z1652,Z1652⟩,⟨(R Z2477 u64 64),Z6884,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z4950 u90 90),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1894,(R Z5769 u112 112),Z1894,Z1894⟩,⟨Z2686,(R Z7254 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z324 71),Z3840,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5125 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2035,Z6090,Z2035,Z2035⟩,⟨Z2877,(R Z7526 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4258 u90 90),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u76 Z2284 76),(R Z6494 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3201 126),(R (R Z7745 u28 28) u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4566,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R (R Z5647 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6900,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3427⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3691,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1044 u22 22),Z5006,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1926,(R (R Z5797 u107 107) u112 112),Z1926,Z1926⟩,⟨Z2722,(R Z7335 u98 98),Z2722,Z2722⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3878,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5155 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2083,(R Z6194 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2953 121),(R Z7592 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4310 u90 90),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1579 u27 27),Z5515,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u62 Z2360 62),(R Z6555 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3245,(R Z7762 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z773,(R Z4602 u107 107),Z773,Z773⟩,⟨Z1738,(R Z5687 u112 112),Z1738,Z1738⟩,⟨Z2599,(R (R Z6993 u28 28) u98 98),Z2599,Z2599⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1110 86),(R Z5025 u107 107),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1960,(R Z5842 u112 112),Z1960,Z1960⟩,⟨(R Z2770 u125 125),Z7416,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4067,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1377 91),(R Z5327 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2162,Z6322,Z2162,Z2162⟩,⟨Z3018,(R Z7649 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z653,Z4419,Z653,Z653⟩,⟨(R u91 Z1598 91),Z5573,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2409,(R Z6622 u98 98),Z2409,Z2409⟩,⟨Z3322,Z7830,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z817 1),Z4690,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z5711,Z1814,Z1814⟩,⟨Z2640,Z7069,Z2640,Z2640⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z879,(R (R Z4914 u84 84) u112 112),Z879,Z879⟩,⟨Z1839,(R (R Z5747 u56 56) u120 120),Z1839,Z1839⟩,⟨Z2664,Z7158,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z306 7),Z3806,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z5871,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2862,Z7473,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z467 76),(R Z4150 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1471 u30 30),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2247,Z6422,Z2247,Z2247⟩,⟨Z3118,Z7714,Z3118,Z3118⟩⟩,⟨⟨Z702,(R Z4519 u107 107),Z702,Z702⟩,⟨Z1656,(R (R Z5618 u107 107) u112 112),Z1656,Z1656⟩,⟨(R u57 Z2509 57),Z6888,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3656,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z966 u84 84),Z4973,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u109 Z1899 109),(R (R Z5776 u56 56) u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2694,(R Z7268 u98 98),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z328 71),Z3860,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u22 22),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2052,Z6110,Z2052,Z2052⟩,⟨(R u57 Z2940 57),Z7547,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4267 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u109 Z2325 109),Z6514,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3205 126),(R Z7749 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4575,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1717,(R Z5656 u112 112),Z1717,Z1717⟩,⟨Z2556,(R Z6922 u28 28),Z2556,Z2556⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3708,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1051 86),Z5011,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1931,(R Z5802 u107 107),Z1931,Z1931⟩,⟨Z2741,(R Z7355 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z344 7),Z3882,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5160 u84 84) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2117 121),Z6218,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),(R Z7596 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4379,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1583,(R Z5535 u112 112),Z1583,Z1583⟩,⟨(R u62 Z2367 62),(R Z6563 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3258 u125 125),(R Z7767 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4614 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1779,(R Z5692 u112 112),Z1779,Z1779⟩,⟨(R Z2611 u98 98),(R Z6997 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3500⟩⟩,⟨⟨⟨Z247,Z3762,Z247,Z247⟩,⟨(R u86 Z1118 86),(R Z5036 u112 112),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z1972 u98 98),(R (R (R Z5850 u56 56) u112 112) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u62 Z2780 62),(R Z7434 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4079,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1385 91),(R (R Z5333 u90 90) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2186 u98 98),Z6354,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u57 Z3029 57),Z7674,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4458 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5578 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2425 u45 45),Z6642,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3326⟩,⟨⟨(R u1 Z825 1),Z4702,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,⟨Z2645,(R Z7085 u28 28),Z2645,Z2645⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z909 86),(R Z4919 u84 84),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1861,(R (R Z5751 u56 56) u120 120),Z1861,Z1861⟩,⟨Z2669,Z7199,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z315 7),Z3822,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R Z5108 u84 84) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z6042,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2866,(R Z7491 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u76 Z479 76),(R Z4172 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1485,(R Z5376 u90 90),Z1485,Z1485⟩,⟨Z2254,Z6442,Z2254,Z2254⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7734 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4544 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5632 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z6892,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z976 4),Z4981,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u109 Z1905 109),Z5782,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2713 u120 120),Z7283,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z3864,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u86 Z1222 86),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2057,(R Z6130 u28 28),Z2057,Z2057⟩,⟨(R u57 Z2944 57),(R Z7578 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4278 u90 90) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1556,(R Z5406 u90 90),Z1556,Z1556⟩,⟨(R u109 Z2336 109),(R (R Z6538 u28 28) u98 98),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u126 Z3209 126),(R Z7753 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4582,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R Z5665 u112 112),Z1724,Z1724⟩,⟨Z2576,Z6932,Z2576,Z2576⟩,Z3449⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3715,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u86 Z1058 86),Z5016,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1940,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1940,Z1940⟩,⟨Z2748,Z7365,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z368 71),Z3899,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1368 91),(R (R Z5176 u84 84) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2136,Z6294,Z2136,Z2136⟩,⟨Z2965,Z7613,Z2965,Z2965⟩⟩,⟨⟨Z631,(R Z4387 u107 107),Z631,Z631⟩,⟨Z1588,Z5545,Z1588,Z1588⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6574,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨(R u126 Z3291 126),(R Z7808 u98 98),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z787,(R (R (R Z4662 u56 56) u112 112) u120 120),Z787,Z787⟩,⟨(R Z1789 u3 3),Z5697,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2619,Z7031,Z2619,Z2619⟩,Z3506⟩⟩,⟨⟨⟨(R u86 Z285 86),Z3775,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1125 86),(R Z5041 u112 112),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z1976 u98 98),Z5856,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u126 Z2806 126),(R Z7447 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4095 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1390 91),(R Z5341 u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2196,(R Z6370 u98 98),Z2196,Z2196⟩,⟨(R u121 Z3046 121),(R Z7690 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z679,Z4474,Z679,Z679⟩,⟨Z1634,(R (R Z5584 u56 56) u120 120),Z1634,Z1634⟩,⟨(R u109 Z2443 109),Z6682,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3337⟩,⟨⟨(R u65 Z845 65),(R (R Z4712 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R Z5723 u107 107),Z1823,Z1823⟩,⟨Z2649,(R Z7128 u28 28),Z2649,Z2649⟩,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38541 ok38541)
