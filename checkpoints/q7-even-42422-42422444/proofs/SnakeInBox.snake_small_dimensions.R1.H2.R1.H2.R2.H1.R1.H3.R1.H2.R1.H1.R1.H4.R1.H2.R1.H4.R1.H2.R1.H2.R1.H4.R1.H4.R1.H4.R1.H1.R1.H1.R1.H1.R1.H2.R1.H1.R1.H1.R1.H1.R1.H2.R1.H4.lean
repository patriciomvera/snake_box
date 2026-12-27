import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39826 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 8560181070686570725444) (lf 90117)) (node (lf 35736342732817) (lf 8486421091800106762264) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111747289283) (lf 900822184887795766) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024035) (lf 7231817312605183361044) (lf 6913024035) (lf 6913024035))) (node (node (lf 80999653353768227677749252) (lf 83571943850008) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994520702000933650442) (lf 7527136358968959959068) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214411) (lf 8265060181606887161914) (lf 13893214411) (lf 13893214411)) (node (lf 1007699) (lf 765694405930991638) (lf 1007699) (lf 1007699))) (node (node (lf 12013756563) (lf 119852807651339) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605737) (lf 954868679756480552) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632368042000) (lf 9150593979034708475980) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3383707) (lf 891809487940616224) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 123154363039840) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044787617948) (lf 8265123224305089069100) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12691900407449987481624) (lf 8191020978444014092300) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3178801) (lf 7674728331454972461094) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 85765396955164) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347394) (lf 1116998268757737526) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407277777095) (lf 7674584206371291693076) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647185) (lf 85765396856843) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 9150503880653881835548) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140421) (lf 1035930177333149754) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121147447) (lf 999881586957287446) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235091) (lf 123151745204235) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 1008922871206674472) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 136353669906516) (lf 5704933443) (lf 5704933443)) (node (lf 3293455) (lf 936857579513495584) (lf 3293455) (lf 3293455))) (node (node (lf 8043618171440365453450) (lf 7526974227183351070744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96114251527134608588390430) (lf 442420) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 120410617757850) (lf 8781343810401557757964) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391803) (lf 891806190613872682) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 85765531271196) (lf 11611185315) (lf 11611185315)) (node (lf 4899528773) (lf 14227767350) (lf 4899528773) (lf 4899528773)) (node (lf 57731273269289) (lf 101165002588180) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695879) (lf 94567060045864) (lf 1695879) (lf 1695879)) (node (lf 103915728511117) (lf 1035913684658733084) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713499443340) (lf 954868682575216704) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905708339384) (lf 7305658335394219212826) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1252017190694215698) (lf 102263037575179) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11437512784544503578646) (lf 11543150636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632852) (lf 15436071014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326235) (lf 7305703376888051138596) (lf 3326235) (lf 3326235))) (node (node (lf 103914386186389) (lf 8264916047727113371672) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421873) (lf 1008911876090232884) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825364451407) (lf 8560036924712169029644) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342661) (lf 1044931877553242160) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188972293469110276) (lf 3539325) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 126455515504774) (lf 981870486713974812) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912455614661) (lf 7379562422871689527354) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 1044916484390453268) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 837764092583575563) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 102258474139688) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 116561655005256) (lf 16040730831) (lf 16040730831)) (node (lf 17249018081) (lf 909811793030365210) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233365) (lf 13422362635) (lf 48930482233365) (lf 48930482233365)) (node (lf 103916399583387) (lf 9150449846254446313516) (lf 103916399583387) (lf 103916399583387)) (node (lf 122059885166742) (lf 12349038680) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211559) (lf 7305703377987562766374) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 10200989720) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 14227767348) (lf 6644392003) (lf 6644392003)) (node (lf 53332690018337) (lf 7674737324360576057356) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490125) (lf 1044949475108126800) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 1044942872669519940) (lf 155659)) (node (lf 53330676293657) (lf 116558433779736) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758963909) (lf 1008908577555300406) (lf 13758963909) (lf 13758963909)) (node (lf 1605796) (lf 738671705165398036) (lf 1605796) (lf 1605796))) (node (node (lf 112710479126669) (lf 954846693215076376) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550774955) (lf 8486367050803601473564) (lf 12550774955) (lf 12550774955)) (node (lf 120410416439491) (lf 8265096210403906191418) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 891813891356016662) (lf 679987) (lf 679987))) (node (node (lf 15944596496403) (lf 1138740) (lf 15944596496403) (lf 15944596496403)) (node (lf 11215908654132681342992) (lf 918844280247222312) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085556937) (lf 13691240524) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260681) (lf 108863999754272) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 126452897923174) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 1008900882987483180) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 675616915825278988) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 8560181054193896308774) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 900805692213231644) (lf 11476967587) (lf 11476967587)) (node (lf 13490512067) (lf 1008916274136809526) (lf 13490512067) (lf 13490512067)) (node (lf 135805726941383) (lf 828753600833699860) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 837755296490422283) (lf 647215) (lf 647215)) (node (lf 11068262641749675245580) (lf 116558702215196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59928551661581) (lf 7822320312737077985344) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130791) (lf 792718200034033690) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 1138742) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959840803) (lf 1008926169741606952) (lf 3959840803) (lf 3959840803)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 114355115524128) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 85772107743256) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935583406) (lf 900822184887795764) (lf 105565935583406) (lf 105565935583406)) (node (lf 6241869853) (lf 101164465258508) (lf 6241869853) (lf 6241869853)) (node (lf 3244351) (lf 7305766433879904206896) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546787) (lf 918820090991247388) (lf 30239321546787) (lf 30239321546787)) (node (lf 5973286983) (lf 14630469686) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 8191210134026410508308) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842271574581133446) (lf 116557292929064) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846773498580123788) (lf 94561490010152) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 981890280339488832) (lf 5436465223) (lf 5436465223)) (node (lf 1007675) (lf 7305703371390492999706) (lf 1007675) (lf 1007675))) (node (node (lf 10268893331) (lf 954868679756480523) (lf 10268893331) (lf 10268893331)) (node (lf 16644571321) (lf 864785690750533676) (lf 16644571321) (lf 16644571321)) (node (lf 14295908548) (lf 747674512212148236) (lf 14295908548) (lf 14295908548)) (node (lf 3490077) (lf 101166076330020) (lf 3490077) (lf 3490077))) (node (node (lf 103364630364308) (lf 864774695634239512) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115557171377) (lf 954873077803057204) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321435) (lf 765688908372852748) (lf 15101321435) (lf 15101321435)) (node (lf 3260743) (lf 104465953390654) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188989886728962064) (lf 3441023) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 3288670247) (lf 85770363125788) (lf 3288670247) (lf 3288670247)) (node (lf 114362699792580) (lf 8265006138411358617658) (lf 114362699792580) (lf 114362699792580)) (node (lf 1648378493358686254) (lf 693636811892932630) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1204243) (lf 1008900880973791243) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 126450682740776) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1008916276150272072) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 891802890870751264) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 13690830859) (lf 101715094462613) (lf 101715094462613)) (node (lf 102816351084699) (lf 109962706092076) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108007568218308758) (lf 666609712812425228) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326247) (lf 882806693175001126) (lf 3326247) (lf 3326247))) (node (node (lf 12819095707) (lf 8043618169236979400728) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 14630469684) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517712) (lf 8560226075896518934540) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260753) (lf 7453376422963449479230) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 1044943972181147718) (lf 548883)) (node (lf 87046201075363972919820312) (lf 8486484142194890063896) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 14295867589) (lf 102263037575222) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616135) (lf 882786895388737556) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 10201653272) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550758563) (lf 7527172387765978988572) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 8265123232001670463546) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 855766398478565398) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 102263641554998) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544912) (lf 1117002666804314152) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 9150566961834990714964) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3195149) (lf 891817184522125344) (lf 3195149) (lf 3195149))) (node (node (lf 102814874558611) (lf 1106046) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956063) (lf 1116987274044571692) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584816600607743361050) (lf 828747003226963980) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3473717) (lf 1044926379995103270) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3260783) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 1008892084880736284) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 954875276826345526) (lf 13893165251) (lf 13893165251)) (node (lf 1108016365787996358) (lf 747678907909849108) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1302673) (lf 981870486713761803) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 119857237147676) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 900825487046672448) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13872496543863466164312) (lf 891797393312579610) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 954848893111279762) (lf 864793387331960843) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 29140480991253) (lf 15033172008) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 14630764634) (lf 1728707) (lf 1728707)) (node (lf 3277079) (lf 6494001601647080685604) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 864774695634141208) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844126878) (lf 1008908577555300404) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241820749) (lf 76971719786508) (lf 6241820749) (lf 6241820749)) (node (lf 3408193) (lf 7453376415266868084784) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 10469408796) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 15033172022) (lf 5436416069) (lf 5436416069)) (node (lf 16040681643) (lf 882786896731209748) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288473613) (lf 126453166161960) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 1116987273641295912) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 126456722931776) (lf 6375989323) (lf 6375989323)) (node (lf 1711434936395595868) (lf 936849887898239002) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1253401) (lf 12886007872) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 11543167020) (lf 1531963) (lf 1531963)) (node (lf 14967005383) (lf 84670247796762) (lf 14967005383) (lf 14967005383)) (node (lf 3244321) (lf 7674737337554715590692) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 1116976278525083672) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151792) (lf 954875276826345524) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321375) (lf 855785093665898508) (lf 15101321375) (lf 15101321375)) (node (lf 3457353) (lf 107764488273988) (lf 3457353) (lf 3457353)))) (node (node (node (lf 352267) (lf 9060024331) (lf 352267) (lf 352267)) (node (lf 57727649128485) (lf 7822257242551085383708) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 864793391492759610) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 891795194289324054) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 9060139060) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 900822184887795752) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412361) (lf 8265096220299510841420) (lf 53331750412361) (lf 53331750412361)) (node (lf 3252619) (lf 891803990382395424) (lf 3252619) (lf 3252619))) (node (node (lf 101165338640532) (lf 116557293273172) (lf 101165338640532) (lf 101165338640532)) (node (lf 846779546229620890) (lf 112161729380396) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426865737) (lf 6493920523659648335884) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 101166210547750) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 7822284261949826400280) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 15033172020) (lf 1613893) (lf 1613893)) (node (lf 12986944727638820388896) (lf 828744804740546580) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424597) (lf 909831584239665214) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1044949469739286608) (lf 1138821)) (node (lf 1335331) (lf 9150593950447406153752) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 981890277923356726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 6125057704176870785044) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 85770966990876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 900805695837372444) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 123157785346106) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 891795195497594902) (lf 958517) (lf 958517))) (node (node (lf 46732801122309) (lf 112159246352438) (lf 46732801122309) (lf 46732801122309)) (node (lf 105564995960976) (lf 13690830888) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322158224) (lf 9150593983432754987092) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162383) (lf 891820483057057824) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 702645107438092312) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705583) (lf 112155286749236) (lf 69823216705583) (lf 69823216705583)) (node (lf 120410684874907) (lf 7453178237092054122508) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408183) (lf 855777393594843178) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 29140078370853) (lf 7379472334386467536924) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 112158642372662) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 765693306419363860) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433739) (lf 10470121500) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 123155772080156) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 8043735284817523802176) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956300009) (lf 828752501724708890) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1237015) (lf 1035930177937129530) (lf 1237015) (lf 1237015)) (node (lf 1387172460461588500) (lf 1032232) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1744981) (lf 136354475212896) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 828755800930730020) (lf 3162395) (lf 3162395))) (node (node (lf 10478164982626875817996) (lf 10200875032) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028256) (lf 900825483422728244) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034767) (lf 828753600296828940) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522881) (lf 8560181059691454447664) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 10847144912193109418018) (lf 864776894657511452) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5973352521) (lf 126452293746742) (lf 5973352521) (lf 5973352521)) (node (lf 1654954) (lf 7674755343157132083220) (lf 1654954) (lf 1654954))) (node (node (lf 663569) (lf 136348502523944) (lf 663569) (lf 663569)) (node (lf 3154468903) (lf 119852807651368) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 1116998269160849472) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902529118) (lf 7305793443383040573466) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214797335) (lf 105562176995392) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957843482) (lf 102266124582956) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14966907031) (lf 101166076616740) (lf 14966907031) (lf 14966907031)) (node (lf 3195173) (lf 999889283538681892) (lf 3195173) (lf 3195173))) (node (node (lf 6375612447) (lf 918817891968008216) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 112158642372660) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 7305766414088694906892) (lf 1843297) (lf 1843297)) (node (lf 3293515) (lf 1044943977549987910) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1400971) (lf 702645114081869848) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 102265050841116) (lf 1400875) (lf 1400875)) (node (lf 12175256455500821782538) (lf 109963645616186) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1007735) (lf 828753600967917590) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 109960223064116) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 1008908577555300392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 119860458373196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3350935) (lf 101166478606368) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 119855828156506) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 8486457131592242069548) (lf 12685107357) (lf 12685107357)) (node (lf 53332287234073) (lf 7305577262904345001996) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326251) (lf 7674701309857208188966) (lf 3326251) (lf 3326251))) (node (node (lf 35736342749209) (lf 7822320290746845429784) (lf 35736342749209) (lf 35736342749209)) (node (lf 11953832472922519257092) (lf 16643981364) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17181712606) (lf 6125012668180596998164) (lf 17181712606) (lf 17181712606)) (node (lf 3211609) (lf 1044939574134636606) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 936856480538820676) (lf 155653)) (node (lf 53328528777233) (lf 918817895323631640) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758931139) (lf 918836583665713206) (lf 13758931139) (lf 13758931139)) (node (lf 15637979301) (lf 7305604288900155785236) (lf 15637979301) (lf 15637979301))) (node (node (lf 81000833945388945089052676) (lf 864774700399067160) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745468587) (lf 7822284264148849655836) (lf 11745468587) (lf 11745468587)) (node (lf 120410282221763) (lf 112162668904506) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007667) (lf 7305703369191469744150) (lf 1007667) (lf 1007667))) (node (node (lf 14161240211) (lf 123151745187851) (lf 14161240211) (lf 14161240211)) (node (lf 35737416572945) (lf 1008911876090232872) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858317001) (lf 1008918475173527628) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178761) (lf 96762929217568) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 123153758814219) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 119858310889516) (lf 1564735) (lf 1564735)) (node (lf 12691900407449987383320) (lf 8559955859918876213260) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211569) (lf 882796792335859750) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 85765531172892) (lf 3422871587) (lf 3422871587)) (node (lf 1468229558448218178) (lf 105561572507702) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131407277777063) (lf 738671708655091732) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385035) (lf 85771235524636) (lf 385035) (lf 385035)) (node (lf 59926672416805) (lf 918820094346887196) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 136351925076026) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523800679) (lf 1044917583902081046) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525670547) (lf 126452897726518) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 1035944469373550632) (lf 3557187619) (lf 3557187619)) (node (lf 6107586627) (lf 14228111444) (lf 6107586627) (lf 6107586627)) (node (lf 3326223) (lf 108857557303328) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 7822122132363240767512) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 136347495350324) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321755) (lf 738667307118886924) (lf 6510321755) (lf 6510321755)) (node (lf 3440955) (lf 855785096081817648) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 837755296490618908) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 1117009263874179126) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500509225) (lf 7231979442191768993812) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433759) (lf 3624206347) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 136349911810076) (lf 103915460010125) (lf 103915460010125)) (node (lf 114362968211596) (lf 8265123235300205346880) (lf 114362968211596) (lf 114362968211596)) (node (lf 140754200363192) (lf 747682206444732442) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1252030384833749010) (lf 102263910547514) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 11437512780695877238806) (lf 1116987273641361452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726246480931749908) (lf 16644030584) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3375389) (lf 792723700276658212) (lf 3375389) (lf 3375389))) (node (node (lf 103914386186381) (lf 94568200896536) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 12885426228) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 828755799320117260) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162439) (lf 1071953475720118320) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188989885655154692) (lf 3359103) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 1035923583015338118) (lf 1008892084880850972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 7527136375461634375738) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438291535) (lf 693636808134836246) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940557) (lf 864785690750451723) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 105557411676200) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 119860189937736) (lf 13893198023) (lf 13893198023)) (node (lf 17249018049) (lf 1044919782925336602) (lf 17249018049) (lf 17249018049))) (node (node (lf 5972893717) (lf 13422911560) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276715) (lf 864785694911365164) (lf 105015911276715) (lf 105015911276715)) (node (lf 135254830104726) (lf 114357464399952) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227943) (lf 7674638259462424887334) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 83571339870232) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1117009263874179124) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 891789697939456012) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178833) (lf 127555697705048) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 909835982286176326) (lf 286731)) (node (lf 53330676293649) (lf 9150539907251877609496) (lf 53330676293649) (lf 53330676293649)) (node (lf 14295834821) (lf 1035930175722176566) (lf 14295834821) (lf 14295834821)) (node (lf 15570862244) (lf 747678904554356756) (lf 15570862244) (lf 15570862244))) (node (node (lf 112711552868493) (lf 981868290710913048) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 105563585773596) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198019) (lf 116560715481146) (lf 13893198019) (lf 13893198019)) (node (lf 111830139851395718072385586) (lf 936849887629803542) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004465171) (lf 136348502523956) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215908654132681310224) (lf 954873077803057192) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912724066449) (lf 1117004866230616140) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293449) (lf 114361557975072) (lf 3293449) (lf 3293449))) (node (node (lf 87421711769747) (lf 16644104312) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211743) (lf 126455380754476) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608357357961290) (lf 6051225687487578062860) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375413) (lf 936839987864404006) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 918820090991149084) (lf 12013838499) (lf 12013838499)) (node (lf 13893181639) (lf 13422362678) (lf 13893181639) (lf 13893181639)) (node (lf 135805726941351) (lf 7231871355800711905300) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9961593105864873607178) (lf 864776894657298443) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11068532859376786292772) (lf 9150539909450900865052) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947140) (lf 8265042170506912530496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040055) (lf 101165404782618) (lf 2040055) (lf 2040055))) (node (node (lf 117108525670533) (lf 136348502523958) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 14630469672) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 1008926171754922074) (lf 14295916739) (lf 14295916739)) (node (lf 3162391) (lf 122052099637280) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521691) (lf 9150287705672744402968) (lf 51129505521691) (lf 51129505521691)) (node (lf 105565935583390) (lf 918836583665713204) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510321749) (lf 882782497342226444) (lf 6510321749) (lf 6510321749)) (node (lf 3309887) (lf 8560145030894435418160) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 954848888547082268) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028807) (lf 1117012562409111606) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 7305793440084505690132) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187857) (lf 119852807553035) (lf 1187857) (lf 1187857)) (node (lf 846771849111306380) (lf 900814488306286632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 123158187999296) (lf 6376005711) (lf 6376005711)) (node (lf 1007725) (lf 792718202718519322) (lf 1007725) (lf 1007725))) (node (node (lf 10671562903) (lf 981890277923356683) (lf 10671562903) (lf 10671562903)) (node (lf 136352328261784) (lf 900814488306368556) (lf 136352328261784) (lf 136352328261784)) (node (lf 14295908500) (lf 101164466003980) (lf 14295908500) (lf 14295908500)) (node (lf 3522845) (lf 1044936279626416164) (lf 3522845) (lf 3522845))) (node (node (lf 103364630364300) (lf 954846689523826712) (lf 103364630364300) (lf 103364630364300)) (node (lf 141300197695665) (lf 1008916274136809524) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195727) (lf 7305703363693911605260) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293511) (lf 1044939579503476798) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 57727649128487) (lf 7084387479601361141788) (lf 57727649128487) (lf 57727649128487)) (node (lf 127556839325892) (lf 8486367067296275890234) (lf 127556839325892) (lf 127556839325892)) (node (lf 1648386740299874350) (lf 8559982887014198624278) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1543675923) (lf 11543830572) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 442408) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 126457259802696) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 90165859352608) (lf 3187075) (lf 3187075))) (node (node (lf 101165338640532) (lf 1035944471588290644) (lf 101165338640532) (lf 101165338640532)) (node (lf 855787295844221098) (lf 9150485875051465343020) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287332425) (lf 6051198665889813790732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3424553) (lf 891813892429758502) (lf 3424553) (lf 3424553))) (node (node (lf 14966579355) (lf 102264782405656) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1117012562409111604) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 999876089399148556) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3342673) (lf 7674737351848366751806) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 1071965570348023878) (lf 548899)) (node (lf 87046201075363972919820304) (lf 119856968712216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 900825483422728246) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 891794094777696276) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552966797) (lf 1116976279532273688) (lf 112711552966797) (lf 112711552966797)) (node (lf 6862972516324592599178) (lf 8043681221830785957916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 119859250413626) (lf 1679437) (lf 1679437)) (node (lf 16510501042) (lf 7305793441184017317910) (lf 16510501042) (lf 16510501042))) (node (node (lf 46731190542357) (lf 102258474139659) (lf 46731190542357) (lf 46731190542357)) (node (lf 105564995961004) (lf 109959619084328) (lf 105564995961004) (lf 105564995961004)) (node (lf 8265082710607389065360) (lf 981901275455766612) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3244301) (lf 936853181466918944) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603027) (lf 1032203) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148527) (lf 102258474139700) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 7010456379322219577356) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506485) (lf 7305703380186586021930) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 801734203301724323) (lf 10469310492) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 15503777987) (lf 981896874993221686) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365787996326) (lf 8191102047635353419796) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1433745) (lf 981870490002604060) (lf 1433745) (lf 1433745)) (node (lf 103915728511147) (lf 9150566931048665137180) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 7822338327135587500096) (lf 114912724082885) (lf 114912724082885)) (node (lf 1693419988264583272) (lf 936833390257373210) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954846693886673028) (lf 900822189115768890) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1387172460461703204) (lf 123153758814248) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728659) (lf 1117012562812010586) (lf 1728659) (lf 1728659)) (node (lf 3293463) (lf 828753601907441700) (lf 3293463) (lf 3293463))) (node (node (lf 51129505521685) (lf 900803493189976088) (lf 51129505521685) (lf 51129505521685)) (node (lf 1581121) (lf 12482723892) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 7305649320498383061004) (lf 6241820701) (lf 6241820701)) (node (lf 3440961) (lf 7674737344151785357360) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012546469922) (lf 1116978477548339228) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5973286981) (lf 1117015860944044086) (lf 5973286981) (lf 5973286981)) (node (lf 1949898) (lf 7674737328758622568468) (lf 1949898) (lf 1949898))) (node (node (lf 5435957261) (lf 1105960) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 94566456066088) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 1035933475868033088) (lf 7449731147) (lf 7449731147)) (node (lf 2105533) (lf 101165405241370) (lf 2105533) (lf 2105533))) (node (node (lf 18143619768341) (lf 12885426187) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 94566456148012) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005335) (lf 12349038624) (lf 14967005335) (lf 14967005335)) (node (lf 3277089) (lf 891802892078989348) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 83571339853848) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119024) (lf 1008918473160097844) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967070927) (lf 891813890684928012) (lf 14967070927) (lf 14967070927)) (node (lf 3162443) (lf 936857586492899398) (lf 3162443) (lf 3162443)))) (node (node (node (lf 614411) (lf 112159246352395) (lf 614411) (lf 614411)) (node (lf 7046766629) (lf 8043618171436002656284) (lf 7046766629) (lf 7046766629)) (node (lf 50033081294923) (lf 7527172404258653405242) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 82469277925398) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 3624304651) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 918836583665713192) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 116561923440716) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260675) (lf 936839987327189024) (lf 3260675) (lf 3260675))) (node (node (lf 12349284502) (lf 116556688949259) (lf 12349284502) (lf 12349284502)) (node (lf 855786745484361882) (lf 918828890439909420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 48933972287513) (lf 828743704692031500) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244331) (lf 999900283486847014) (lf 3244331) (lf 3244331))) (node (node (lf 999903581552459926) (lf 105563317338136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734143692867) (lf 1117015860944044084) (lf 46734143692867) (lf 46734143692867)) (node (lf 141302345490641) (lf 7305586274501646270484) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490133) (lf 936853182003937342) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1071971067906162768) (lf 1204357)) (node (lf 2617548835) (lf 1008889887871205400) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1008911876090232886) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 6272631656766815633428) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980775231620) (lf 774704906874748956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926672416811) (lf 7822338307344378200092) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710789) (lf 9150593969139103825978) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023543) (lf 8191246163922941165590) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 116557292929078) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105564995944592) (lf 1117004865827602472) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 1008922873220038740) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211535) (lf 936856480001851424) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 6346382606463792283672) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823216672815) (lf 116553870131252) (lf 69823216672815) (lf 69823216672815)) (node (lf 122060489244874) (lf 7674539165976971395084) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424567) (lf 7305793452179133595690) (lf 3424567) (lf 3424567)))) (node (node (node (lf 172037) (lf 3359091) (lf 172037) (lf 172037)) (node (lf 29139809902597) (lf 8264916049926136627228) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535120453701) (lf 981901273039798326) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 792714904183635988) (lf 1908841) (lf 1908841))) (node (node (lf 1695883) (lf 1116978478555529244) (lf 1695883) (lf 1695883)) (node (lf 103915460059277) (lf 9150593952646429409308) (lf 103915460059277) (lf 103915460059277)) (node (lf 114362968260804) (lf 8265096213702441074752) (lf 114362968260804) (lf 114362968260804)) (node (lf 141303956185273) (lf 7305649328194964455450) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 30238650343447) (lf 12482723851) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 136347898544168) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133264076821) (lf 15033417824) (lf 51133264076821) (lf 51133264076821)) (node (lf 3195163) (lf 765702102512386084) (lf 3195163) (lf 3195163))) (node (node (lf 10478164980977407000588) (lf 83571339755544) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047604256) (lf 918839882200645684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701915) (lf 7305658327697637818380) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 909823887658270768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 95668720124038) (lf 900805692213346332) (lf 95668720124038) (lf 95668720124038)) (node (lf 7047094345) (lf 16643981366) (lf 7047094345) (lf 7047094345)) (node (lf 15973564586) (lf 909808494495481876) (lf 15973564586) (lf 15973564586))) (node (node (lf 3288604689) (lf 8456044555) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 123151745187880) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 8265060189303468556360) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902529086) (lf 7453376403172240179226) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 48930482233367) (lf 105561572507659) (lf 48930482233367) (lf 48930482233367)) (node (lf 11585104749883086422042) (lf 9150422824656682041388) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16577716375) (lf 101166210834470) (lf 16577716375) (lf 16577716375)) (node (lf 3227941) (lf 828755801064947750) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 954846689523843096) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 981901273039798324) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051161) (lf 7453340366678639755276) (lf 53332690051161) (lf 53332690051161)) (node (lf 3342667) (lf 936859785516154954) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1663115) (lf 83571943735320) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 9150422815860589019164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 900822188511789114) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974947) (lf 7305658333195195957270) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 116557292929076) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 12482723880) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 9150566957436944203852) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3449251) (lf 891806189405683744) (lf 3449251) (lf 3449251))) (node (node (lf 50029859676187) (lf 119855223881739) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559213) (lf 116559775957036) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769369) (lf 7453151215494289850380) (lf 66526963769369) (lf 66526963769369)) (node (lf 3440941) (lf 855775194571587622) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293663) (lf 8265042148516679974936) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953868503918762827780) (lf 1032244) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 140752589668560) (lf 6493947549655459119124) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227993) (lf 7674737355146901635140) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 8560226106682844512324) (lf 286725)) (node (lf 53330676293661) (lf 8043735262827291246616) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295802051) (lf 954865381221548086) (lf 14295802051) (lf 14295802051)) (node (lf 1900740) (lf 7674539170375017906196) (lf 1900740) (lf 1900740))) (node (node (lf 81000834017446539126980612) (lf 900803497418096664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 8043645193033766928412) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758980291) (lf 918836587021303866) (lf 13758980291) (lf 13758980291)) (node (lf 811091) (lf 792716003695263766) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 1105972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 12885426216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085573325) (lf 126457528238156) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211529) (lf 1044931877552914464) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 15436144742) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 123156845821996) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 8781316788803793485836) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 7674737338654227218470) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 837755296490520604) (lf 6644097059) (lf 6644097059)) (node (lf 1468229558850879559) (lf 954873077803057206) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 135805324288199) (lf 8191093040436098662420) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385055) (lf 85770967105564) (lf 385055) (lf 385055)) (node (lf 59926672416781) (lf 8043735265026314502172) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 12483280954) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 738675003700281370) (lf 8523800631) (lf 8523800631))) (node (node (lf 86321931657349) (lf 1105974) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187603) (lf 14227767336) (lf 3557187603) (lf 3557187603)) (node (lf 6107586579) (lf 1117009264277127252) (lf 6107586579) (lf 6107586579)) (node (lf 3178773) (lf 1044943972181000224) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 8264843990133075312664) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 8456159284) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241869909) (lf 747674506507845644) (lf 6241869909) (lf 6241869909)) (node (lf 3506491) (lf 101166881636400) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 94569074278532) (lf 864776894657495068) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874311) (lf 116556688949302) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757367775272) (lf 7453340371076686266388) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1695903) (lf 102258474024971) (lf 1695903) (lf 1695903)) (node (lf 846773498580123812) (lf 10470015004) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 119859653066816) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 828755800259641370) (lf 1040507) (lf 1040507))) (node (node (lf 1252030385236410391) (lf 918839882200645643) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 136902151184537) (lf 94566456131628) (lf 136902151184537) (lf 136902151184537)) (node (lf 102762974726248130400518164) (lf 666609718516678668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3391773) (lf 855785095276511268) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 9150359763266782461976) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744825) (lf 1116998268757737524) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913288357932668928030) (lf 7010528436916257636364) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211591) (lf 891817192172601406) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188989886728896516) (lf 3383707) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 26940786663461) (lf 10469425180) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 7822284280641524072506) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438291503) (lf 7010456384819777716246) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14027202705) (lf 981879282806915083) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 119852807667752) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 981894678385999944) (lf 14966972619) (lf 14966972619)) (node (lf 17248821441) (lf 747687700647411744) (lf 17248821441) (lf 17248821441))) (node (node (lf 5972959257) (lf 1117002667811340360) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276699) (lf 7822320301741961707564) (lf 105015911276699) (lf 105015911276699)) (node (lf 135254024700054) (lf 5534689831825006821388) (lf 135254024700054) (lf 135254024700054)) (node (lf 3260711) (lf 792724799788285990) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 7084387477402337886232) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 116556688949300) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800609) (lf 8560181039900245147660) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211601) (lf 7305793463174249873470) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548875) (lf 3211615) (lf 936857580050448454) (lf 548875)) (node (lf 87045020344130017658339344) (lf 954846692342661144) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111478853765) (lf 12482723894) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 792714901499150356) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 1008889888475185176) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452195) (lf 9150449837458353291292) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 9150539925943575281722) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 101165136805910) (lf 2023635) (lf 2023635))) (node (node (lf 46731190509587) (lf 9060728884) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783085) (lf 1008916274136809512) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556881) (lf 8265123246295321624660) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326217) (lf 12348751904) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 16643981323) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956087) (lf 136350985551916) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357961242) (lf 6125012663782550487052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391797) (lf 8560226090190170095654) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3162479) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 954848888546983964) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 1117002666804314166) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 7305658332095684329492) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 954848891969896476) (lf 1187979) (lf 1187979)) (node (lf 11068532857727317475340) (lf 954848891365916700) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344237589254090412032012) (lf 109964048269376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023655) (lf 855768595756744730) (lf 2023655) (lf 2023655))) (node (node (lf 702645114753925252) (lf 9060728886) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12550824083) (lf 119855223881768) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 126458467762266) (lf 14295916691) (lf 14295916691)) (node (lf 3211543) (lf 127550328864800) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 702645113209454616) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 954865381221548084) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321741) (lf 891789696731185164) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 7305793455477668479024) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 56628003282983) (lf 981870486713958428) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852101) (lf 119855223881782) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712016073) (lf 7453367392674450538516) (lf 16712016073) (lf 16712016073))) (node (node (lf 139277) (lf 123154362794024) (lf 139277) (lf 139277)) (node (lf 846773498580074636) (lf 954857684640038952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 9150593972437638709312) (lf 7449747535) (lf 7449747535)) (node (lf 1007709) (lf 855785094605422618) (lf 1007709) (lf 1007709))) (node (node (lf 10671546515) (lf 1008911876090232843) (lf 10671546515) (lf 10671546515)) (node (lf 16644513944) (lf 981879282806997036) (lf 16644513944) (lf 16644513944)) (node (lf 117112082825364) (lf 936825696159399948) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178785) (lf 7305766427282834440228) (lf 3178785) (lf 3178785))) (node (node (lf 846763051944411276) (lf 981868287690702872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 869299194305118384) (lf 13422362676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025195679) (lf 792710506137124876) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342663) (lf 891820490707484740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 7046766631) (lf 7379535384781250838556) (lf 7046766631) (lf 7046766631)) (node (lf 127557309112518) (lf 105565599039546) (lf 127557309112518) (lf 127557309112518)) (node (lf 13503584176538181550126) (lf 101165136347158) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812111379) (lf 11543085067) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 8456159272) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 136352864600136) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 792724797103849504) (lf 3195139) (lf 3195139))) (node (node (lf 10268885140) (lf 14227767307) (lf 10268885140) (lf 10268885140)) (node (lf 855787295844221082) (lf 7822338316140471222316) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769429) (lf 6124985642184786214924) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457321) (lf 909828290939273254) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 837753102030815256) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 119855223881780) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600452128) (lf 1044912086343942156) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375445) (lf 891817185730150462) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 9518817198302440800260) (lf 3342687) (lf 999910174259609674) (lf 9518817198302440800260)) (node (lf 87046201075363972919787536) (lf 981868290106933272) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758931077) (lf 918839882200645686) (lf 13758931077) (lf 13758931077)) (node (lf 57731273252903) (lf 936830091722489876) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 6346382602072256233604) (lf 83571944439832) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 8265042150715703230492) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 9150566947541339553850) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 882787996242837526) (lf 991349) (lf 991349))) (node (node (lf 46732801155093) (lf 105557411676171) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318457409680) (lf 954875276826345512) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 8486511196778003169364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260685) (lf 104459510726688) (lf 3260685) (lf 3260685))) (node (node (lf 120409073885339) (lf 1138814) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148511) (lf 105557411676212) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066907) (lf 7231817308207136849932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522869) (lf 792726998811541546) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1116978477548240924) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 1008918473160097846) (lf 15503843527) (lf 15503843527)) (node (lf 1071984270166769830) (lf 6494019607249497178132) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1695889) (lf 1008892087498440732) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 981870489130188828) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 8043699256020504772672) (lf 114912724082829) (lf 114912724082829)) (node (lf 1693419988264583256) (lf 84668301180954) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 954848892909928580) (lf 954865384644313146) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387172460461703188) (lf 15435874344) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569923) (lf 126458870415456) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 7305658340891777351716) (lf 3326231) (lf 3326231))) (node (node (lf 51129505521677) (lf 918817891967893528) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738356162593) (lf 1116994970222805044) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241755165) (lf 738667310608580620) (lf 6241755165) (lf 6241755165)) (node (lf 3473729) (lf 891809489148756016) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794660253730) (lf 85770363109404) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 7047028805) (lf 123153758814262) (lf 7047028805) (lf 7047028805)) (node (lf 1949866) (lf 891794095985967124) (lf 1949866) (lf 1949866))) (node (node (lf 270353) (lf 327691) (lf 270353) (lf 270353)) (node (lf 4228259887) (lf 3624304680) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 136352327729216) (lf 6375989319) (lf 6375989319)) (node (lf 2097340) (lf 7305766421785276301338) (lf 2097340) (lf 2097340))) (node (node (lf 1677910037) (lf 12886040640) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 7084387488397454164012) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14161600663) (lf 104461456883744) (lf 14161600663) (lf 14161600663)) (node (lf 3293473) (lf 8560181053094384680996) (lf 3293473) (lf 3293473))) (node (node (lf 2214846487) (lf 837753097467379736) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620096901296) (lf 13690830900) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14967070879) (lf 936849886958714892) (lf 14967070879) (lf 14967070879)) (node (lf 3195211) (lf 108863999901766) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155211) (lf 123154362793995) (lf 1155211) (lf 1155211)) (node (lf 7046832169) (lf 8264979100320919928860) (lf 7046832169) (lf 7046832169)) (node (lf 50032947060803) (lf 7822320309438543102010) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407076245678) (lf 6493992586751244533782) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 102263641554996) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 954865381221548072) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395921) (lf 9150539935839179931724) (lf 53331750395921) (lf 53331750395921)) (node (lf 3293443) (lf 91265370996768) (lf 3293443) (lf 3293443))) (node (node (lf 12349284500) (lf 14630469643) (lf 12349284500) (lf 12349284500)) (node (lf 12953559227) (lf 8043735273822407524396) (lf 12953559227) (lf 12953559227)) (node (lf 66526426865689) (lf 7010429357724455305228) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260715) (lf 1044936279760633894) (lf 3260715) (lf 3260715))) (node (node (lf 18144022470681) (lf 9150449835259330035736) (lf 18144022470681) (lf 18144022470681)) (node (lf 46734412161093) (lf 123153758814260) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668560) (lf 675621313871790100) (lf 140752589668560) (lf 140752589668560)) (node (lf 3539285) (lf 8191291221909447508030) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1044957166320730200) (lf 1335429)) (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 1035933474257109046) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118569510) (lf 6493992585651732906004) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 253969) (lf 774704907143184412) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 8265060165114212745244) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1008908579568877626) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 8560181045397803286550) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980732527781374738436) (lf 116553870131211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 112158642372648) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 126458065109076) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 107758045659168) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 702645108377616408) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216672799) (lf 119852807667764) (lf 69823216672799) (lf 69823216672799)) (node (lf 122060489244826) (lf 693631314334793740) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522871) (lf 7453376411968333201450) (lf 3522871) (lf 3522871)))) (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (node (lf 10773096719422698307588) (lf 94568469331996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933166964805) (lf 1008922871206674486) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 855785094202769428) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302663) (lf 85770967695388) (lf 1302663) (lf 1302663)) (node (lf 103915728511141) (lf 1008892086894460956) (lf 103915728511141) (lf 103915728511141)) (node (lf 936861435992506508) (lf 116561118134336) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140754200477928) (lf 738675007189975066) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 30238650327059) (lf 1116994971229945914) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638307581975) (lf 94561624293420) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 1117015861346893920) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244315) (lf 828759099465662500) (lf 3244315) (lf 3244315))) (node (node (lf 10478164982626875768844) (lf 7822194189957278826520) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926222913568) (lf 954868679756480564) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701903) (lf 7674593209172499939340) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195205) (lf 936845485422542896) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 918820090991263772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 1032246) (lf 7047159881) (lf 7047159881)) (node (lf 7315497005) (lf 936830092259754004) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 94567060127788) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 426024) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 112163608428616) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544902398014) (lf 7674737332057157451802) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972893719) (lf 1008916274136809483) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559979) (lf 837764097147093036) (lf 105016045559979) (lf 105016045559979)) (node (lf 16577519767) (lf 101166881923120) (lf 16577519767) (lf 16577519767)) (node (lf 3309861) (lf 828759099599880230) (lf 3309861) (lf 3309861))) (node (node (lf 4228112411) (lf 981868287690719256) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1008922871206674484) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051105) (lf 855760900920426508) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391821) (lf 114361558040656) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 83571943833624) (lf 1155085) (lf 1155085)) (node (lf 10994466657705893576714) (lf 837755301054070812) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 113813212455107) (lf 7822338323837052616762) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 747680007421476886) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 116557561364532) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 1116994970222805032) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292496) (lf 981896877409255500) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3514795) (lf 93464394285088) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 15033491552) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953559197) (lf 9150539918246993887276) (lf 12953559197) (lf 12953559197)) (node (lf 66526426767385) (lf 7674512144379207122956) (lf 66526426767385) (lf 66526426767385)) (node (lf 3457325) (lf 8560145025396877279270) (lf 3457325) (lf 3457325))) (node (node (lf 35736342732825) (lf 109961363914776) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111478853827) (lf 136347898544180) (lf 117111478853827) (lf 117111478853827)) (node (lf 17181712592) (lf 828747003763834900) (lf 17181712592) (lf 17181712592)) (node (lf 3277145) (lf 891820484265033796) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 999906875724726340) (lf 548869)) (node (lf 35736342700049) (lf 8265096191712208519192) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111747322053) (lf 981886979388424246) (lf 117111747322053) (lf 117111747322053)) (node (lf 1900708) (lf 693635712381304852) (lf 1900708) (lf 1900708))) (node (node (lf 95118293082253) (lf 954846692946640920) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611234467) (lf 8265006121918684200988) (lf 11611234467) (lf 11611234467)) (node (lf 14698520779) (lf 8043735281518988918842) (lf 14698520779) (lf 14698520779)) (node (lf 811059) (lf 855785094336987158) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 425995) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 105561572507688) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085573321) (lf 136353133035596) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227913) (lf 104465953177632) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 15435874315) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 9150593961442522431532) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909905947) (lf 7305586270103599759372) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260721) (lf 891803991590617126) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 864776894657396764) (lf 11208532131) (lf 11208532131)) (node (lf 1468229558850871362) (lf 981894675969933366) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 128108608413863) (lf 6494001592850987663380) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647199) (lf 85765531074571) (lf 647199) (lf 647199)) (node (lf 59926403915789) (lf 8265096193911231774748) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1116994970625966138) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798647) (lf 747682203089240090) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525703317) (lf 442379) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959873587) (lf 116556688949288) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 123159932829786) (lf 1745107) (lf 1745107)) (node (lf 3195157) (lf 111056580591648) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 8486204919017992585240) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299262110) (lf 864793387331960884) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241869901) (lf 792710503452639244) (lf 6241869901) (lf 6241869901)) (node (lf 3522875) (lf 1044936280431722544) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 900805692213329948) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1008926169741606966) (lf 5436416071) (lf 5436416071)) (node (lf 16712016103) (lf 855765298966937620) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695919) (lf 109960223064104) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 1116978477951549468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 9150566950839874437184) (lf 5436465227) (lf 5436465227)) (node (lf 1007707) (lf 765696604954247194) (lf 1007707) (lf 1007707))) (node (node (lf 1252030385236402194) (lf 954868683179196480) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12886417560) (lf 837764092583657516) (lf 12886417560) (lf 12886417560)) (node (lf 117112149942421) (lf 666609718919331852) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440925) (lf 891813892295540772) (lf 3440925) (lf 3440925))) (node (node (lf 86321998758028) (lf 837753097467363352) (lf 86321998758028) (lf 86321998758028)) (node (lf 141300197744817) (lf 105561572507700) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913288357382577569822) (lf 7453250294686092181516) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227975) (lf 936853188446388286) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188989886728962052) (lf 3408255) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 2751782949) (lf 1116978477548355612) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035269) (lf 8043645209526441345082) (lf 128107132035269) (lf 128107132035269)) (node (lf 1648386740300070958) (lf 7305604289999667413014) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 114361021636748) (lf 1008900883591462956) (lf 114361021636748) (lf 114361021636748)) (node (lf 11879702695) (lf 123151745204264) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 123158724870216) (lf 16040714443) (lf 16040714443)) (node (lf 141303889002688) (lf 792723697592205344) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10330573015638421454868) (lf 109960223506504) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015911211163) (lf 8265042159511796252716) (lf 105015911211163) (lf 105015911211163)) (node (lf 135254830006422) (lf 5682263784414951669772) (lf 135254830006422) (lf 135254830006422)) (node (lf 3309863) (lf 855785095410728998) (lf 3309863) (lf 3309863))) (node (node (lf 10671579287) (lf 7822257240352062128152) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1008926169741606964) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 936825694213242892) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244369) (lf 882809986475393086) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3244383) (lf 8560226107782356140102) (lf 286739)) (node (lf 87046200935750735069642768) (lf 8265123213309972791320) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13490495621) (lf 1116994970222805046) (lf 13490495621) (lf 13490495621)) (node (lf 61029942616163) (lf 101165002129428) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 112710479093893) (lf 1035911486239457304) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550791339) (lf 864776898818342940) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 954865384040333370) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 7305766419586253045782) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122323) (lf 8456142859) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751766673) (lf 13422362664) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 119860995244116) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178765) (lf 127555697704992) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 16644137080) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956079) (lf 11543756844) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584825608357357895706) (lf 6272586616372495335436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424565) (lf 999890383050309670) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 981870486713860124) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 109959619084342) (lf 15503794375) (lf 15503794375)) (node (lf 135805189808295) (lf 7674593213570546450452) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 954848892238331932) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786243596) (lf 8265123215508996046876) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114947084) (lf 9150485886046581620800) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2039929) (lf 882790193923620890) (lf 2039929) (lf 2039929))) (node (node (lf 7822122132367603810436) (lf 8456159243) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 102266595197074) (lf 1035951066443415592) (lf 102266595197074) (lf 102266595197074)) (node (lf 1794259) (lf 136354072559706) (lf 1794259) (lf 1794259)) (node (lf 3227927) (lf 130849266401312) (lf 3227927) (lf 3227927))) (node (node (lf 51129237069845) (lf 83566507917336) (lf 51129237069845) (lf 51129237069845)) (node (lf 105565935485086) (lf 981886979388424244) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321693) (lf 936825693675978764) (lf 6510321693) (lf 6510321693)) (node (lf 3375425) (lf 882802289893998640) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 56628540153895) (lf 1008892084880834588) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874309) (lf 1035951066443415606) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 7674728321559367811092) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 2214731789) (lf 123151745089547) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 11543085096) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1008911878103760960) (lf 5302214727) (lf 5302214727)) (node (lf 893021) (lf 891813891624452122) (lf 893021) (lf 893021))) (node (node (lf 711652314142883974) (lf 1035933476472012864) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136352328261784) (lf 1008900880973873196) (lf 136352328261784) (lf 136352328261784)) (node (lf 14295793812) (lf 1044912087619141644) (lf 14295793812) (lf 14295793812)) (node (lf 3211553) (lf 855774095059959844) (lf 3211553) (lf 3211553))) (node (node (lf 103364630315148) (lf 10200973336) (lf 103364630315148) (lf 103364630315148)) (node (lf 1153027620231151800) (lf 1117002666804314164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321423) (lf 8560081960708442816524) (lf 15101321423) (lf 15101321423)) (node (lf 3408201) (lf 936856486981271620) (lf 3408201) (lf 3408201)))) (node (node (node (lf 221195) (lf 83571943604235) (lf 221195) (lf 221195)) (node (lf 3288670245) (lf 7527109337371195686940) (lf 3288670245) (lf 3288670245)) (node (lf 127557309112516) (lf 9150449853951027707962) (lf 127557309112516) (lf 127557309112516)) (node (lf 13503584176538181550126) (lf 855766396733489174) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812127763) (lf 94566456066059) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 864793387331960872) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 13422805064) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 101166210138144) (lf 3227907) (lf 3227907))) (node (node (lf 101165338640532) (lf 1117009264881107028) (lf 101165338640532) (lf 101165338640532)) (node (lf 855787295844155546) (lf 8265060173910305767468) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287332377) (lf 6272559594774731063308) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162411) (lf 936849888703545382) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 7527136356769936703512) (lf 14966579351) (lf 14966579351)) (node (lf 945866985711370435) (lf 1035951066443415604) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 12986944728738332016672) (lf 675621310113693716) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391829) (lf 8560181067388035842110) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 999913472794493008) (lf 1106053)) (node (lf 87046201075363972785569808) (lf 123155503644696) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14295801989) (lf 954868679756480566) (lf 14295801989) (lf 14295801989)) (node (lf 61029808365607) (lf 81369766297620) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7526974222789667537028) (lf 83571339624459) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 109961632350236) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162635) (lf 981886981804605498) (lf 59928820162635) (lf 59928820162635)) (node (lf 958549) (lf 7674737329858134196246) (lf 958549) (lf 958549))) (node (node (lf 46732801187861) (lf 109960223064118) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544912) (lf 1008918473160097832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 123159530176596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326221) (lf 999903577189629984) (lf 3326221) (lf 3326221))) (node (node (lf 120409073901723) (lf 136348502573176) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 109955995058228) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 7305604284502109274124) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 855785095679164458) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 85770363011100) (lf 29139809902627) (lf 29139809902627)) (node (lf 8486430125394151096454) (lf 13690830902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108013067185733798) (lf 7010528441314304147476) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1302667) (lf 10469212171) (lf 1302667) (lf 1302667)) (node (lf 103915460059301) (lf 8486511165991677591580) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 112163071557696) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988130267224) (lf 6493992588950267789338) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 954848893111279748) (lf 981886979388424203) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11363716796102272647188) (lf 16643981352) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698569875) (lf 1035951068054077536) (lf 14698569875) (lf 14698569875)) (node (lf 3522841) (lf 747687704002871332) (lf 3522841) (lf 3522841))) (node (node (lf 10478164982626875818004) (lf 1008889885857480728) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926223028272) (lf 102263037575220) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 6494001588452941152268) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 8191246178216592326704) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109426215) (lf 837755296490635292) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 57730333810761) (lf 15435874358) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973564586) (lf 8191246162823429537812) (lf 15973564586) (lf 15973564586))) (node (node (lf 401425) (lf 1138728) (lf 401425) (lf 401425)) (node (lf 7449485359) (lf 112155286732840) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 12885934144) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 855768597501820954) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945346069) (lf 1116998269764829248) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751532957909018) (lf 7527109346167288709164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577716423) (lf 104461859536928) (lf 16577716423) (lf 16577716423)) (node (lf 3326241) (lf 936838888352776228) (lf 3326241) (lf 3326241))) (node (node (lf 4228128799) (lf 864774695634255896) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1117004865827602484) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 101164465717260) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244363) (lf 999907981276201030) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1269899) (lf 702645113813434392) (lf 1269899) (lf 1269899)) (node (lf 10920940892388331929636) (lf 8486340029205837201436) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12175202411205714526218) (lf 8265042167208377647162) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974965) (lf 738672808166719510) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 105557411659787) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 981886979388424232) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 954875279644983372) (lf 53331750363153) (lf 53331750363153)) (node (lf 3318163) (lf 1044926379994693664) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 14630871130) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 8265096202707324796972) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769417) (lf 7231790286609372577804) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309867) (lf 1071957877524906022) (lf 3309867) (lf 3309867))) (node (node (lf 35736342749213) (lf 864774699795087384) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926090784102505085681668) (lf 15435874356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101313232) (lf 6051225691885624573972) (lf 15101313232) (lf 15101313232)) (node (lf 3178841) (lf 999903577189843006) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 6644080675) (lf 10201579544) (lf 6644080675) (lf 6644080675)) (node (lf 1468216364308684866) (lf 12885426230) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 135805726957799) (lf 7010501419716539875348) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385041) (lf 85770967089180) (lf 385041) (lf 385041)) (node (lf 59926403964965) (lf 112160655638556) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 126456320278586) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147495) (lf 936831191771381782) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657363) (lf 119852807667723) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 981901273039798312) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1035944470984310868) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 909835981346619424) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539944263818) (lf 6862891440528599253016) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 123151745204276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489179290) (lf 8191048000041778364428) (lf 122060489179290) (lf 122060489179290)) (node (lf 3359035) (lf 7674737340853250474026) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (node (lf 10773132748219717271556) (lf 774704906270769180) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 57729259987013) (lf 1035944469373550646) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 891813891221798932) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433735) (lf 85770362912779) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 126454307012636) (lf 97318390243469) (lf 97318390243469)) (node (lf 114362968260748) (lf 9150539929242110165056) (lf 114362968260748) (lf 114362968260748)) (node (lf 140754200477880) (lf 828753601236353050) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10256632915856673923090) (lf 102263642112058) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11437512784544503578662) (lf 837764092583641132) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632900) (lf 136354877866086) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3277083) (lf 7010555471708161441828) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 8043555118842196099096) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 981890277923356724) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701855) (lf 747674509863337996) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227973) (lf 999895880608448560) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899282969) (lf 3506557) (lf 4899282969) (lf 4899282969)) (node (lf 126455045701766) (lf 954848888547098652) (lf 126455045701766) (lf 126455045701766)) (node (lf 99135754527527676485877828) (lf 136347898544182) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 200118431744044) (lf 999880487445659668) (lf 200118431744044) (lf 200118431744044))) (node (node (lf 5436219409) (lf 94561624227851) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 136347495333928) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 8265096218100487585864) (lf 14966989007) (lf 14966989007)) (node (lf 14093884496544365527102) (lf 891797394520850458) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214797333) (lf 13422878792) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559963) (lf 105564659515436) (lf 105016045559963) (lf 105016045559963)) (node (lf 135254830104774) (lf 114361558327376) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162407) (lf 7010555472807673069606) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 1008889885857595416) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 1035944469373550644) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018385) (lf 7305793435686459179020) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457357) (lf 999913478834339920) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42334217805837) (lf 83572212269080) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994520702001000833034) (lf 7379562406379015110684) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 120410416455883) (lf 8043699252721969889338) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 7305676347593705472022) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 119855827861556) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 102263037575208) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396644407632502259728) (lf 123158993305676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3547567) (lf 101166881308704) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 15033171979) (lf 50029725442067) (lf 50029725442067)) (node (lf 12684992669) (lf 954857687458938924) (lf 12684992669) (lf 12684992669)) (node (lf 12691792317210304249880) (lf 666609716570521612) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3506477) (lf 7305793449980110340134) (lf 3506477) (lf 3506477))) (node (node (lf 53328528777241) (lf 8265060162915189489688) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490495683) (lf 864793387331960886) (lf 13490495683) (lf 13490495683)) (node (lf 6913024067) (lf 7010456383720266088468) (lf 6913024067) (lf 6913024067)) (node (lf 3342681) (lf 8191246189211708604484) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p39826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c18a425b818602f412d50518bc641428d3d1390fcd469613a844b0de145d60ac9174a3471c6405551a1852a0c1a86dd0db04a920f642c883d0d15467e1c38ae0a33b099c01e8060a33744e43c2519982b2035413482d30ebd465e01f845500c544761da830aa1cf178c27f475f8ebe204c3b38253001e0014873475f8e161ccc88e42578ebe095a877c0ab21de08528cac0b101860c628c9c29506214646397873ca1e7005405590f30dd91dde40987768f7f21043df518f84520b228c6c0f322851f363d687cca3170f0c18c46f98df202aa8c4c04f0572461e11482448e371c6c05550f5815643d40c25051815613fc8288718a30b45b41de5183a27608328a2c05322894606066808100c645fe89c8712a2fb03bc09f427b86a609ea867c05b219d45ee038827aa2bf09dc3b6884aa1431a548af476ba1421daa8bcc387076d45de43387a190b21e828bac0d503aa083409f91738e5e1d423bac8330ee945ae070916aa2e3038415f8310a2df0b9c18c512d80ea038415f912ca2db211c3d946f590261bd28b5c2bf062945a6173825aa2cf1acc8b2c6d1108a216442b51638f221db641c876c8dfb1bf43f950cf85ce433a8b0c51b0bd5457e34e86b2a2bb219c401c8591005456e35086b3067e09ac1db51598b6e158a857c72f0ee51e7e857879e908f212442351578e4202aa3f7c8590fdd455634c83210669454e1db90b5a16a1e7a8a8c3210665453e193839706ad218e432886321791c9e39388530e09453627080c8a29713b42eb514983da0ec28a3c1e9076145161138244a26f1a6489b514380b207b40a75137864244da8a0c71f0eca02ac3318258a27f09f405590f30ee11dbe428876ea27b0ecc185476390821d8a89dc75122732104383513184d244c289bc333213a0d5a89ac8650f3d44ce3b89119060d44c601d80608e23214c388502da1ae0c1a36ed02d0db944be34a902d21791c063808863214544b60278094a22b01c4110912104fa1d84886c8530ee11d7e88a87628df31c64428870e8def1f3405586f90e451bae3af87670dd61bdc38187cb221944ae38e80aa8de302ac38c871d0dd61bc438187c7221b4434032512990821f1a893c5d70abd44963b388130f95448e3c48306a243088412a511f87ba109a88ec061000604fa88dc081060a1c4488cc8530f05445e03d84db0191444e88980aa8e5f2104397511590821c72889c71f20ca04fa888c0ab0e3a443e378872f028d0c26055872106121e2637b8788a21b001c210472b90a21caa885c03d01aa0564884c06121ab02ac86a8702a20f0bcc882c05b04b5440e419873ea2031f0c3a650ff85de0ec2871d0e30ebd43f60ed813ea1f721443af473b90a61cea3e1c8510f8543e6055871d21ef1bc43e3841ea1eb1cec879c8530e3543c63a6820ea1df43543a6419f80ee067a876c0ef21d702ac38e90e98de21cbc0a047318e6220cc3b250e7827e0184872c72b21c7214438150e18e9e437e4298726a1bb1bdc3b350db8ece02ac37b8720834701dc0d150d98442094a0d1c0fb0345435e055878121ab214438c50d3816202cc1d850d180b60bcc867c22704b5433634e86db219740ac35850c9803e00cc12250c78db640b6431870110ab2154368479d80ee068a1d5c69d20590ea61d580c30751101e20385488dff1bfc3ce509da13a1e7a862c22f0d25421e1be9086a187192c35e46fd8dfa2132860c089098542fe0c081b6a17b1a74851508fa11e1e7a85dc8450f1b21643c646fb908e1bec3d983b6a173206c37e87b7077142de82f8034a16b1c043d750b38d4a1b72858c209077142be38087af077142b61dc834121571ebc3cbc8650f2d42a610283b8a14f149c852c1270a95428e36286dc8f1f1e3c1dc90a18df61eca84fc863213b21943c5509b866a418636890610f1d426621983ee8d6b1a5435a5097863e093c19f483f907e1a2a3f8c8490fe1200640088650e8542560808692a127201c40e87a4a1232194400508f90ca210a846c6fb0f360d02845c747211321243c750878112072a842c2ef0525420e24384baa10317a428dc84710922062288c511016a146a83fc6a5071a0cfa83ec01b0062106283dc22b04520dc283cc229056e0a4a83bc5590aa2041283ac0f7025941361f4904ca0e7327c31f8afa8d871b843615071860e1d7c4288780a0df0ddc1b8506d816202d42eb46c18d561b02835c37b0da941a602e86ad086d419e3e4906590661cc2831c4370c4a1a4a830c84910b5417e11586928ac31ab42b0805d09c610da82ec6ab0d79416e5c6905986ee328a82bc4ed0191415635486c0a0a7131c27e480b90a2202a5b0cb6106ee31ba828c8510fc5413e1758674a09b01ec27184908acf159c3468560a09717cc36a50498dca1b52823c5630ac21ab4822504380f60f94821504589ba017423083e3086d410e25984db0921410636883b710ae21643d8503f8d4215ec35a503d86fe1b5281dc37d0da940e6368880110ca215281bc22d05250aae15590358da21df441c885ca06718b413150318b461632283c5070a1e0322817c6950d3a1b1431b86390c761984816c6b30db640ae421902990ca218a813c1030339409634a86430aee1ada811c6950d421ad2296c52b0a5a00d2810c6c9064e0e141aa4263845a0bb4131501f849e09da358c6950d61) (ReplayFast.packedGroup 6 0x162a93ec1ed075d49ee10d919d21c6094a93cc0e5063149de1a883b0a4eb118c21b527389962072938c05903da0322937c3c90da949b6031926ba2fe020a934c70d0fd613fa933c05324cb03cc0b4812ca4c707bc0a750f18e5643c290bc2d9044201c48ab8777242d49861758310a4bf0bac18a517d8ee61cbc8be525d85ba44aa92dc3c70da949661e182e90631495e1d280c8a4ab0ba40f891e0a0af07c482b5141843a09f48a0823ca4a7083c3a98014880f149c20352518bce13e2927c3d9083d47f60f6805923f94936388874ea49700e40d49182a49316c4368524789da488a922c2d30c2619a282bc2f720ad490e89d820ea4830c841aa523f894a020a91ec7030e56482a91dc3330f1a1ec41db52398bce083a91bc141246b419400a523389ba144a918c2c30da948be1e286d4a45b01a4900d2010e0548ae1f18418a393207439187030f9a4722914c45900d147268e480648237210408d52278bc2083c8b9d1730281489640e90f0a4470bdc33a52218a7a047283dd07b0489487e0d28134a43b05048c88186a437009412252198dc20d3a90bc28106a20e9a8e8c2990072474290ad19900d1484e275921187c610da8d6c0d708b246b2907c68b0f154836079814ea417076c0778140a4130bdc903c4eb019148168328140a4070d441d983a6a4031cac42c51e381c612e404c51d184fa46e4030513385a20874899827ca38b1b443dc83b8a37b0f9c34950fd80c2439487e51ad899a13ea8d2c2f7075d468e03091998e061cac0a05181867e453e3cb878aa2831d6c3b9511b81a2010c150911aa26f1d948328146a25f056487e5125a24a108288ec0ef028d446e036911a8df301b437c46dd8d8a1b7288ac2e12281418e02e9062a21701cc8d246f7899e1bda873c1d5221515862b0856284f701c413d50cd81b24712859c4cb21cd40c616a911c90cb01cc8e845c789b2171a430c4d1223d217e362912e90bb01b48c043ab8d8a0eaa42dc05d23c521660ea91ac90a707548cc485180da46f2424c2d9222921063649136907f1b248a7483b80a6091241cc6c5219920de36290b28b1f1b1c2c7458b8d8e162a0c2c06f03090216036808484fb01c413e418780de061a0c4c06f03110206036808088ef01cc23b447980e611e2041c06d01050cde34c8336866b1a6419a43398d320ce22a2c6970a89150e34b85428a831a5c2a043338d320cca140c071050111ee039847a8d671a5435946d98d8a1b621aac6c906a9164636385908b1b1b1c2c648358d8e40c21adc6c906b50d66364835886af1b241ab46b78d2a1ada29fc6970a7d1b6e36286da8dbf1b1436f427f80e209fa419c849107d208e42488228f3721243cd482d90b220ea3eec8590fb91d1642c87448ddf210437747fb90821fea3adc8410eb51ca64208728903b21448d146e990a21ba23e9c85110591eee42887d28f731eec3dc47a78f761e9a3cac7bb0f291d2e3dd874a8e6f1eec39b481b903a206a403c81d100d1fce40e87f28fc320743f04749903a1d22412c83910491f7e41c87de8fa320e43e8468b90ca1a2a410c86510411eb63d68836904f1eb441348158f5a20523ffc7ad0ffd1fae3d687ea8f831eb43e04813902620d23aec8130eb9204641988108ffb20cc3fe475390661d4a379c8530de51bb642986ec8f7b214c3de475990a61d62368c8610da1215e42f86d09077215c368482b90ba1b42414c85b0da11a2e41d868a8cbf20a432f46f39056197a00ac6f300291bbe37780148ddb1bb400a46e98dd200528c1c0d5230543f607790fca3f3074c8fc516980b645a28a8c69922a1430e35490c2a3ff1aac35f508580f2421283ac05320e941e603c9078892301ec248409b80ea026a04cc075013140ce02d903284bf016c12f425d80b60972130c05b04c10a4e03c8292a06f01e481b443780ba10da0a7c059029d025e03a8096812b01d404a502780ee409a0cec0770339066e03b819a834301dc0d0426380b6098a8fec2f7229947ee0b2820ea307460c03051f980de03b40d38184a3ef12e428a51f58dce1b52383c70710821e1418551f38f221df641c877ca263035c898511985aa036c1da83048ee344643b851f18dca41aa8f7c1dd22fa45cc10651ed816619d28bec1dd067a45f23d5c5d70eeb14bc2d0473f8eea1cfa1e9c8130f550f361e986d307991f6e3d687da8e73214439c476780da0344150804301011bd600a86f50ecd47ae03b81eb23c147a6113871f85ea4412055c0ab0e3e20cc40885c2a3cf0e3452b51e58e3e02aa8f1c0e509ba03228f0c0e509be032237cc6f90109477e52b838d14d547761758318a3b70ed410651d980e244428ebc7c30e051bde03986f7236d47562498514a3a745cc10a51d187ba11ea12bc2570155436616c90d8a39f03943e351cd8f8a1f5642987d48f8f01e417280c88e3302ac38c88510e06019400290da8e3b02ac38c871d10a2210438187c72397018c8e4c007083d471e02d82e70191471622884f8a38744ec10a51c1816a031c18a475f867a1d7a8dfc33d222146f601c80848e4302ac3908813106a19b28ddc0b5063146e689c8772a34b035c26791a4a36f131c1ee8447084146ce8d980aaa36b111c21251b38e3a46c689c80648e471c8c05545c78dae171a8d7c295062946b60ac8140a35703cc09a51a98162)) (q (ReplayFast.packedGroup 6 0x69c0a9921c8ef309f43bc87ad0cd150d620b80530c1150ce96986b6a863070409b542f86fe072c0e780f50f3950b602c816c915b21dc443811710f9227ea16889f022a22b2a16c113022223eaa15c05b04ba00ac0644801900206e2a14c3750da94f8e33e867f27c5509e34e86b0a84b072c0e4804d01314c9632c93250ca5508e24384c0a633181c3028057263150861418654a83f197403f941d90561f7c258541b8246073aa0cc5a30b76162aa0bc37f01260b22a0ac3ff081e00d2a09c38d07715046028809aa7cf1a649f3540f885e18daa06c40b08d5438e8718064a81716dc2f654098d2a15dc2d792c2a80f1924302540580f601dc2cf524b83a6492aa01c3dd21e550060159104a6bf4d7c2f54dc39b8606a477c53ff8a1217f29fec6610db537f67078dfd035235ca9fdc8450f1a45529fcd17304294fde19a93f58f2a213c35a53f380ea01e416453f1863e044419a53ef863e0cd29f6c4d30e414fae70481a91ad511ce239847521e54fa634a839707554f9e8309150a5bf21143c6915091fb16ac34a856d10ae20a43f992de915f0df49d948898ade21fe28f854090f321e4457887f022e2222457c113022223f243cc8791146045445753e5a7ca057419e8e30a7cb057472353e38a824f8619a93df8f2a1fd29eec5290b414f6e00c802b04894f663cd813906814f5e01c8060a7ab0b2405c80ad06314ace26792b2a7a74f1435953d18d9220b29d3d3a71d994f1e35093c6a79f1e843cc508da11a21a29e6d3c506814eb63ca93aca79708d49e4c3f10c114f1e1a086b5278b1bfc42753c38a3212fa9e0c32121354efe2dd858ca77b01ec03b8774a2ff00e4031917f10a14eee1be81caa7731a841938335229e0d021e7c37d079d4ede3508327070a42b29dac07b00f219629d9c07500ee072a6cdc1b1034e366a9d8d3150a7d4ebe6eb81a91e191afe35586e30d7d4eb642786b2a757069c0d48d74a75306b46d853a79ba206a478353a585ce4e6a9d1c05101314e8634c878d105a0a9c19c539f84621a4a9cec07105a2455a9cdc22704b94c7698e837f012d473626783dd084e473423d46e984361ba293ac3e324e94e6626983dd0c32109a9cbc61908494e5603984d110394e4e16f81e522554e460ae8144a71f177c2e2538d83d20d9c0cd538b8d461b6a9c4cfd108a23f729c3c2e506294e1626e8514a7070b94158938184520a4a431c86310854dfe298937d8aae1a4a9b7c05926dd4dee24c84951aed4de61ee84cf08924dde954841ea6eb35fc0ae8d64a6e71b849b8c6ab068e1afa9b7c05d0acd4db6264844720cf419c212536b80721264041536980a604ca9b3c62d04b94d960ed80ef03094d8e14c913126c345fc040535f9036215a910c04924414d7603c82ef01914d6e22993598a7a15fa393c4530a7a1c9c031535786ca0ea29aac0eb01de359a393c72702394d4e080879ca6a30f6c3768704a69f1ec41dc51b9a37245ea9a6c299269708848bd534980ae00d29a3c21d053a45ea045c30f06f6022c164477185a20c143b8917aa68b0b4410e829704f94c862719320a68707a41b392e290330d9c842443f8b5617a440b88190fde211c2a28541087e19f43585341870609e41b5431b81c20262189c31b01660c4a99fd0890f654cf61cb90232056428a99dc093039d4cde99b83d4a67313b48275337a4aa17f299ac24f1ecd4cce2f59331903621aa997c6e30da904de07a819a826304dc00d8130a65b193482e532b87e214fa994c2ef075d4c9e2948548a64b0bc483c532381c6145a990c3e9086d4c7e2fe85f907aa49541e7531d81c6026298dc051096e4c661f28418a62f0c7c3ca8332a62b1fcc42b5313863e0e341db907f04ca0cca988c5bb0b4617aa987c5290a954c36294854ca6170e1c1ac53098d3a121c2cd9305a60a194a983c4110a994c1633085b70db14c0e18f838d06810f9e303860500ae0f9c20c53018a4e152a97fc4110c114bf62439294a5f717242ce52f98f464bde8449154a5eb16dc2ce52f3890e166a978c74910ad4bbe0ca859ca5db16ec2c752eb8fe6213435a52e9900a1fc42a052e78d120d6a972c69d0d694b8e17783aca5c3205c40c87ef25bf211c2a0867d0d694b7696e8334a58316bc96052dd8cfe1ad296dc5290b354b660ca92d78a5e167296ac3770da94af62d292bca5a745b41dc52d1822e06ea967c2890ca94b3636886790d694b2e42a8321226a0d6a964d1650d614b1e144836aa58b0c841ad52c3a2ca1ad2960c06f00da08140dc52bf908e1ad295ec51f0b21451e1778367228d4aee3e5912921ba44ac0058254a57301cc269881ca56f006c1225087a10e0df4064807503954936106924d01014ad60288096a5670f7422592b18842419e8eb806490c321848338146a55f06c404052ad807e035c13a845500c94aae01f844108424aa68eb8062a54f4a947da84531f594a9622084491f5d4a8e2e992a18a5e166a94fc1e701f6066a94ec595204d4a6e040924d041d4a660b4814ea52f078419e813ea3a3035c13482d90442474294ac52f0b92166a949c175029d44ce14b9132a5230c54947c0c70a294a360728314a51718a4349528985d20eba1f5c3eb0d25438e8718254a50f0cf407590d90e6204fa942c2e9078649e2941c4dd086d4a062938548a15f42bc140527f8a3e) (q (ReplayFast.packedGroup 6 0x3a4c7508419263a049c6f288dd29523fba46ec05900ba3a740ea815901aa016c7c482df067a1d7c48c8853114a099c7dc807f1eaa0af446e4ea180b2017474e805b1f1252a47f782df0ebe099ca628f549d27016402e8e9d00b63e2444094a9067a3fba6efc26724f50d76229948d1be617cc05f805d1d423c641ae88eba54e49bc93c435d80ba0164749805b1efe214c19e8fe506ba0efc36a435d817e02f41d386d500ba0ddc1ae81c511d63e6c14c8dde9d4302bc21c80c10a2a124ca468df30be6180c25c8ea111a63d8617d826929253a8636a80bd00ba016c02c8023002e3a84a14837d077e0f24a18812d1f523d847418f011b963d047648151067a035401c826721f93a8602e805b00b251cc7b08e831e02372c7a0815d01aa00e48ce87050e2221440418295053a06940d48f9307020d8476445f3817e01743728ea11f7a3efc2f992791f6d3efe02e94731f6611647da4fbd8dca02fc22384491e5617cca398fbc9e573efc80b4ea188720304057805b00b2035c7eb84470882112c22494d704d23ca480390171d42407430185151eb23cac24984b9007a0754a668dea9e531b9405f80bd00b217cc7948e9f10a60cf41d78ff2a9af3e3c2f98f8a9faf0174a6b8fd51fae11642f98fd2a9af1b843728348a9ab218c85054d386ee066aa68c5c92085533e150902ca99b0b4c10d82a12999071605780170389533637c8085083a1c4c3b18254a9970f2493c54c984ca517aa62c023002e009441d837f2989531e0ad81d5042953162088134a97f4eb49f754bd8b4a21fa9fad3f522a93c6e78c84471e3552aea5f8f56a91b0cec4be54638cfe0cd2807c8451cc31e349f74e57867a3faa725c05d00b63e1c22c8f849c43388422c845b20213886806845d201d37ce710805d1be6394c22c8e549be701747108e5708723ac472a84531c96017402c8df31caa05740b68e13004e005c98085c9083252f425c8e03038e52346bc4e2188961124730833b087252aca318e20a98709a44664e218882111c72794c30c063882a61c05b1c5e52fe13388cca95710e42208449088e52aaa5ec0c1017a02bc011879d033a0de48fb81cea957397c98085c91cba016401380170be639446fa8e1702da10640ac84b9295635fc0e38e07291b06a443b4225844a088c345433b8bb20cea47fc37d0259236645d820512ad10fe20e8254867752f431d8fa1087252fc22488d9087e1adc422884d0f1a206c2f785e90b4616bca4682350c060ce447f932711f508fe10d803d01aa0564429806106761c1419a8759047d406e06a805b00b23a7c7c58f5702b2075401e821b00c2460c38183b321f6406c1db94c185be1d7aa46c0d5018202fc057805b00b2146474f8f8b1eae05640ea803d04ce086c03091830e060ecc87d948d2037016c7c580591d3e0b4c429901b04a92366a5f8449088252f47d08439290a0304057805b0a323e2c80186031eae099c46c54bfa90a52fc2bb898aa97f3e8421c80c1015e0174a6054bd9f4210e406080af00ba52f4a5f845d2983146480654bf88720304057805d0a32403aa5ec44908963e8421c80c1015e146480c54bb8f1a0ce2a5cd4b908ba11247ec54b99faa112c7f1549588823f3a758c43928c507160e280949b2f365c75881ad1b59365e0d881a71b2d3e8622c94951f4152de0ac8df4a96b017402c8e7102aa384a983c527260d52ce34e86d8a963121c3294fa188a2116c22c844709e213dc7d054af85820c427d0c05d20223ff4791805900ba3a640ea805b1f0e00943018f5304ce00f48ce821b0e061c14395875910b2051411e800901de0cf414a90e71dbe3fb416c88191f4152b61c390bca1db076c87654ab817a008c0ce94490f3952a605f80bd077e0ebaa53c8450f1a0ccaa52d3fb0d6d528e0098005256151e61bc9478a94300fc031949f87f21ef438248c7922e093c463549d888e11447254df180b237c2a4dc5a30db9526622384511f99525e38187c3083d525602e8059088e3a640ac8f22a4770c7c91d52ab87b24aaaa49c05d00b6524679a826f1ec1406e05e805d00b23a7c806833d0c323fcc8d2901aa91f09a44695487818202f402e8059290d523618c8fbca9131aaca44548b80b6016473e81591de9522602e80590a4e1592a43c5650a5e175a7dfd2791f7d52169b780c1017a017402c85d70d5614bc2b24df1a90a05640af8df0a90b383c0aa8e6ca26f44dc12c54838046005c0995481876651caa3fc38d106e51f61db947b8f7221b299dc37f267551e60ca81c8a8ef1e3419a547581d643aaa39c0bf015e0c62a38c26d04ea3bb2456c37507a1227e44f88aca8df4f7c8aa546d80ba016474481591e113cf613482671e7951ae86d94698026109aa33c05d00b618daa32c05d04ce3d1aa31c0c1015e14628e5c7090f92111c8e554618ca218c2a2fc2d321b51bae3758254a15b076c0ee90aca8bb040407b81c8a8b70f6421e841ea8b3086ca2bc2e104a946c68d887e6a8ab1efc3eb545389d610da782c62727353bde78282691ded514625b944f87ca1242a26c2d701a244aa2cac5950f39512e86291048fb311dc33488130fb151261bc86d4a88f16240c4511d83b64472a22c1e322ad510e2988692a88302bc05683e500aa00d2a1fc597209950f616c8258a87707840a3543988fe4a8aa1bc1db01de) (ReplayFast.packedGroup 6 0x3e7c8ce821b05b246e22f9c023017a066c1a8805900ba3a5c02d8f851f66223489882690ebe1c0c7f5876f271a4d2c7cf436180ba016422c8e9906be392c0e281a508a20d8422c81b100ba17cc6f14875a40244c22f9c1c706be071443a8f7b0be521d644c888d015e005c04b80bd004606740ea819b06a211440af80d500ba12dc2cb8fad1ffe1b5413485e309961d7c43b8fe511fe21d244cc88d017a008c0ea819b06a211640af80d500ba226443b84c72015226603880731f3a3ec41b382690ebe3fa2446c05d00460b4c16f82d91f524e347c94877815e005c04a829503aa03ac0af80d50076017440e871b22261c0c886806122623764124943122f63e4a1b0c1a7034a057c06a805d015e016c02c80171b2e3b047678e671db2025c0ea84b71db63dec03984c71d9244c416990d4838f0d7c36985fd06be07140af803b020e05ac1b0888d00fa06c447381c71b0e3e8402d805d1f0a226443b826924360af47d9488d86be05ac1b081c5020e017444681c71b2e37847d088b4911b0d8436981c5224221dc7d088cd1bb20f2c73d487782be035401d80bf017a017402d80591f0a3a5c76e8f5103aa069c1339183113243f41d98379067a0e9c7f5436180ba016c73f83611bc236ec7d088772986372a43bc05b00ba36ec05f80af079623341888267057a36ca0b5c35f038a057c083805d00b23f4c0b58fa111190d860e281b11cfe239c0af803b017a01740118d871f423a3c0cd837706c2226c43b8f9e9d1f016c02e8f85017e02bc012837906fe0df41498f9f1d1e0c447d94e8f8362057c06a803b26c5361e0ea80d5017e02bc94d88b51ff20a541be831124363762473c1c500ba01647448e971b0e3e844734e7f817a02bc01180170386534c04a48e7817e017402c8025036222d41bc837f0526239c73f887785320a747a0435f817e02f402e805910ee07540e981d71d12399c7478e9b077e0d7c1d64e9b90ee075402c805d03b23a6c8258eb090ef10e406080af10ee14627a0c05d2436523c7a04e7b817e02bca574dd99ec20174a498dd384ce3d0243bc1c51bb21d446e9913902be017402d805910ee39ec953c0eb21d121dea41815f020e10e406080af00b244c40b688770a2a02fc057805d267612e418a92a69ba7374ca45548d82da21da6e9c1c502be035401d875122721d3c3888439018202bca468dd323aa020a90dc0172435523e05f80af07960c426e9c05d017e016c6e98dbb226240046e5548d82be02fc05e80af00ba016c01181a50362365c6dd819b22620dd41bb948c9bb317640e2815f01aa02fc05e80af00ba008c1078215034a06c41d994831b2e066ca45837706be37641da948d8622372aa45d04b26dd520e0d381a5017a02bc0118017012e12e425a9483252a0672a41c05d1db2114c76f527b836249eaa18c0af002e0ae404a52a580e20884376527b819e020a921d301110d448600b802524620912809c05d00b640463568636a0030f2c93c4853867a214a7fcc159248601827ebc6ad0ad13efe15080849f6f170c40a87349f370b4c8164f7ba8e60f2e1e5926e9eab213c35b4f53902a170a37ec6fd0d6d3a863ca83389d2b1a4434785689d2711242298fcc838b07146f9c5b726dd246635990bb066923fe05f80bd0dca0eba475c0d704d20b4c460c81d21d61c0c00180608f9f1b942fc45f380ba17cc22484471fb917ce7ea843f88b23f4a11fc449088e112c80c41c59be652342f981c50bfa17cc05f80af00b2008c00b86d5047e05cc1ae88ff062d0d76011801706fe04b211fc0bf29950716a46823f06ba1124220805b00b2071478e8fd11d2a3e0c95280d502b2075413482d30ebe52a47f3433b8442436a0e2d48d047e11241ae844b00ba016c02c81c529723cb47c88ea31f8203540ac81d504d20b4c3af94a91ff107166f9948d047e11241ae805b00b20cec7398e851cfa180c13482d31cee10fc0e28d890542230221fc0590892016c73e821b01aa02f4011801706ee0dfca18812d1cd2054403781d3233a1c0c87d843f10390cee6f9823f08920cec02d87cf1eca3c0c30180d502b207547a1803d04ce086c8ce87030e0a1c243b787590ea6083c10a83b311d6069402d8f65038a0e046e6835103523b2c1b08f9505b24d1a3e7cdf3047e112419d805b01ae523c77a948b0c06075479b803d04de01843848753041e08541d983b51ef61f3c1bb835f038a3b0c0d48dbe8f9f02fc05e83a686bb17cc36a423fa91a17cc2fe8df3291a17cc05e805d00b601641ae8fd51d323e1c79180d502b2075411f901104da1b543e78fb505a61d7c7f683bf234a18d4809861313091f3e02e802507921f3c7a9803d00ba016c7c3826d017e02bc03087050eb20c5c10d88eb852a08f246ec2d922411f3e15e883a847f016402e835d1d325234791815901aa016c7c38fd50be60cec05f823f1ffa00fc3e7806104d223aa3e7c05900ba3a6479181d502b2035405f80bd0e121d4c10a83b324f23ed41da83af1fd908fe31d805900ba0d7474c8f2303aa056406a805b1f0e13bc19d80bf07e2180c22f8f530f9e099c8ce878d0e121d4c10a83b324f208fc7da435d9be610e402e805908a60d747e681732906104406080af0a290d7622e8453291a37cc2f98439015e017402c8027002e0d747928e9d200203540ac81d50daa)))) (q (q (ReplayFast.packedGroup 6 0x26b29fcd4bb10894ea628f9418a72f00d4196938f8a661a4a9b6d33f07794d8e8448804a6c315b42a2534d861e0b329a5d2c5213a4542431c8630d694cf62048608a01f403c811531d8fea1e549f752eda5a6408a965c415255f090c304529d908e428294dcac3022e348294cd08906694a1e34a869717c549ee84493eea49b1054261523f905a21148504e4b8c2a392a913c3871081486e362882d108a509a47cc16b11f148063558692a3f71ab432751f7840a06da8e5c117040a385a8dcc0f5026946861028cd49cbf0e5c41f91770db5397670b8e5d0bc6397a8c1c54122eb1a2419a51718d924b2a8b2c6c50d3a4b0a898d1650d6d44863508ba4a23315ac2b68bce9ff303547fc47d989a61f6287ec5b5283d43c6352933ca197033c94d50bf83de4a4a859c1d9244d39fe06c8e7e9b9703546e541c781b6071a81fc0d923953bdea388ef6a06f01b4a26503181be0c2a80ec0d523f5406e265938ea02f03649b6486183c6218280ac1e1250d1bde06c86f69f7f010c7df48898b4a2222805c1df288d401e26b93969fff034c91f4fe981ca4e127f2c041255d3ef62d192ec84f70b6c13d4fb381ba42ca7d8c0db20613ea626788648b8f07942e3485d807221721d5c69507553e86117825e9b6707ac6d94f9f83d621ca7cec04124f53e4e17a93669f1f0e3441b4f8583e246927b0c0e32639214606688509eb31a5481f459583d616527abc6e123fd3d461a286be9e9b07ac94e4f4185da40da795c6190dd53ca60ca859e9e43065478fc59d0d220dc278dc06f00e24b1278cc4ed1e230bc40644f09832a39c2780c6470d793bee11391049de30b9c130471d8e3a000400693769dd3089c12f4edd801a107a76dc4910cb13b660ac94c09d63035c3754e9fa1ca018a74dc29722311baea5186ea9d3313b40f885d69d2f0884a1e4e8f80a604d2744c6e927523ad2710c0e50bed08fe11f8e209bc300e46f045958206165273fc4590bce13fa73dc21b05be094a738c5290b3904de0f581369caf16a485f4e4b8d3a432c36c4deb87620ebc1ba83709bc71884a294de1819a4d840304dd9820616643ce4dd3a92209a46e94dcb83b60564878912e9b77188c1304db389ca165c2eb4dad81f6450a6c3c4850ca523fe079929891cf1ab431848cd85120b1245ad191031117ce0288094895b01bc07781db21e50c462d684ac838b1864a2b416b80b2016c188816b038a112473e8439088e3a7c2f98e8504d2041c0b68e7302be21ea0e3c1b1038d2266389875b047922362d2851f0a7d222e36c902b0d6921de10d94c890eb041c98048738b2e0672437c1d510e91a2e0ea93f88bdf45ec3bb939c865306c4067924c862317bc0b5844708920c4402d8f8b1be6405c2fe816b088e11247948fbc862317bc0e2815502d6110401d844901d6041c02d805902da21bc6f9831126021724443889511161a5c28f86c50b4a14fc3f690910b16163426783dd03b6050439687350e761bb43e684270d461804112868b1dea0ca48fc46e98362069c6ce4311887205ac2248441038a041c803831110e61f3c0b5844b088e071401d8449017e016c80e8f8f1bd64054795806d07ba44c438186e90c063d622f7c5ef038a05540838059290a21da2f7c439018202bc28c816b0896111c220844900ba016411f90030ace16dc301888d0d6e2134427881b0f7217ba446c05b1f16180ca5545ef80b63e2c7ab82670bde17a42d7901a90ef05b4449487581b643aa439c0c1015e47da2f9c0c1017e02bc93c851923e20c521f9c1d506c303ac0a0435f83c60502188c027002e12cc821930f0831071e150808082d701740b58f09038e3dec78041c7838a017402c816b1ce203ac02d8ef1020e52d405e802322620b4c381876f0e564a5c78881c7034a0c446d68d97271a066c77d835126990c460e2816b00ba071c0d28107296a016c77891310e161e24169826901ae02bc00b91a10129071e02e80591ce203ac08394b500b63bc489887030e564a5c78887050eb2437c38880d7007610e408e8539038e3c841888f1907ea0fcc04192a51b5a3bec8c48ee90dd201cc43984b51e3d0c4602e8027002e106424984b9010636b20e3c05b00ba3bc413480d7087202fc0578027002e0094277845108b63c6c792860308323ba4249821b010608f46d68295052e025477d829310320de40e4416b80ba01641af836102d6071c0ea8e9708b23a620e3c1c502be017402d8059038e3e1474b8fb301d621d20e3c1c502be035401d805d00b6114422d8fa1041e1d4489c80611bb2071c8988f7f0c063e220e3c05d1f5a180c7dc416b86c2071c06a81c50076017408380bf00b601642f988771f420c447b58e8902d607547fc81cf28ca41248b8431190ee3e8422c84510be60d840e2815f01aa00ec0838439017e02bc02e8027002e226407581d5111a0f0c107875106221ca499d811d0a7210647fe488d838a0d8443b845108b60d7c7258459113203aca40888c9133017402c8e98911b057c01d805d03aa45d48c1833d04ce3f947f786031e9921de1b0835f038a017402d80591fa63e1474b80eb28e60ecc1e18e5722e917ce1b081c502be041c02c948c86c30d7c0e2815f01aa02f4057805d00b601640118017034a06c40d383611f0a3a5c6f08edd03aa02540cd829506a217cc89682b51ea2) (q (ReplayFast.packedGroup 6 0x57cc34791f12bea495c8f882890cb2195427395172be61a3c348837f00f64134248802707460dbc6d9855ea4af47c414486590caa139ca8b95f30d1e01ec1bf80932596505c24282cb2ace413ca3386490c06146426143a38746495aafad51706fe065478f836f290e415aaf9c07b06fe41bc1b5818d032a0e8c0648027092251241e39416aa2f0dfc043830f059133f667e9516abe316dc2fc55ef8662150aaf6c6ad0c6557ae2b292630abd57a634e86a118b9579e1508de0abcb02cc05883aeabc755c435855e18b4a16c461955df8b6e3e3aaeec69d1a61576e68785a719e557661c683b6abaf1b942fe53ffa8f61b6a67dc6e127fd33d667d85a50b4e33d267dcd110b6233ea282c50d0a0a0322aeac31f2ba942662009098abab152cae9c107213557460ca836cab9f10042a655cd8d121632ae5c56d17c157265dd84071771218e34e8862963f16ac58f55c786f2065496c85d52651571618f86a51065570e29894daab83037c27d55bfa122560aadec57b141117be16885eeab774f7c2a1559dab3a1e2a695cd2b1a3556e604781cea96b0c7ca5a55b78b562f82adac5ab0b46344aad9c17703914cce99990a2ab633e3cad7d09f29f956b634c86dd0cfe426aacac5ab2b2942c685895aba67e0cd2a5dc24f0c35140e28194baa40f017490353dd832a4f72ad4c2f52895569e30280570489569635a902b0db512be2f184aeab4705ac4af51658d2a4592ad0c51d29b5567e86f87c4ab3b42442c6559b900a1fc4446559989e633829f0c0510399222608a93e11111565ea0a8604a6530dc4994836cab2b168c687558dab1a345aac9c30128fd56463558f0097a316b42d58bd0ab1f15b49af558d8b6233faac5c5ad19e51c7e38f88e6ab130c7c84d550f8aea543aac3c42f11cd561635092eb1119420684086b4ab07147c41a5581803a00cc20c557f8cfa4ec2966d2cd0f2a0ccc341867f25854efe28f93beaafb15b42b8857513f54936047924caaf722345f4557998a615ac6165119863e1a8419f4bcfaaf232ea5e5c301076d2f265e48bcf17e615ac5f14bc9979644642bb8bc897972f2c2b88bdcaaf315dc6545577987a15c461455758b56169466153c380ea01ec05680bb278522160b58884804301dc0108ff4a6c316ac9b05573aace0daa145c02504660a2c06455718d3a55be350869f18b155b68fd8692aad72b743218bccaad318fc5fb51318d2a44c27fac36d06de01e4ab34f1780ee01e41b74f139e263fd42f38f169e2717842ef8f129fef3c547f985e31fed559e195832d0069426e34c909aa59b213c96655658982038c28c5563823a438410755618d3a4fdaaafc4070a3155762798ce2a2eb45d42c6555b89e62da2a3ed47d0db5556611c8332aaaf52a41c6947caaab045c8fb5553847253f2a6fc6a129bd5546416954f8f620ef2aa6c2052a7206f2aa5c0352a930cac349554785420ce2aa2c4110a91550e2939426a5334a6433c868327ed55062089280aa7f4fe435b553d824e153aa9dc1ff036d54e634c87470e96422436895378d060cd28fbc5af23ed54d608881fd29d554cea998d290b522aeaa99c5a30b5e2aca5f3d533149e16a45f355338b4616bc52652998d2a4a62a98c695258554be27985e8aa5b2a142d18a86a5931a54964552b820e4fba94cd4df105219fc94c4d019a022a842d68aba9a0316d42d78d00aa53036c43b5527871a408ca6488430bba40a441b5525820e4c3aa91c5ad0b5e2a02a90c5b51461547ea8f8d030b6a2af2a8fc5ad0b5e2a8aa8ec2052825546ea8d8bd30b6a293aa8dc5ad0b5e2922a8cc52900ae014c2a653178d324c5aa8bcd130b4e33da686cd0d0b4616a45534d0d9a1a16bc55246fb8df61acaa8ac38d2475544e1f6855eaa2316cca8847cb90261f2a47ec11711f954462d285ab155d33f62d285b119f934ae2d285ab1a55543e08a9464aa1b09e4165550b840a53aaa84c11313a5541e9f08544aa0b1b1434e94dea7631a5c9d854a7a94e408a39bc6c50da1059e3fa873702cd540e356842f0abd5406027809aa9ff15b4a6f54fd863e0cca790c3791e413a8675086d0a62f4c5c36842ada06a0ab2a7dc56d29f3045ca3254f7953a33c454d85ad154d33c62d785b519e12a762d885ab0b662a72a7ac04f012d53ce10291c4a9e30e348e254ef85f60b12a76c56d28cb4f8ca3254eb871a515aa74c6890a85539e85d86b0a9cb14dc0cc859ca9c71e4c3ca87f30da21a042a154e1a2ea150aa6fc69925854c5698a8544a9bb41bc1b581e90339529e18f94a6a9b71ab434954d9a7f21ad2a6bc07b0a5a15242a583e5024600d2a69c31f278d533633e90a2a57f1e8c34e92bea9970dec997496582d62592a64c38d25d953160839154a9870c7c19b54bb8a160322a5ac115066952be37086d4a95714c401a5185a30a1ad2a54c6a5071a1b6a31cc6ad0c7133962b88ce4a947427492054938d924f0634c93c0a9230e1c850908f2481523e8aa90bb214152361148606a53b4a74434548b8ada15c4673520f863e483c9f75483a13e1b6aa40c409280d51c60f380fb0339519635a9183908a1e343f79182a8c7529c35b54578f1e4fba91fc6c5247d51364168829108a4224a3186b28c63191c3185447840a06f2a1ec6470c0950c698a8542a84f1aac2af46318d5218c2a0fc117022a) (ReplayFast.packedGroup 6 0x56aead59620acf308142d785eaacef16ec41b534d810e4d32b3ad635062959ce75e8ed71d8639a413394c0ace301d403d84c0acdf01dc03d85a0acdb1594b138562acd71a34347810480430de405b80b9075e0082b2cd567006a047c0c885332cb159a62028604accf1cec382566586fa073a4eac38713a932be2cd85a1254607ac0644c25984a32bab31d2e303d2072ab30c2410c0d597e0e781cb01ea4da2b11d62319b159761338f66acb700d40c88ff4acb3052408255799e9255e41338f70ab37566c9d45483870e520c8a856578b924b5ab2ac5b72145594e190963eaca308ec8a8564f852e0edab26c5c90bf1592e36386c9192d592633f90a2a71f1ab49c756478da6073ab22c387179531de03d8c76ac8707c41b64f3b9e763e546e6829d1e853cee79d82970542372279dcdb505323ceab20c27926152d1e1c68387168d58fe1c3835695e72bcc2d88af4ac7b16ac2f8563b870a2e92817c193205d58e63d5859eac6f041ca9f563585ca0bac32a52c38c0e4b0cb19c0570c093ffe0228ffeac6308acad35149a29205caabbc1e701f6053a95bc02f256d31de1f2803498eb31d463b8571191131d62b68c74a4371a5490d54b7aaee52dc70b557782aa057c73943ed87da1242612d5770aee30923c7c78f066558be7d282691ee1161e3d0883d0b0e0d5a943c699250d58b6a43936eac570bcc12e56299d960ed475a562789d210dab12c6a52605588e653838518bd58861c383b8ac3f123c329561d829205b2b0dc0ef10dd5866a7e914f2605585e0c7859c985b0de40ca9328984b3094614856d185957ee32e8b1ca79b1a749e692e4984357ec6105615870e3002b09c0eb03aa43aa8cfcaed15fe0e145834f7d84724d2a571caef233e2b8a79ecf7d1e7a3cca13bc23904ed31d62bb8c74ab6b08e48a84d2bab6a34aab07c1f10acd5806593888d16592d965b3856d16c94b0e32c91870c0d478e34a957125853eae02891e296d72dac5c3856b16f93df61379600815f02bc32a451389be144a66fcfab04d23df2577c38d072e2bba4fcd60f13f215ec66f560f8aea15b44fd55a58d3a5692445c69d111531be2d6960e984331bc1cb8c20ac233f1c2f38f06ac1f13cc2f8560d870e428c8bb8358ac173e9c1348f74930325c44cb856d1301582629680350246152ab03c14b03e555e66f08dd6a2e31a648b84cafaaf2310a655c56d18092f3e5e78caf197e15ac6664bcf979e15c42b68caaabf352a4afc86daac0b0e1c1aa5603870a27b2b00cf3d1eb957fe19791bcabfb31941cb8c16abf70e34afcc387181d57de67784f31a1157d63cd8868abe703dc07c8692ab5f09d41368f5cab1b2c3c675863f19d90fbe29883eeab1745441c394a2aa2f0c8418f8c0892cf4b7c8504933ab5e52a248bc3270d73093c83f40af8d72181c120860500ae19641f2891709ce01ec1bf80af12ce1b5437389330cea02fc01a86ab28ba1a4aa33d58d0b56562aa17c38718194bee62e8385194924ce35494670d26517401a40af87ca139c03d837f09225144a0b82eb063202bc01a933b01ea072a35cc933122e180c35c943d1e3f0dfc8fa46b98cb2139c33a82430482245c32c84e700f60dfc05f82eb1e3e123c36a80350dce14dc32686b91bc6495e34980fd0ac93c7e1bf82c9282e1964013849100620fb478f5127a6c6454278fc241065e1a4c35586e72461245e32c802712663c7c48b51218192021ca17502f8a6e167278fc093282e121c1758319016250ba499c37f05960b1404391dc922f009c1bf94af0cb2139c1208243122e18141f2849112ce24ca67ec3852475259e273807b0d1a14dc01a80bf28ce19d2499cf1f0d5a448248bc4e700f633f424791270d1a14dc01a805b00ba02fc0b586750c9225944b3891712660e5c8175127891e3c7c30f91218d2651741974f1f89ce01ec33a80bf006a064c97d4cfd8c7608d42738661092200c41f6832f0d261a6c30f867501861e740e4810719fa0ce43c587952052213c3598c5b1a8652a466a4cfd97f22ecc5fd8cf5a7d22e82013c37f0512195492b8027032a3c7c7c2836e99cb2f542798bcc804f009c92b82890caa19642738cfd09220fb41f2904d06fe1b54afc86e70d1e50f433a80c3224d009e14486550cb2139c67e849107da0f94304823519ca495c238866106fe52bcafc831d004e0afc1758319039e072c08381771a5e15247108cf50b6e350c2c78805100e422443583370db21a945d14027a4ae33f467282890cb21954273849107ca0fb4302837f295e57e43478027209a01ec23882c9010e19842a495f519ea0dbc0bb8d2f1a86316c352855f0b6e1b648ae858e99fb495c144865900f619541bf80932596505c24282cb05d6090418c80af006a06440e54ce5a4ae0a2432a865909ce11c4330837f09220f941f686090c0a08d431d95172bf20c74afb82bf05d6413c18c8649039e072c08381770a9238842db929d19fa33942c788052112211c19b91210d65339667295f2a53b4a74a594ce599ca344aafbc2890caa495c32c84e709220fb41f2860506fe545c35783490062009c826807b0592021cafb55f986fe41bc1b5818d234957deafa836b06de1a3c0df81752bd557d682b92230bee192428a55f398923314698838d1071545e35792570dce4b5292bc2890caa1964273807b2a2e))) (q (ReplayFast.packedGroup 6 0x5af66f18654ad6f0154067841b2d6e180cb5e812d02a205a4b59868b03aa000c10a87512272112476596b51d795af607480f30d155aee9da8034ad734314b3956b78892112c771468bad660564067868b2d653aee75d8ec900725ad61378060ad6739a42248e66ad635acc38449238dca4c042fc8055034a0ecc2ec9429026e248cb5856b38ffa15fa491c1a9034a054409680f302ca248ab58c6e5019e06a498085f9034a50a409b86d500aa0ecc2ec85392d5e1c243a987fd042a075c0ea96b10afe571e0d295c6ad630efc9328e64ad5f00e40314923819e39a401c81d502b2248c10a56ad8162031428a56ab864e0d5ab54c1eb033556b636295aca1af0b5c86b90308ee3087414b8770abff00cc01895fea3a707548e9813e8f830b4418547178f821c5a91cc37f295d2a4e54c8a950b762a4a7fbc0dd24713c4e7898ff6ad4f298c518824f156d5a963238606ad4708b41769104ad434aec210969f801a004c86d4a1b9436333c4fb81ff151d286eb4f8abd03fa286ab4fc209040a26b2b4ec2eb2376413a928c44324a11f2e3e58668a647136426685e8a46b48d4991569b890e1682b4cc2f504c158666eb8f0d2b8f06c40d48e41026e3b4aab0c1170b66519227dc4c709f554f6370905ca8db16bc9af5323867e0d0c0f08140970f09e432b4b7d89ca12424e0c6910d1e158a4ded323138215b44de49c596fa2e1c2b789c4a64715ec2ba8b76901b170c0c3873b101949b62968548a487123c2cd522d8a6615928b0c6950b6a48fa87ad13506ad423602b8c769d6312d49914e7da1261632730c0591fea03ec01a4e4b80de000c87a4df38d4a5862616c2d31d61265e352908d106d00561ed804b002926262ab8551273d2606862825e92fb189c93a496f807603b40d380d5030e599c031495983c60d824abc4d528b5253e264945a928f01e417680c8927b133c1ee841e926b03b40e98186925b114c24e926c925717840ec901c923703ec7cf472780761c9a488c1e3028d243629e83f69217038c26d84b5012e007c24848fb9c961ec246cc1591ced232606b8064918f1c240314893a5f20d5a441c5ab29d9220685e887d9cc2219a1ddc3212ac1030635588c710fa25f41dd80c10af615b40118017110204b4921488180b20d240b9487d92fa0eec060857b0ada231c43e8947214e220a43ec97d077603042bd856d26de16dc449888111b223ec43e88c92a79220648d90a7110123661c695b129aa22f611a88bb8c76181a449c981214e2252060c3bb118e1a3c4be80c1017a016445e890b1176178410488d9112605b44cb936f020e175cae3892b127a3e3c478d09f22a922ee48588c7117a243445d892b132e53ac478811712dd243646388bd0d1e030405e899726de16dc2eb95c7125624f47c7947b2c410eee46383bb117a521405f80bd1256265c1d7838d06923f2245ec6ab12ad22961c2896a877737cc4638951017a231c4be89350d5a1a6c35a884d1036210c814868f0182017402c9679077622f449688a50ace0e1c2eb95c7122122f606080bd00ba01647c78385117a24fc2b395c70bad0eee35a884f0f72210c3cb816b02a2218c4968989121a0c7c88c834127ee093c07583b9077648b249ac97d12b2231c61686af00b60d2ca3686ad1e1a08244a789351ee130b64ac88c71106218c1c6888092b31abc463834b12b237c444a4959802e008c09681070d3625f446386b5108a1e3434780bd121a25646168e7c92f30de41b6495992b222544bc86b50412168c8b04e7da2aa24fa725c7a112d525c608b93ee81e303c4075854092d70c841ab49658af659ea49cc327067d24d630c8e4a924744ec03148f982ee20fa478c6ab018202f44788964918f231c47ac16b12be030405e88f1a6de175c20593269193102c47c48c78d5625f406080bd00b2008c00b936f0b6e175c46388f1121623ec486856d11925a6c43e48c991f615b434780590046005c4318383072e05b446488f4918f030405e936f0bae16dc356868f12fa016401180172d325a744638989124625ac447856d10c60e0c1cb816d1272232609a83752ba1231e448816b26de16dc1d9869b0d1e017402c8023002e05b40838135034a0df446485ab0ada4b8435a8e7d0bd2211427787ef0a8a0fc423488c6919325c4464863f29aa523c1c195d112695a764be969900b2008c00b81510af65a6e09994b6ad331aac4c54e7d80b6016473e8ef501aa0754106875122721cbc031800302815a5e08b8544ad2b16cc2a25693a95257d483f43bb81ae03541dd5691864e0e1419f52c786ee4b1ab47c15106991bd610d86f51cf5071e02081c6a07f132481f503185ae40c21f9c15307e5544604984c099e316cc6784d0daa223432466c37711993efe0688fbeac971b842fc4fe988ca3fa27f2c0cf1fc94fb6362964a88e701cc23950e982ae43a28adc69522b54f9603993eca15b074c856415582aa4f9298fc6e5263d5a361788652a24b186489281c4ad17114401f8062ad131d943848061000a09529bbc159207e111c83288590022000c9bb554f80de43b2aa3d3a12a8d4db69b69154a7431b2c15293a12a9d551e41688290f624224aa383bcad0f17a499890a2a62b1a5c98a5685861e0c3406456838b4e20a2b40c11722a959fe02a8418acfb422c8aa52d3a5a61acab3dc11127ed) (q (ReplayFast.packedGroup 6 0x18a3fbc7c30fed590e8eb893cac33475c03355c789724ad2ae0c0d92d1556162e885f8a5a71a8496955639556045452954bb8ada15d450b50d781be435a863c6a50d8a0e5c86351638d4e52ea13bd16304ed20861b48f4d0d25186e18f86a7049e556430d88210f1553be1c29021076e09e4a77554b8b66426aa00c5a1026e166a937d26f0ae25002a68c28520dd527e026809aa8ab0bcca2554018a92281a937c5710a4e281a794c4871e5147be1cb86a10c7e24e49e290a0a33707acb2151538a5e0fb249cc24f127145261918334a237035c838c2d123c90096019802b004a00741bc95729d93226c1378ec89ff316eca594f4181d60754ab143f987b611dca2a83f89e77149c980854900aa49926c8c56d2b09334e98080550a9123661cb832706a9128602a812c8717334c46c8d90801b001c06c80650e1a1fac3858789001a133481895c1236639fc1c584a309424712798c2a101a241c26c6c0f501f21672669c1b11b2131ae0d881a71b1930766698c6b072e3072795c4d71e553aee01f83db093a527c06680649d6f075c06e87229d5f1a9c12796909d5740841c291529d0351eca094dab8d2e16cc4164d959b2a06b40d38daa9b2b36540d88eae9bf337e46bc4dc19b8235b26fdc1a91bf5382e6bf8e070352385a701ce01035238426fcce130352380a6e0cdf90352382a6c8cda9034e364246cc1ad1d55226602182a111323efa45cd401019122761348dc0913700f4b5a475584ea01a21eac03d00c5084e372903b23e2084a10bc7530f0d084e1ea821704263aec46c468b82ca056474642139d6e1d5410b83d50dca4c042fc85fd0d16176410984671135084e1d9804304261b549378375148e04dc11c8ec103a622e244dc5d9019e1a2c1ea82171d6e010c3aa8159076605947518e8d04e60f0c0328e910e12075c7404213819e226c44e808124aa1c543a9821303ae07540b28e909d6f085c1ea868b0766176479d8ebb11b209bc75b4ebba602085c0a880551d074adc0964755a6020f5410b86e50bfa17e426f85470d160ecc2ec8e831d761d5479d85d908720f8c834815100be3adc79888d89e7705940ac8e849e6341d43494ebb8daa49bc1ba81371d82074c02f88b89d07033c98083d5042e054437285f90bfa015434583b30bb2410c2c285971d82074c109812d0e9e03a439d81868eab3a0c37285f90bb21d5246cc16511b13ade067876722361c540528e818ea6084a3aac15100aa033c1d99429026e04b4760802f03a6084c3aa878900be3cfc4918e809d0705647414e81807205947fc8e80917300e40b28ff91d19085e10b8eb70cb1228e1349688842f47c437286d5019e1a2c98083d50766176410b87510e9e1c4475b840b114626242fe85f909be44e4a1481371e621d8c02a8f3b077e3cfc10c88b90c1a3aec33a86529d7702cc75d4f3fad1a0a4a79dc173079a04b401790849e6b00bc0964f31879605cc4d44e839d0a11247414ed5807202024c4c6e52075228e20586e5260217f42fc84df0a8e01f402e83e320d217442e488a3115e3cc49dd48a388160f8c37293010bfa17e426f906900aa57cc096840b07c61b9498085fd0bf2137c834854700aa033c34583b30bb2085c3a787110072020c349831d2be602042e4805d1daa0f54083807d02e649bc79a8989114600d24c4c98920be3cea79ac65d0766085c3a887fb0a7211742c08ac50d2a48fc459c5a71561228e32e88b311461b1c2d3909a9e63015407a954b0f393b56345840b260227f40938a969d6f1b942fc94d10bf939d6af9812c9173033c7a09187117239d475b8f371e6a1124b574eb785a609a412a4e759cea3cfc75b91ef1e6122e6067876700865abc030919d1ba611247b2428d8ce60a3432a43d58dca4c042fc868b019e0ecc2ec919b042e1d443a791390e220f54079816924c50f5637285fd0bf20f541e680e509be102c75d43d58dca17e40f780f30ab201642a3805500fa0f541be837b06ea0f04096855b1daa4ed48a482f32bfe00d482f803900c2374cb57808108923cea1eac6e50bfa17e41ea82e923c222bc45c519b8dca17e40a880f324c545ce9cf8292a28b13942cb944ea1df1614767c4e5289d1a2e34593009cd716140ce468b8dca50a4345492385320b44182468b8dca575c49181a50d1617e42a383b30bb204dc82483bf1cd615647674ed5a73e4212767c1a92b8e11247674e6b834a04dc26f8055035201f40b9812d01ee39acb0c4ec9a3360c12735c0311d8210e422e8ec92d66418c7354ec981d2033c0ea9173298d3b060b281591cd11a2e49184392bae1b9434583cd0bf2137c0728ebb88221452345c6e50d1617e2733c2d521dd1a2e98086e5034a49bc1e88375026e069437295d7124610e40d484df24de0f4402a854706f605ac1d985d9080a5adc3458e67256e181a733d26506f65aec303914520be41a47338ec91daa214c760468b8bb20ecc06781a50352248caeb86e50872137c93796b7080a0154932816b0c065b04b6181650d1641a4af98ebb2d755b0e76f8ed70ab225f40eb8e6902b259cab60c5d9019e06940d495d712461b9426f926f0c060eccb5b840500aa05ac074812d2d7605440b48ebb1dbe3b5c4be81d72ce53aee49184390352033c1d985d91d761d4410a94c72d7f075c7324ebb8c06101489c8ebb1312) (ReplayFast.packedGroup 6 0x78419e9137225644443b1800f04b144de004800b226d5cee179913d1ad920c6219883095970b1c14b826f15955ce6b978214a02f18b46bc86231b06032c01e844b04e60194381870b202e1e246b8970985a20a5c183501781ca35f480b84c9099a35e43168d84a02f03946be803d0c1a5c2480b8d78ae1335a406580710c5a361416e90e7103a35940ec9708ae6b087416c826704a95cce0728d7d0992132cb848d78a98f35a40728d7d019602ccb998d6d298e5cd412e54c7819603946be8d692e6635b405997391af2531c12e57399ad203946be80cb26ed531e06580e51afa35a4019815903aa02d421b84391afe0f542f3870922721d4cb9294c72e6f35d41d995e4ae6b13242658d792c463602b99c07102b2075416c826721ce530426584cd1ae635d46c08d852e630f0c7c2572f82a20564b96c14f1ac95cae6b48d7f02da179c2ac8d81099607642e2520385a20a5c764920322f541462659050a1ff07c487f5729801e0952b93c1d705aa2072b92c07105b644aa8e7c2d305b235c48e78d6ea69346f49a4572389da139c6c08d7b00e635a40ec912b22525c5449e57219ae209bc06f82d704c60c1cb8fc2971add5c76139803d25655c6e1e18d72ae330364032571781be13fab8ac4431afd5c4e89e8d6d044e20bc89497110c1a097ab88c44709ae1092b87cefb1ad51de616e8778867701c419d53439ade4d0c6b3570d81f64e32a0fc0db1ad144f630c84d701be35fc6b496f508864aac3f3484981be0b841348827888e3caa333c265052e2122322c3830c2609ac16992450cce13646c081f10c8a00141108d6f05de01943858789227a0eba322c61304d60b4c12a8769104e191485e886d0f721d8c3c2830b07721da487d88270e0619143aa816510c5438e30990e3283d5c2e6b297098ab23602b83c1d91ad1438e000800b21c55c1603984c70e311d7e6b293750ebd5c0e1bc81ceadff44946b947cb84de35aa222c2d70c22111426487cb084951564098668a55744a421252a9889235fa892cd6903a2074c0ec81d71ace36046ba85530ab64494a2a8d6ca24b15648a38d6f1af255dc6bf844902a2154c2ad91251b0a0bdc1d883650d2544968929007000e4aa2892c4d70c32088403882e100b24494210826904ce44a43e68d711ad61c34b80912b2dfe054495580631ad235dc01b81d303b2075c6b38d811aea01dc07d855b0aa60f0c82f9357237a00d2b80c0d51ad15bfeabb957d9ace4d960e98d6890630b8c26684370ab218346c08d7f0dae0794336901b102220c2937c61907b2135c2135191a5f225aa6fec2bf1f55328688e919126c9316630f8692983b118c6f14c0b86fe021c0e74b6397964cfcaac4a078882111c80149f993f255f42be8577140d2d762bb926e9347268c4d2856d13550e2e1c58dfc96ab3074650838518b12d2660e838d070e302a5a3cb4716922d541cb8b62968f2d1c5a9838516b9588e2a885572189580e4ea960313ed27564ea89e29cdb3c340ae8e6c99573084b114c1b9842306c1c396ed071a32aa60dd5fd0ada306c1cb8c68adfb3304667856d19b137be0ae816302ca37ba65fc56d178215b408b8a86938b32fc5468117178926f64de89c4941b2c0c50656fb8aba1a4a9bdd37b1c9d3966b7d8e59093a35f2b7dc4a5092a35eab7cc353050146c606c91b109f500568328014adef1cbc1f956f58992179c22184feade707540a2517f819a45fab78c04d02695bbe24a84fb2c171f943ea8476aa13015409a44fb892a13eaa0fc2e104da1c627a5c0d908b213fc8d380629b9f13648734db79b6e3d2c1338f749b6f09b41398f32913b227413682751b6d227644e8dce93af56bcb0549d593aa275a581d41f2a1229524d8cb0313614ba628f92e90b155bb61c3838d18112c0e581820903fe289a581cb0303fa28c24d8c9b7136208144cc55ab8bae56ac06456eb8202066ab0ac38d2c295ba66228c8f070a3302b73c1a921955b9634c90fca9d3045ca74909aadc7081472b56e18a4e536ab6fc4610c09552e03d807900ee0dcc34885a0a11f045caa54e89a046423c8104e0b9d12382ab38c4112ce1554634a95509d033a047c7563988164a02ad5c0bb016e01ec03b9638a9e7417437183470d814fae36993b29d5301d403c86d305953a9614e82991c3912c603f84b09d0f16bca794e0d9e0e05647434e09864256aa6d3ce0d1b4e06b47544df7a7d637da6d1cda31d4a06b47045403899e500a9e1d12912793b160bc817d21e537e69e184092ce136960d68da49b87370c7624d979b2e37e2b6ec1a9041d5b6e3068426adb301e403b837706dd5b5e1ba836eadab4c8494184beada700cc018832eada35b4453a85ab14e15b462d785b319115b3e01885350b425aa42cd56cd997616bc5414aab955616ac55d56cbad9616a42d28a70ad9729cc2d98c86aa5b54b464885af14e554b62d485a314e9330ea9685af0b52330a0ccc37703320a14ab94199806a06647fa56c98b5a16d453a506f80620a2419692cf0cb241bc273819909214abe20b92aead8f0a241bb88cd2d8b0b2cb61c0e1012d5b0612092fea7ff0e1c9ff9620ad770c940858334ad6f16bc41656b5870e23ecb1056b385ee1952911c4e724452e5e5cb811714b5088e10d822306655ac62ac8468a75b1a849d694fcad2315b45f8568dad62))))) (q (q (q (ReplayFast.packedGroup 6 0x5da46e74ed98c1a44546bc825b1ada03146bf90e7272635dc93a8d8304da3b64000975aa727439c1af8d7d04b635b40e8803f2d165d6c381824f0e56207403780091ace04fc0f38d64a49f01c40398d6f0ca235ea8d7c03f1aed44568d79114887710ec927511586be35f488a8d651ad207bc6c085e31afe17dc8738443029627ea8d7c35f1afa132488a8d6503ce359c03781d104b635b46b480dd03da35d416f912b225203140618439084a401c30686751b0944566bf8d6906be35f406e974702b6096c6b696f3235e5d62876d1f10a3139ee26a91151af10d7e73d8d7503da07a46b48d6526aa0d7c74fd06510b10d7e9c98d831cf635d40f88d812ec607b46b281e926aa35a406a8e9f06be35e488a8d6700de096c6b681d10e1246746b590ed23c9445626c84d11b0a5db46bd50ed84b635b406182d905a65daa1afce7b1aea07a46b3806f1ad203540f88d8103da35949aa976304b635b40e880c309aa0d7c47590ed20ca35c416c87091ade4674ba68d6a9d3f10e42338d77007e3a7c1af4e7ba726360c12d8d6d03a2030c16f8e7b1aca079c0f78d671b0235a403780d521ce44546b8975d2ede1d34b7c576f83a24e5440e8d7b09b213546c28d7908ca5db61f48de2aebb0ecc93c5115a1ce39ec6b28d6901aa07bc6c0825b1ada074413483b5222a5be610a85e11afd445673d8d651ad203540f38d6700de07bc6c0825b1ada0b7c0e8874f0e9a443440e975d2df2361273dd0e704b635b419e81d1028a096c6b6833d05be074406280c30e6641941e990dd1cf6099c1348d6b1ae24a3493c82b1076635a46b783a101aa01c41108e97222a18348278d849cf7096c6b6833d03a2030ca608e7b21b2035c6b5976b9ade35c4ba6c2b125194e4eb80974d04b635b413681d1272635e430a844b2d420b7c6ba9763235e5da68728068a727439c9c9576383da4dd29c9d7631af601ccba68d7f1db3096c6b6826d1db2360422e80690e0644e43959393235e35d2bb1c25b1ada09b4ba681d12ec610e42308d77007e5d946c2975b05b25d9e3288d6eaeb7439c12d8d6d03a244240378d6703ce07a4bad576584da0b84871576387d2096c6b6826d0c76031499090690c1a5d8c6bb803f08aa019438190fb11ba35bc3288632aec703140589760ae9b096c6b6826d018a02c40508ed91b0213446bd974d087211546bb976189661452ba6d75d1b0a0284ba687032ebf439c0344ed984b635b40e881ef03e2359476c8d74aebb0284054825b1ada074426c8d8103de07c4badc75f1ae95d6619e8d74ae9b1cac3b780a104b635b40e8974d1aea5be46c081ef1aca3b6676c8d68ae9b07b40f48d691aca4d5442c56f9814202a412d8d6d03a213446bd875f03ce359c3288d6f04425be2b07c45b2e9946be0e881ed03d2583c6b251a385ae0c2a897c0d71135373e0f681e91ad244bc6b2425ba1ce468c6e78d6901aa079c6b381ed1aea096c05880c300c21c0c385876f0f124414b518219044e35bc6b58e9b04f646bc6b851a3818600f4b874dcf84b635948d18d8521ce373c6b451a38186468c8825757a56635a28d1cd691aca05648d18d7eae9b132c8d9560fa6aa050212dd0e704b54ace0ad8d7e8e43135c6c2425b8186098412d8d8303a2183431186271b0a35e426b92b31aca07b40f381ef1aea359c6c08d6905c61b5c03780d50e414ace05880c3220a089c6b5826f1ae20c646b9826f1ae20f0cba68d68a48b07b4b0751a383a2089c6b5803d2eae49146ba81ed03d235a46b2935501aa468a922cd69045a35bc16d8383044e5d5c0388d6b007a074406a806122121c2438587530f123a6c6b89759256636046c181ef248a3592bacc1d10bc213546bc82150c5a0eccb4e57579ad609cc1378d83256635c2baad1051ad95d4e40887c8a1cf35fc0b28d689b9f030c88296a3044e35bc6b5807105ba373cb518d6f05ba01c40619105044e35ac130924521ce360c26b86271af15d369228d8301aa35d40e880c31df65a8c1308d6b1ade189c3118d791b0a135cb92913925520f52959c0b10186188c92f831904c60dec165524581865d5495992451b0a03546ba81d10186433c6b5803d2d324414b5180610c5a08646b78703227235e416d97250ede13546c081eb2df2359a897d12f1acd4ace9228d85018635c414bc2751aea0ed416a80d51df635ac01e8ec9052e35bc81982631af2183432892b31af5491606a8d75018649146b882751f621e1477d9139113635aa922c0d52e9a359c0f5924501865d4cbaac2732e1d5d4e6c084d9219e35ac8739751ad4601c46b7574f85620c52ba6d24503a201bcba68d790c22135c22586f104b7096c13982271ad55d3609c817703e6588c12d524581860b746b7822d2209482602e93b501924d7416782f305d235bc6b68d710442482412a87690f5a4912ba5c2e104da131427484dd09c619b46c08d7d1af6116c06c97050b7e13fab0cc611089658642124dcf83e235a46e78d80a98f0b746c282d11ae2405ca63571dae3a1834b4c571d813e5d2c6b890cf2e3a35aaba5c2d12e935a8c6b75747adea1fac39a5745ae3209ccba1d0cf1ad55d06263973f87b611daa2ac43908aa10dc1f18d76a4134ed430a86131af248246c248319b0a133406f860d059e031c21788311aca0784b9e8d6d05da35bca2a939cae7b) (q (ReplayFast.packedGroup 6 0x36146b68d751ade0784038910f22563b646be873108ca360c3098e9721ba1ccc9ba92968e6310dc306943b0c5f1cc474b441d81fe359408280e90062008c01480a30192216c0658d7d1ad205640ea813f2226419403780010e12359c0318101020610e422d90631b0507160e28d71083a18bc6b64741aed24d9c6c2462f85ce0e9a20ec0ff1aca0cf411081e1020a03a4887877305010e7e7c98d84838b07146b3810302020e7c6b6862f08390e7e07f8d6503c204140748221067a443c3b987a922f60e7c18090d90eca4194a1d41c581fe359408281c51ada0cf411090af2239071613c81c48a071834334441d805e097a0e2c02f1f2619520c4c2f50ca903fe07e80ff03125bec6bc41898a0607146c282f11ade04141758d7101f6359c17b8d7506a6507c07e886500de03fc074841d0312440c8f284d51b02156c349441d8a0607146c282f51ada0bac6b8826905e235bc3a08221020a0954a0f886501f6359c037858510221c1438d84cf099210746bd8d7d1192410c8d748118a0607146c282f701f60bc46b38d751ade0d4c17a88108e83140c0e28d8505ea35b407d8d6705ee35d41788d6f06a608840829076838b071407d8d6710ca01bc08287412e021c6a0e2c0fb1ace140c0e28d7105d235d41728d6f06a60b9c408cd6d0442041480541c5838a35b407e80ff005e536c12f41c584d2507c4088d8109b20712a34cfb11ae9071643280fb1ace01bc082912b2252455c86e946b1af21864a3481c4a8d7219407d8d6700de041428180c701fe03f401887190872418c9b2cd83250b11746bf47198e3246ccbb2860d007e360c93a8d7690231d04a0f88650a0603ec6b3806f020a455c3c490dd102235d48e7cfb11ad120461778d6f04420714408486581f655f2281c5031af203fc07e96fa8a07140c6c291cf0052008c05188650192032c1d38d6d01f6359c03781050c32135c6b481d3257651aa281c8650cea028c07d80fd01fe140c6ba93651af6183494592851af14d963288deaa50b473c01480230146219406480cb074e35b407d8d67020a133c9b292a92d41473e01480230146219406485031aea0e9c6b682691ae235cc1e195e490cb5c044325085a50a35ca432d6ff098a02d42818d75074e35b407d8d6700de04148ab912b0e46437489487db10ca361484284e309b635e46be8619239e004c0e282691ae25c6c18c51cf898a5c54210508581f6359c0378105098a1c8c3ed88650ca53d4e873826d00d1219626284eb09da139c6bc8d8110ca35ea281c0fb1ace01bc08281dd0a06171c7a984c509d613b427387231af236046bd87db10cb16244324f5381fe03f4a6d8f52a0ef1d84805d10d05013d4e33a8502902315646bc45c7804600a405180cb1db203242708d7c8a0703ec6b383a71ada008c01480a31b0a140c0658ed9019235f426e84df09b635e46c08d7b0b124e64ba985c68a07361407d8d6703ba0e9c6b6806f020a3d4c3a091e52256204489485031af24aa4803450381f6359c0ee8031004600a405185591b0235fc36b85c7203616142c48d7d1af64a0c281904c9ea71ab407f80fd0d251d0607e80fb09b2135c6c090771af118be3178692820b041416783a7805e4412082cd6d05b235bc16f8d75074e0d9c01880290046006cab3802f0e82360429993970ab604123a0cd6d05b235bc1708d850ca235ec16f8d75074e0d9c6b38351004635a48e78d7d0152029407485e30b12402c7a98740874f35b41698d71014600a4167976f05be35d401180c905b235bc0179085061e0e9abb7cd6d05be35d416780a307620b846c284e71af613ac6bc83dd09da360416c8d6f05be35d405480e906a20d9c6b3858920161d043ed847aa39f0b846c280a309c2473a9d2c4390bbe132c3f59716a4d34c8422c85df09963b64bb78d7124d2360c2318d772d1636b4381870d10161fac2e190cd0b0a124c82652699db249a41ea80691ad609b49d28d6ca4d3132c76c9268aedf138c22c85df09963b64bb78d7724ea360c3aa91a72e2d36b60f181df03ca35946b38d752ede05446d6576f807e5db62ef84cb1e955d1e2ef84cb1db220743f190cd2e8e124c826858501555dae1168654ac1713342778d7b1cb25d1c1ed960aa0a30764828574b8c260b8413682550ed21fac3d6974aaed3133426b84d31afa35e46bd807b10b507b676c81ed00c55d8e26682e322555d766b780710e0620746b9975b9aea07848928d64919309a446457598fce3ecaba6c4f909265be482657479db213bc6bd8e59098e13e2b7cc5850b854536175914cade70f6426b843d0c1a10843e6870d007e4e4e6b4933981aa059403151d385ba09f21afc60d06be44567788d6c86bf183430c93391b09096e86e8e968147028c1af8d7d03db11646bf41d1ad1635da051cd7f04b635b41af8d7d0146132c6c081f11aea07bc6b2833d1ad207ac9aa8ed90bce056c9c991d281470d7c6be81d11ad2028c6ba81ed03d207c46b293551b024acc0a087351b9f1fac7d940a386be35f476c8dcf014635a412d8d6d03a20b7c8f28753222a35940f78d810bc64e4c8738214a72702c406183b3076a0c646b8511584b635b41af8d7d1db20b7cb9e40a386be35f476c825b1ada01bc0518d6703ce07a46b2973d1ae93b6606e8d689b9f3b6412d8d6d05be09441268d752ec6) (ReplayFast.packedGroup 6 0x359a12dc1d9272907462308d77007e11946c193b50872137402e80a30192216c0658d7100ca35a4381870b0fa61e243229468838b17841da8214828f13546bc84651cf504160508d811ad2056409c8d7f02da17844db40ff81ca4532050cd6901fe02846b88f7b1ae503fe9da80a3028e0bac8f040a181fe056405080a7013a028c02d805d1ada35e44298269099e05ac6ba8d7b00d23e1438483b3020a0ec43a993551ace0d44b9c85d90389051e6b48d71028e35b40e88d75076a03fc0ac80a101520a5c77d8d831ad6188c76482632e3d07466b481471ada03fc0e8825b1b6635ec2678d790c5a588c12e425b814603fc9aa8d6724ee07120e8c139098a028c28292470c5a18ac6bc84cf1af6454c2b2414781fe056405080a70152027405188531aea3e141d883b306a2051c9aa8d67038a1764b9c92470ea6183445141c5814e3a642c288b510b1051e04e8365020a35ec2678d79028715449be4105acca3e7a07fc2f505ee04146b6409d814600a4011803101fe35940a18d7903a2359c04e84c509ae135426784c91b0a36046bd8d7d0b2e12446d98d690a0a0bd417582f71ada35c4082c8531ae902766b4809d028e361492781c51b02171c07f8d65020a03a40ea87c0828f07146c0809d0b8e07446b381431af203fc6b28023028e35c48f58d7d26ee35a20a3c1431af20e9c6b68619038a360404e85c701fe359408282690e62109a04ec3a71ada050c6bc80ff1aca0414317809d0f52361430c973d1aea0ba41778d711ade09a4b9d88dd1afa1da43e6939924de35ec8218d76813b031c1d38d6d038a36040a18d7901fe3594074809d1db2507c6be8d71073e0bac17281471b0a35bc399861904b51ea61d38d6d01fe359408280e905ee0bc46ba8d6f03c20cf48ec462f874e35b40e28d8103a2359c07f8d65020a03a42cb8d7b00e618bc3d48d8505ee35d40f091be8f5307446b381c51b02165c6bd8585074e35b40a18d790c324732317c0c7038a360407f8d6501d2027476c941f1afa35c41cf81470e5a1f5431743a79ad20e9c1768d6f00e204141738d71283e03fc6b282f31aea0784430462f83a2359c0a18d790b0a165c7d48d7a8b8f008c01480a301963b6406484df1af907160e28d6d01fe050c2db81d11ace040c0178fd704bd071607f8d65038a0cf44088d74838b1ea46b881431af2171c6c286190c5e03fc6b281e3020a03a40e29137222120463d48d71028635e42e38d850c3218bc05188111ae518be07f8d6501d20b941748d6f1aea0cf431789108b8f493c6b487a91ae20bac2e380ff1aca078c082886181d2056487547a981fe35940f1810501d2507c6b487a91b0a493c3e0d2b321d51ea6a0f80ff1aca078c0a18d79020a1d0630c8269084f4aecb4f842683a303fc0bb966b028648b20e2c1431af203fc6b280e9004600a405180cb1db203246be84df09b636044308d7a828703fc6b2873101fe35940a181c51ada35cc19e8d750e820744306810501461ea43e08d7110230f0c1d747c181fe35940e8860d020a03a4a0f82691ad2056490296888f530ba41778d711ade507c134833a838b1d040e8814301fe3594017862722d25a8c8828d831ae235bc179941f04ea35d40f081c5273a0e143c487c08ecb5a8c32a474181fe1d949ba87408ecb13140e8814301fe3594014802f01461d9405987a91b0609d41368d71238e35b23d4c6270c4235b46c2833d04d213346ba8d71210a35f23b2c0a3220a35b413682691b0635c431097691b091d063a080a1014e074430680ff1aca0414074806902824194b448d6d0c4e4d923a0c0a701fe35940749198883b35d49ae8d6e873f03fc6b280230052028c3d441d181fe3594074803103a210dc1cf8d7d26ea107405380a1028243943a0441d8062074421b839f1afa11846bb803f01fe4dd42328d830872359407480230052028c3b28d8103c6050420e90650196035c38480c91ae2019c173826d1ad91d961cf8d7d03a2050c07f8d65004600a405187651ae21ea692a80e51aea471c19e8d6c8ecb03fc6b2941f0e6210721cfc0ff1aca1cc401881d101fe4dd476c8437087235940748141083a419426687091b0a0e7cb4580691ada35dc1368c1d1b05107601881d1086e10e407f8d65020a03a420e814121d6419400088c6883b03fc9ba41d181fe359408280e9098a13a427184dd1b0235ec6be81e300e63b649ba90ea828703fc6b2810501d2050c26284e909c613746c08d7b1afa078c0398ed92221050e20e8d71283e00c40e884370c1a03fc0828d7f26ea050c8328709114635b43138d8308ba1d5220ec41d1afa008c01480a301ca45343e38654883b00c40e884370c1a03fc0828ed91afe1d940a1937508b235c43999065083a43743848d6d00c6001412c47659afe03fc08281430e6641949ba90dd08b21c243b287a91ad9074607f84390286419438481d11ada10746b8941f0e8235f49ba8765a83e5a2c3aa8d7712fa360a3a0c46508c24dd46c191971aed0e7e01784cd073d107601780a3083a0b9c3a041d182864194384873321ba10e408287a903a235c4050841c83a310e407f81050eca09b46c1846508c64dd40e88d7c8ecb1d9403247a984d223243b2c00504a51cc60ea8d68828703fc6b280e926ea050a20ec0ff1aca04140748031083a0bac17382e905ca))) (q (ReplayFast.packedGroup 6 0x1f1c6b7822108ca14640a38d8506be0c4c14a86f70ec244348e946f786265cd46b582bd1ae652bc1a4464585ce189ca1544219cf63fa421a8d830dee3d4c6bc87c51af6209c6bb84411af210d46c18f530dee1f146bd88271aee0f640a38d8509ae0d7c2109129210a0c646ba8d6905ca0354322482788ce5d823e2cd79086a1bdc0a38d8509ae0d7c1ee92a908421f14886831906260b9414a8d6f0442474a37bcf531af20d7c0518d7d104e35ec7c98d6f00f21f1c8e38d6d1f5201646b287310dee0b7c7bd4f939af20d7c6be88271af63b647eb90011ada0b647c986f72dfe3592800cf53014622e602d82e711713f5e4138d7b1af235f47eb8fe9a2de35b27ebc35f236e1f148868ed904420b6437b91dd1ae63614bad91d305d2464a413cd791afa13242238ed91ea60d7c4138fa91ade0c646b982e91aea5d6c95597249f53028ca3987c6904f3d4c051807b238e35b46bc835f104e361417580c900b23594bb38f9389923b646b983c31aea5d6c19e97250ec63a5a413c4c9088e3b641af809d01460b8441382671ad635cc1e18d691aea075c6a38d6f2eba5c948948421000e5cbc0314f7bae3635d2413ced9104d3d4e06383191cf70f2c6b9485b807e00f46bb84fb8c0635aa1d0c4472e310d7e27d8d6d0c1a10d46c1835f23ba361430c8d7907424c8442d8d7d1fd24114260485b886a360c1af91dd1b0a13ec6b686191af218341d093211af612b46bb9275018e0c62256c4ef09a600fc2288e5907f10e8621c84fb1ada10d46c1835f23ba361417080a300ba11942318d7d1aee0e843e384ad1ade36040388dac895b028c02e87c7007e35f476c8d7f099a12b403d80c90ab20ba49ba975d00c512b66be960b0bce35a21d0c4e909c636046bd80731b590d7e27d8d6d0c1a10d46c1835f24be0c546c280c7059e0ba417286191af249d46bb803f074210dc99083d71af612b46be84c11fd112b62698ed908a25bba1d0c4351b0610e42328d7d1afe3b64266975d27250d7e27d8d6d086a360c051830d10b635f476c83a106be35e402e84631aee00fc73d8d6f00e20b641108dad1b0213a4064807700f6359c6bd8559098e0f6c2568d649b5b118c6bb8d7f087236b4ba34e7b80ba028c21587c686bf0e8421c843509f635b4186885b1afa3b6414a861909920d7c6c28e7b1ade19441588d7b1ad6099c01e964300c939ee6c08ed900e20b64110971b1aea079489f43a1886a13ec6b6830d10b635f414a860d074235e430c84471b0a0f4c6b582b1209e1d76273865887a7099c10d803d2e3208f43ae870a874310d430684fb1ada216c6be80a3264239ec27483a109d636121d0cd811af6131c0398ed907660b84b8d8d750dae07948ab83d30742093c59c4e7b80ba39ec064485b8c1a360c05181471b0a18646bc84dd10b6119473dc02d086d13ee3068ef0886b10d43069115086a4ed405186130c2a36146bc82eb240d10d66b9843509f602fc8c544fb80b635b413680592e0235d416f875e886b10d413682732e8635b221ac4fb1b0a028c21a8d6d1ea61f1c6b7970111ba43ec38192852ebd10d673d93b50146471c21a8d79219e35acb808f7a9cf739ec88a4f7b889600f426290669cf713ec6c280a305c23d4c3e38d6f2e02237487d87031ef635e426b8e7a9ef75154baf4f5385c24ed405180c7098a5c0473d8d7910b613a42718d7d1b0235ec22d97052e96077c0f282211ace35d46b783672706086c6b54e7b88961baa27dd3b501460bac06480a3276a03fc6be84e71af613ac6bc91b70f9a1c3422d8ed91ea635b4ba2803d2e85113e01a83e307d235dc6bd844f09f536ee6b88d6b1a8f0b94ba74d45862a0a548e94c2d9af235b41698ed9098a44f4b918d84983b05440a749b79b0a139c6bd84ed1b025c541ee80731db213141168d6f05a25c1c87c49479ae2507c12e8227045a35ac6b7891184e244ca463d62304bd22d62298d7e90f742fc6c048658e061dbc4328d7501664e6c6b5870b0f12098c6b78e9b1ad12196059939b1ad6032c051825d04c608649018d6e90c300f49c9481184d2507c04e80a3227201a4177c151029e4dd209ed41f09fd00366bb803f08b213bc13491b11af600342379320801b1c34385878904d20b4ca0f80a309c64c8493a8d77274a36042ac8d650ebe35d418583b3075e00fc38190fb0e0a116413482d3283e35146a382ef05ee35bc6c2807121b2133440e800d027a4a923afcd6503c21d7a3e0cd7f05ae507c2248ee91ada09a479547a98892114c6bc8d7709ba49d21d3c03d05ae507c79580651ada1c0c02d876f074d19166b781d72e490e9e05182d7268a3cac6b789471ad9051e4088d7f1b0618846bc860d0f520e9c6b884e10f8235b413482d31ad2507c0b2864500d230b438581470f120c2c6c083b3076a3e146ba48118f5213848f647c1816636ea3d4cd7f1b060e9c6b887a91ad2507c27081650c8a01a438587890f82204402c816d10f5204627080a30fa74ed406447c185ee51a23d4c4e101461ea41348d6c8f530bd4311942a8c8b114c2248d771af2188493a462f87c630721d3c2eb200235ca1cfc66105e60e9c6b7839f1af2171e313976b04b90e9e26982630f861834313911f1af10e7e17983dd0f861dbc269839f268a35acb6d939a873f134c1ee87c31ae25b6c77842978f3a) (q (ReplayFast.packedGroup 6 0x1c646c18785105e184c90491a30cda0e446ba42f99b0a071417a8d7906be01946b682d304d2507c1cf8d7505f24c8421c84651b061d7c871855903ca360217cc2f51af21834217806501460bd46bc805d222e0d7c17d8d85073e0be46ba83e900f613740e28d6d05a6507c04e90692e7a35942aa939f006a00dc1cf8d7505ea35e40e2835f283e01946b682d32e7a35942ac8d810dae0794134842711b64422213c09d014630721cfc2f51af213740e2805d06be01946b6826901464d749048d6f1b061194990860d104e23746bb90fb007e1c0c45a88c8838b028c17a8d7900ba0e7c262835f00ca35b4169941f04d207143af8d7526ba19521cfc39f1b020d7c0328d6d05a6507c13481c50ebe35d417a8d7900ba4ed482b439f86be01946b682d3283e09a40e2875f1aea0bd46bc805d0146132c26c84d11afa36146bd82f7222d071604e80a3029e029c17a8d7906be01946b6941f02a215646bf8d81099613646be8d85028e4ed422e91fd102235d43a881c51ad10bd617a80a7073d0bd60328d6d05ea35f41d3835f05a609a4a0f92a90dd504ee04e80a302a204ecb96441b89b6209a1d3c61908350e7e1cf8059084e133c1d38d7a884f0bd46be835f00ca35b41698269283e109c3a0841b8c2a051c6c243a785ea35f4051911725520bd46be835f00ca35b41698269283e3cac6c2814705e218546b788dd0ed243ec3e687030846001c464439f86be01946b682d3283e0e7c6c284d70e810e7e17a8d7d06be01946b682d304d2507c0a386150896442c6bd86511ade237487d870326ea01a217ac41b06be01946b682d304d2507c0518849185a111c2648d850dd6183417a8d6f00f20bc406480591aca0e7c43891c8873f07841d38d7485eb01946b6835f04d20b4c264941f088e1bac30688491b0a106c616822105ea35d417b839f074e3594938807700f6359c6bd83dd10221dcc3eb8281030611ea1d3c1e3248e36021cfc0651ada01c4264844706be0b4c134941f23910bd60328d6d00e21324223835f05a609a4a0f91c905db07846b2835f283e5bfa032c35f283e0e7c16782f505da36146b783a71afa133421a8d79088e01946b597130a060d7ca0f839f05da35bc1d38d7d086a35e422380651dd235aa21ac435074e35f41cf82f51b0a031c222897d0c4e35dc99084ad1af5111621a835f074e35f46c1827508b62c3a21ac39f05ea36141af83a71afa13341768d6f00e20bcc6ba82cf0172016ca0f843900ca35ac1138435088a35e43088d83089e360421788c6889f02740f2960f103a00dc3f1844e888b11143068ee8888b11146c185c70c8910d61af839f059e0bb46b783a71afa01c413a8d830c2235e421a84fa8c23189c6d688c71b0113ee1d3841b08d10e9e1cf82ed1ade0bd46c2835f283e0e9c21c80651ad613ec13a8d8308ca119c6bc8d7f1aee5bcc3e044fb85da35bc1798d7509f618443c091ce8c2301c4a0f97271ad113ee17a8d8505e635d426b8d7908ca11846c18d77255a1c2c3c491ce80cb00f413780650e161e24b8443a7873e0bb46b7835f283e0e9c6c1827509f644cc6b544fb86be0e9c6c1827500b6027411384fb211a35dc22a8b0e89f70e7c176842185ea196a1d3c39f05da0bd41d38d790c4e4c8432d43a7873e0bd46c28421018e0d7c21a86031ad64aa41d3443584de13ea210cd77088210841cf82ed1ade0d7c17d8ee9159635aa210c39f05ea361426b82ed018e0d7ca0f860d086a35ec4138d77007e0f642208421256110d6238865a884309bc6b586031aee5bcc6bf439f80b60d7c05184211afa445c6bd84351af219bc1cf4435884235f402d80a309ba1f4a1cfc4211afa016c051839f1b02137c3e9439fa552133c03984211afa016c1af941f086a360c0a38d8505ae0e7c37891b30c1a00f49cd8d6a873f027405181e503c635d46b2839f029e1c0c0a88068886b0d7ca0f80a3276a03242708d850c220b5c885842d91a235ca210c05b06be0bec05184211b064ed406489471b06116c1af8275086a35e42168b0e886b183422d835f088a361427684e71b0235ec8db91290fce3ecc6b4442186be10846bc84350c1a188c6c285c70c8a19be137970e8c8b216c1d045c78e061f0cb884435884235e41af82fb01464e6c6b5803d04de0e8438587892e4209744db942a8843171c31380a309d650aa1afcd71086a360c210835f1ada189c778435f8c8a35f46b8842100ba028c6a2835f099a131c6c28d7b05d601ec064435f9a8a35c4210805d01460d7c6c282eb0fa50d7e6b8835f0dee35bc16c86451afa3b646a3807122561d8c74b91570eee1c8c3d682210f8a0ba43378281072e35d26a3cd730c8a35f476c8d7124b25d6a6a2c6f71ade088416c8d730c8a35f476c8d710842031c26284e909d636046c287c511a344940f18d648f8b01c48ab87771a891bde37b82671b751bde3228d7d1db235c4210805d06be028c6b987c50f8e1bdc26284e909c613ac6b58d811af6361410d807328b20b8486e88d121b51f166b986451afa3b646b8842100ba0d7c21a8d83014635bc03882d911ba1d8c86e8d470f8a032426284e922ae3604468d125288a35923e2c07b0f8a23426a3cd6f00e23b6417582e91b0a35d4bad97628f8b188432d46f79a8e35c2322cd71014610d46c1842109ba19146b68e7b00ba) (ReplayFast.packedGroup 6 0x276002809d00e201bc6b78d67045a4e346058818801700349ba813d000a032c09f8d7100160ecc383813d000a032c03081ed00020712005c009001a35940058731038907b600687311ac9071609f8d71001a23ac6b2413f827a00246b983c3001600346b280051ad2075406588c0827b00240068d65000a032c1348d711ae603941e18d7d1ad205640ea800b103a1c0c0f6800321d5002e038806f268500260068d65000a032c05a8d7503c2002c6b880e51afa35a40ac813d1ada0cf4a60826d1bbe360c0048d6a827b002c6b88d75219e35ac01e8005001a35946b4815901ca35f40f080cb2d4635bcb92913903d9002e005826f04d204fc6b582271ad9002e00280cb001a35946ba81e1001644ac3b1872f027a35b419e81c5001e50ea09ec13d049b00f46b58227000a02cc882413d801a35946ba81e1000a032c005809d01460bbc884413b807e04f2005cd75001a359400280b300e200040058d6f027635ac114813f027a1c0c87d81c51df635b20e2c33d04a504fe00280b304d25d5209ec0050196027405182ef00c104ee0068d651aea09bcba88d6d067a230a032c22726910026004881d2256444c38187630006003cb45806304b235dc223860d24ea35e2004c00501ca35f40068d650196002409f860320ca35dc384968a801b35a400681651afd004e1588312801b00340098d6d1de21ab40324013800a00346b4813b1af215646c081d901ca35f42658d7f0bce11647108013019604f4126842f161a30a44ae81c4849b2cbc6278987038b092c40e413d800a00346b480e51afa04ec6bc8d7f0bce15647108d810026032c30692691af6096c126825115cd04ee00987c3000a00346b480e51afa032c04e84470992401c49e8d851af619446b782d90e3a0764892887a80cb004c3e18005001a03946be80b31de21834a2585551af25ccc8da40139afe001400680131ada1c0c0728d7d08b22184ba140138e0600140068d6901ca35f4065801304da099c6c18d6b1afe0594b4586031aed004e002800d1ad203946be80cb1afe11640b28068801b35fc6b8800d1ada0b4c13480050196019422c845d1afa360c0098d690f521d4c0b2860d2d1101966b8800d1ada20443a88013802635e42ac8d811afe35c400280cb1ad205940ec85e1042a0ecc1da95e51ae9004e6b8800d1ada0b4c13480650e061f0c87d92a902760e9c12a8013084504ee073800480cb35c40068d6d04d20014065809d0146053c0a892a900d1003604e80a3029e0014059800d1af215542ae944a801b05446b88005019602cc006870311365c3a006c1511ae2001406580b30f864aa477d893d1ad635ec137889b10ca183421284d71b0a405cbb3400586be507c17a8d7902760014274842d1b0100160028d7d05ea35e402e835f00ca35b4134941f0146095c6ba935d1ade003430688dd21f61c0c6bf90e72451003612b8d75027600146be81c505ea35e402e835f00ca35b4134941f014604f46b281db03c6359c6c0807720ae35fc9ba8d8508b248240348d8324ea003209ec0051afa071417a8d7900ca35b41af85591afe360422c85df10221f9c09e425785da04ee0028d7d038a0bd46bc805d06be01946b682d304d2507c04e80a3050235bc03c82571aee00fc228813b23661c0c3858073001643ec40587891af6094c271935d019235d4178833d1b0a3594818814f071a5caa12bc2811ade01e40028d7d038a0bd46bc805d06be01946b682d3283e028c1f18257225601cc6bd84e326ba03246ba82f11b0a20c417a8d7900e635ec27180651ada49d44c386131b05095e1408d6f00f200146be82f51af201741af80a304ae0a5c21b935d019235d41788830852f0d7ca0f80651ada0b4c17a8d7909c635ec13484e91b024e543c0830b0766031c0518297075e35d214bc35f00ca35b4169941f038a0bd46bc84e31af601cc391881509d236040028d7d09d6361436b901b1afd0a060028d7d038a0bd46bc835f00ca35b41698269283e028c038822106764e74895860d0eee204c89c813b1aee0f8c12b9453086e361406390d7050219ac1d98387242e35d212bc35f00ca35b421c8810827700fc2289718800b071417a8d7900ba0d7c0328d6d05a609a4a0f80a309ba00140a393b501920bc46b78071027644ac19d91390c1a4ab48228d768277001417a8d7900ba137405193b501920bdc1cf400585ea35e426e805d06be01946b68269283e028c002839f26ba35bc12b860d208a35dc01f82970fae44e43b180610276436214bc39105ea35e426e82570c1a10dc1eb82f91af607148ea847684af0be46bd82f51af21374051805d072200141cf935d1ade01946b68221038a0d7c1698269013a23743b0910d0faa0a041a88515092611e42c28183052d001617c8d7b00e60bd46bc84dd038a01741af80651ada0b4c134941f0146095c19d80050839095e1af80651ada0b4ca0f82f91af601cc0e28d8505ea35e426e82690e32109c6c1860d0f5235fa002c1c506be01946b682d304d2507c04e80a321b6095c002833d221230746b2442785f235ec0398d8505ea35e426e81c506be01946b682d304d2507c0518613241235d41cf93e52572095c1c6878123450e7e6ba81e103ca5c2a1c8c2f91af601cc6c282f51af213740e2835f00ca35b41698269283e028c21c84651022)))) (q (q (ReplayFast.packedGroup 6 0x3ac62d992d09d3f1254ba0443b899210ea74dc0e524c13a6606696ae9d2f136c758495982ae256249ac1a71269008601680209cf7149c66941a383ce068a736c0e32b8d161e36485869c431b14a78428b86560a2a6efc0eb21d136ee1bc965a9b5b1a649664d8587d2544a6c1c69729c53606369964c9aff1a64ae24021803200826bec5a5277d35ee2d994fa9af33edc1b04d778ca619642758f109aeb1a5434c8bea9ae711849194d7180a642da6b7c0cf2db935b6096813100aa4c9a6b5c2991da935a6af684369acf136cbb04d6581a2533a6a3c1e926b90f061e0925a940f056c85949e593ca112450349e593ca114c22c8ffa93cb27947fe4d45a9323f4a699c2f304c1109e2d5957f084d32c63e2881e995f1e6c19f4c4fa66259e2616c855226a5aaa614c7a12d5530763538938981716ecb4346318d5218c431b8bdba3d2181a597c66125392b9e1028e8086171b941be9337061521fe28f887f0b1a2b2e08395b295571a5491f4a4da2da58824f2c4512019275608b9694936f045c2d981b692fb34c40c08ac492df34cc0c08ac692bb099479849478d5a1592475ccc1022e2a3a46eccaf091a0324468c5d52c2d0abe03f85b5206a0aba464c6ab22a61a4a463c0fd065d230e32e96b69183196432982f10ce922d6038913e914758447e4489ba56e3a3a1f5d6d307d521ee2b280f32bd521c6148823290cb0c8419b48619dde056473c485b9eb60d4c7b34849a1560cfa418c6a1105f1a548b348278d920c9c41e48158a5e4bca409c82322c50cc63f786992bde20f2129c3312c7e03b412945dd8d321b14416885f2a0a1ec42f083b88bb753542ed85dd2865094e920963f04a64d12408c69d064245443bb878f0f1617843804717808a0fdc38b80828cf719ec9fe86548fef0e1c8b292e510c6213c2ee87c48faf0c84362854b020e38242f2909a8fa715ec97247cb870e1a743e090a310c621b42f287c58f7258823c0c99710ce21b43c687a10f721e048aa47c18b6e177496b81772d691ea6352838d063e1a64362882d0da21b7484d87990f621e9c2dd93030f035884a1b963e8eef4b7c97247718b5653fa3b4c57725c91d8e82e83488e830bdc0f887411f0a0ec40ca86f11d311d862d6952e8ebf13249bb475d83aa083a3a0d3bb075d1cfe0b08ff68e630584910472782be25ba390c111022a2a0a09fc1470c12508c02782b9027d1c6637292188c47188cb4c4707a17a219c3d088032b9a0d5a37bce471c7637d470b88531c611bc637294288dd72974551838d15011a2e26a85e1083e1fdc2bf465ba09a196c234466f8da617e2336c385072e32c2335c0db076a0d4c3b8465b89b61242322c453125644ec99c462d82c23fdc87092208c5703b43934611839601340e445c780a6013c0e6450380e6500a27dc22122fa09ea07cc0f9295513162e785f709ba159a256c377051241bc01394dc88f74bc472b4479809a025a227cc2118bd1116aae8cf8886b196416584e728a110b62e69616884f15b49644425884a09bc1338eec884b3b9c1348ee488470a241bb82ca883b1a6482043cf83fa04449b643c586fe07221e1c531086615921d3c6d32b090e7e018801f02590e461c88113022a29421c8caa902222f821afc35f154a04445ed435f82260454526433b8a12130a185c6e5079d019602d806485f31a2c73642f5863e59ea177c5b3022e51bc2a242ed8cba01fc2da82ac852f0aa48f983328503198432a4273a13e20da12dd0612aa50966148959684af236441f827d04a71cfc0c3425181de4872126c83f072e05dc97a8862845b0e345e541ed823e4cea0e8c2890cb107161e283ae828f121c32c413f812a038c841413d955616cc2d78d188277038c04a4105818258b2073c9d52c060e341cb89e48147037493940a180a231da04ec75d0ce9003607082b5270d002e2408652801312dc9d14005813a35b40068d650012001400590cf1ad6531cba4400b813a35b400480051ae2039c16b82d1001636146b78d79028e098cb8e863b0c5651846bd409d9ae6003400482df1aea0b4c6b883c302da0d1a005c00905a235bc16b8d8505a640cc6b64009801204fc6b88269001635b2004c009027e0014073809d1af635a40508d79001a359405980a31ada04ec381872b21f604f428781d1020a361209ed3210c1a5ca442c409d801a359426984d1013904ee6b480a31ada00346b28159027e00140738d71001202846bc80cb00c204ec0018d77208a183474f88a281470014059970f001a35940ac813f1ae2001406580b30146226c381870b0ede1e240e28d6f1d3604f46ba41c58e161e2409f8d71001202846bc8005019640cc6c291a31f625cda005c13f1ae2002400587ca827f00240508d79014e00346b28005019602d405980a301ca5da46be8d691b0a132c09f81591b0235b46b997311aea53041368d830c42413a09fc0a11af2132c2668d811b0a18b446340a1801a359426484d709aa35f404ecd8501423602005c227000a02cc12e800b1ae209d46c18f050c461c846bc400b800a02cc05180e52ed235f46c284c90c5a35e2004c009001635b404e800d1aca001406580b304c243446b5826f04e635c46c180e50c4e35f46b493771af102760068d652eae00346b28731013904f610e9202813b00240058d6d013a0014065824d2211) (q (ReplayFast.packedGroup 6 0x30a61bb837f15420e144f78b990b6e1bac14a8c291f1e219c434886d0f1a1e6c3dc89a09853348c5628205022e515a5ccc52f25ae166c0bb929f1082158c2b3823507d2138c8348a498c12118c30349ef95420e141bb837f04a62e646398bd9149227bc10285b728264b5c3d88177185131ce1bd837706fe094c5508b99070a0ea429786d3090631cc2db859b1b02102499695030c120d2456e8bf71dd24cd2639cbfb15ce29425ccc6d317aa2a8c5f84aa197420ddc6068c5d06f6307c1bd837706fe094c3758c73154214bc53282052d6a05dcb4d4aa1987230546188b9914ba2a846014c738da631ccb268c3498e71b4c6288aa389064a542e485f50a123602550c1171ef5280e263911093ff33dc5518bd9190a30e408b831f070a0cd43c5878d226a1ec445283b902ee0814b2b8d0293df3e3c573886717a61e8447c965693430c7ca7e838d2c4a51fc1dc907f066a0fcc06d8265122f0b4c399d1230e6523d608b950a9147121c41cc52f28024c023acc6ab23fe3cec2b246eb84a614bc1bf83770da658e41779327080a104445181512602048447a940104320904b308d811f3e18ec41c85b7050e195431789170ab643141bb837b07520dfc14a86eb13421d644f78f488eb30b7c14a87591e7a0b044ff870f0ede09f46e149ff84ce21446dc49ef9e8e3ce475c844906a631ca16fc2df05b63d6a3acc03d228208f477c875901aa1c1403049a19ece3e5c7a2826705b200f48a046eb95422a8c37594d4922f598414386550c5e15944a3868f122d228e369837706fe4c9c20882ef04a60dec987964d1ada363407985b706960be44f789d91406268457389fe84a71b4c12988a32cc259a447a8da9264d23d6297966f2602593447a8eec9b53094c4518f85261e105c369837f06f604b407980f70c0e5b8491882bd056e3ba41a38da91dfe3be477782f923a13e1620b837f06f61b4c987812d2c9a03dc30396e1057a3ba41a389d71361228e12988a3261d3de6b768cca996334e48d08ac2914714bc1bb837f2802041c31d86d304a60bbc24996392cde0dec2a4964d082e101441c8d810b6e3d4c65895f30d260ea401a831d0462195433085111ef234e462d8cd51a860e344514f79a53a57a448c8bfa9b0314bc96b929f0ac132c61bb86d306fe094cb1c86ad05de193a48bc603050e08ccb4c865490731b4c1bb837f05de1f161bd834889471a3c2b242efac7214bc3559281260241748ff8417080a500493286470ac2589c2b242538da6094c996837f06ee0dec41c8d8105de2f0c5f08a51179a2fc42b5820518de32c45fd42ef86f60ddc1bf82531072245c369932d0926144425182ef1a2e339c7c28ab8894732f46568f8515150bbe3e282ef07523fcc1c38ac51f0a33ba177c4a309e60bbc54b47c58d9e2aa4acc82050be2207c3e28d22922f1b4c99686ab092614bc35e86471b02144448b8cbd164a347468b8ce109e61a4c6918fa1070e0ea4620824f1ef1245e9968917195a2a5c6738117040a382467749178d561af4323856b1572045c6658c5127de1e343cc8b311a7634d448b8c5090731b4c99686ab092614bc5d98c8b18da29e47d481170d26191c652831d193e2bec19a878b0f2e1ae4606425386ee1b4c41c8f9304a6322c651856d2c9a32627c9c37f06ee1b4c2978bf917c215c42b68bcd17e2595c2e485f5253e159c82384650c09094e41c837f06f61b4c1298ac31a42335408b8d431c120814b268d3884a70dfc1bd86d31f2615b47eb82530bf2522a7ebc5b70b92332c55c8d3b022e23c647894ac84a70c84297858506fe0ddc1bd86d325ae540c0bb929f0ac61a6c1298ac51a822ce408b863f1231094e12985f91661094e7eb90a1291e259c4228843109e045c3d090290f72094c5454fd78c7618fc3038cd1046a489a7c9c52f06fe0dec65e8aa91a463e4c5928fd7070e16dc2e494ad1a2e21b43dc90a89faf540c7fe4f938da633842bb964d1a2d20e6249858506ee0dec7eb8f931072348465e8c8b1f520c8431d86b71a46518c4228843109e523c3d090290f72094a41ccfd70d9e0dfc1bb8839194653e453c48399f263f5c1bf883919da3e1456148399f263f5c249837f06ee0dec14a83212ac23ea45198a8b0c76193c56294630c1a0e1ca48823710c620e426c877884a70c84b1f82531ff7069cb10425386420e1cb1f9179295a077c1294f939fae3e4c7fd837f06ee0dec3038235056e529c32a8661188255845628a8b14f21a74a414ffb9f263f5c1bf83770c923fecab08d2319162c947fecd1d23de31027fdcac514662afc53c91ef14c93e4e7eb86cf06fe0ddc1bd8ca31586348466a811705de4f8c8aa83f11f261e2c6a186091d1e363481483872ca93f5e5fc837706f63f5c2db8bb317862fec7f4c38710c53f5e1bb837f0a5e4b5c0bb929f0ac61a6c35a88450f422ecc5fd8fb7907e2e827d8cbb1178252b45fa4fa98c0e4c649924f938da60fc42548609246200127c2c3f505dd3dee1028e089ea70304a434f31a0c61592795d29f0ac51d8e1bd837706fe1b4c96b8d8d253e35b42b384630ec605ca788c17725e93c161cb88369ddb048409480349adf074c6b7472783a61c9a322c03f0c893b9e06e96f49dcb1694974448389065b3a491c0d112453b66038911a8eab035c3aa4ed586fa4d326bfc6c51afd) (ReplayFast.packedGroup 6 0xdfc16d899f0b5e16b42d587cb14e229bc2038a6d0aee549c52b499f85b614bc0dc859d0b6e0dfc4cf94ad070e0c842f48fe910ce21b43c687b9066a0ee4083853b034e4c3c553499f86ee326216dc52f06ee06e42ce82530b6e217c101c387133d06e61bd837706fe094c0bb8dab0b6e04dc4e2869503721b14101882d102e219c16d8bcf140654149878c8b0ada3262501cfb1148659e42b6930f17590b6e12989c50d2a0dec1bb837f03721b140bb8dab0b6e04dc101882d10ce280c16d8fb1090615b49878bbc94072a1c8b2856d261e2a0a16dc37b06ee094c1bf8dab026e27140dc81770b6e165c10182db0d2a1b14416886729661a7498795310cc215b46328b8722e10b6e3628c690642423c646420386f60ddc1bf82db0b5e16cc5018203191b4c3c65d4a03a61e2f72101c5e904050b6e16d8a4f14ea2a1c2f4d4ad22ee594a16dc2db261e31f216dc5ab05b64c3c52542db8f96080e98796d083730ddc1bf8dab026e06e41018abd0b564c3c55642038b5e16cc9878d1a83730dfc1bb8dab026e0bbc0dc8bb7193a4c3c4f341b9938a1a541bb837f1b5617540cd80e90b2e04dc2db929f02ee0bbc1bd82530d92215489a81b9178e45c44b582db12b6333c547869510ae1d244168817261e3304b7e88eb136e537c6fa85e91cb6075c1018a028373094c4e2869506ee0dfc364882d102e36ac09b85b703722fd452a96790ada4c3c5f241b98d92094c1bb837f138a4f9c11a869510aa44d40bb896b22e209e41908dab026e4c3c20e869510ae1d241bf908f154206e4aa8807d05f60b1a4e2c37f06ee36ac09b817705de0dec12989c5158e34f45fe8cd9194e08142d786990d92215c3a4930f136e34924e2c37706fe36ac09b85b702ee0bbc1bd8253052a27125e7c3870d8a215436e91350cfe58fa4e2d30f13892ed664d8b6114f62ed41028bce938b1b14943813d105a20a442a885710ce422489a8749138a326c5b08a7b176a555464649c5938a0e1c75cd6492c7d27164e29155178936ae1bf8377253e36a6297856299e32b1c5fe8ca71a4a32ce3648cb099531b248984bbb8b5a16d455c4b998f420d6a5cbc0cf01092b06529848314a91f063e087a8953b16bc54e86a10d6a21143d08ac114fa22945474ac18b5e20fca938a6a953b295c5348aa314b12a6e54d8c0f089e25aa54dca9b107e229466c4a9b994e2d84a8e8a7a91534594a6f8c1091430e14b554483a2ca16bc52187f7148910761c3838514d10bbe1bf837705de1aac29796570b923caa177c37706fe120c129837b11422ecc1bd837706fe094c24188a10da60bbc20e88a9191e1a641bf83770da60bbcb6882530d8a1b443dc837b18ca32241029413180922a64508c6d0da60bbc450841d2da214bc45481172a721b143418c85193a0cd410291f70f26360c0de817710361294a05859c9153045c34c86d110ae1e543f98339279653a220ec6992da229f453588a914ea1b1442a90290f2e295c18f8f8f262e0e3483f8a250b7a16fc20e91c5049e54a2450c6d30d920bbc54d951b153a295452788a1149629141c386971b024714820885510ae1e644338209226a1fcc52083271f1e1a94a549021068216f42f082dd01e221ba54ec6c9153a2f843648dab0f622fc4102962117f52a765dd8bc1177a2a749968bb8953b36ac40b869707ea13cc2b593150be206c4a0e4a9b8d920bbc34c832115824cb454e93e710aa1b4484d8797226a1ee454d908f1b5232f254dca9d06422a6c5cb8b99157a298c518917904ca41fa5ccc56b15321ea452d4b9794fe15ac5434a9d953a33c454d4ac1a65a0c8434c86c90a5e41746548a9b153a2154368885721361e5c89a87b910362b045408a8f14fe2a1c52c952f072e16dc5cc4ac1972e28dc53486471d5e2b025cbca9d0b0a594cb108177286e1674b1285b714c62e5ca978a5c95372a6c5568a83154e297c2d687a899530c8434c86c9211e33c442a86d110ae426c89a87b9103636a46598c1711d632a465d8dc3907e069c6374da99b1a2a840d396529b1b5884b7483b889071aac36984830d79360634b882d1b5616ac5274d6d840a5882681cc7d070e5b425e7c69928d9120e1bb837f179e50e424186ab0a5e33dc2ea969b253e5bac7984cf78a5e33da658c5b3022e4f025e7d4390d561b4c8618bcf20b931f6b6685b30b562a1a639cd230b5634ea5e7c52f2d36121c94f8bcf0ac92eae5fc8ac3196233546a18ca3175634825e7d27508ca12ea5d5c1171c112a8e95f96529543346c1028aac949b13646bc49ff949a4b9247cc6a5072e218c35a85b7108a4b5c3d088f893df59f44db49e794fa323c6bd8ca6933f0e3460646eb8dd629c408a899e8dd7045c08889e684a71bac129837f06ee0dec3698aa113de31b455189ff175631f453781172a1659346404aa38da62a8c5e78c29991629e408b8bb2979f32646528a792a162eca4f7caa106ee0dec1bf86eb04a627bc66b8bcf072e32cc5dd8a811732045c2db827384e645525e7c37f179e102409f4bcf8dd60ddc1bd837f075227bc5508cd7072e1b4c5518c292872120c193852f086e31cc5e74cf79b02166a639c6ab0abe15942db8139132d30a61bd86d30d5a52047808bcf86922f3c7e449ef86ee0dfc55089ef0b0a0e145cc85b70f0217246148d3a8f030e1419387811f1d))) (q (ReplayFast.packedGroup 6 0x411c2a442db960606e20d5c0db0355094e1dc87b10f661e3442392dc837351bca5e41ab86ae0d540c1821d24a504f609e9563022604445f1413d941626ac08b89d081831b4cb26837b06ee0dfc17782530a5e0a540dc869b0d5a0ea409e82db01821b140d583bb090617742f28a5714ee0e34aea96c90bb629bc31e840714d917963eb87f68bbb1b1434a83a928121774b1c961489071a5424185770bca17741c6838717251796b1c8a46877706ac06086c5052a0dec1bb837f04a60bbc0dc813d05b61a5434d852f077629145d38b950b5e50241cb86dd17724c3c2a485b70ec50eee362852f07762ffc53585af2ba90eee1dd860b14b10eee362852f11f257542bb8a7e8357030414a837b06ee0dfc12982ef037204f416d86ad077606ac66543bb81820a541bd837706fe094c17781b9027a0b6c3568bef17622e7c8f78ada835706ac3b88a748357545cb7686c50a5e06ac60495d52d92551464041ab877606cc8aa8e090f1606ac87a41b3836606bcb5a40c1852a0dec1bb837f04a60bbc0dc813d05b61ab434d80c117ea2af464e8ccf1a6e3154a8b83bb070a547c2038ce90c7a24640d992d281830dec1bf85e5151e03045e345e586f60ddc1bf85850a5e094c17781b90d3604f414a82db0bca1ea4060841d14f903060dc837b06ee0dfc2c2852f04a60bbc34d813d052a0b6c2f280c10b5e0eec608831f12ca580c9808549020e50040908129123231dc31d96608f5358ec5db45e58d2a0ea42f28a550bba2f1a2f2c5e5151e31c461185af0d9257522f2c6950752177453e8a690d920c84aea951f080e2a642bb93f5153a4bb4a1b93c68bbb08146ab8e8685b70b6c5638d3d17fa33646538c5f0b5e081434c89c485b7161461082db17e6326c6668c532a2e1e042db92d7260205dc083889285b7308436283a905b617742f28a8d16c216bc19088752135179636285851d0e267c53d87c114cd17765298e8717890b6e34c8a53178a08146aa413d83721ab434d82ef06f60ddc1bf8253052a179416d9287102e22a409e85dd1a0623f209ec13d151a29ec3d48a668bbb1b142ee85ab0ada478a2eeca7115061f2c2ee48a98d8a16bc41688550f6244d445488fd0dba16dc96b8177153625ac8f1856d18c923f63628c211836478a454c6c50b5e20b43d88e871ada308460d88a8902f1b14943881711fa3a1c6108c1b090523f65298ac10ada292a40bcbc5090615b45de45e586f60ddc1bf825305de06e434d86ad05b61b1494382950bca2fcc5e08a4f17ba2fbc5d88903173e5bb42d991ef0dba431c8e2904109b20b5c0ec8201205917960dc837b05de0ddc1bf82530d361ab416d86c52a2e179453a908f191117960dc83772a2e0dec177837f04a61a6c35682db0d8a17948478abb0ee32adc53191ef146117960dc837b05de0ddc1bf82530d361ab416d8d191a2a30f48f78b2085b70b6c4d68bf485b733c494382db0d92279c5db42db85b62a3c5e388fd19810b6e16d8a550ee22ab216dc5af040a478c8e2856d2dd106e6177837b06ee0dfc129852f037216742db82db0bca33c4943881717ea29545e38bb717ca16bc10286c92b1d205e40b89ad957a32746598d1a902f279c36488170b5e20b43d888fd1982323c5508d8c902f29f455686c90b5615b49f388bd226119de0888a0c8bcb0b6c29781b90b3a0bbc1bd837706fe094c33b85e514364c3c083881713ee2af452a8a7d135a0c8420e90b093ef1a542db89f717ea2edc4e985af0d9215ec9af49f793ee32748aa878d0f620ee4501c38518a927de2d792990af6524c4f64817951e333c5e389f70b5e15ec94c45e586f60ddc1bf825305de06e43ba852f0b3a0b6c33b9301024204a47a98549020e31dc9cf905f0bca2a3c6678bc718e216bca4945e586fe0ddc40b8abd14aa29f453486c922aa107419086a121361e349fb85e5269d205e34a8377102e2fd45db8ba50b5e08144e2c6c9070a471240bc377102e3274a8b8c550d9245541c2909b0f161e3489a87b12d5606ac1dc481786f616bc1029539037a01f416382fb2aa20d246a94677958e34f45fe8ca70c1716bc1ddc3210d92574c98742db8a5e06e42ce85b705de0dec1bb837f04a6161414a82db0776182c33b8817133e27145d187d7181d27162db8ae6933f271453d48178b6e16145f98c9b0f02314a33bc6c50a5e16742db82ef06f60ddc1bf8253052a2ed41c38677133e20b436e88170d4a299cb3c8c52933f1dd429783bb06ee0dfc12982ef06f60a542ce85b70d8a2ed42a4930f020e161468084b7133e16bc4e2ca530f02299a4cfcbf3157638240d581b51b3919de33b869921462fcc6278a528c1733345b08bc50d321b1454685af10524224a62930e87770dec1bb837f05de2eaa16dc6c506f60dfc129869505b60eec63e882921121fc44cf921b138a18ec65e8bc31516045c2a2886507e208d4305499f86f60b6c1dd899f0ada32f21ddc2db077627161bb837b18d90eeea92899f05b606e41bd837f04a60eec2bb89c50642280c53fc5af2a46101c53f4a038d8a094c84d49c58a5e16742db8a450b5e217c1cb8b9487770b6c1bd83bb1785267e1bd8ccb05b70b6c5f882db0d8a14bc0dc859d0b6e0ddc1bf8253133e52b41c3886710be3604a8d85af1496101c52385770fed267e52185af10be0e345c942db86ee) (q (ReplayFast.packedGroup 6 0x3fc0a885d901820dfc0bc80151b62385c48582bb05860b04b788e6d1e4e3bf47758f0301d23c7410e803d26a244ba00ac5d901fe17442e7803702f205441bb837b052a074c06a817b002a3624905872d0e5e419488687510e1208540bf8dcd05660af46e48db5043a467413d8dbf1bba0b9c1d6417f86ee0dec1da83a91bb9005607f80370bb217442e7817902f605b4084815101820dfc1bb837b052a01d448582bb05860b04b788e6d01c6008c07480c9059e06140bf83a900de3a447f88f991e9e00547f3418580de3e547a18fbb1f5e3a1400ac21d002a482a0bfc0d503a60ed410a8ec90ea239dc0bec72f241505ee1bb837b02d20ea40028e4705760b0c1608e391c4638ec137866a82f30544060837f06ee0dec08380ed007605b402c8559276a0ea40bd81a701aa05e43a8874f22721cec03191f9021637747f68e6d08823f9a085c41d02162a3a0bdc06f1e463c540ee8db106fe242c15d82c3058239b407180c9059e3c9c77e8eeb1e063c741ed84cf043a035c879417983a6069c06a820e806f042407f81510bb203041bf837706f60a5401b81790352074c01c90ca82f301f4037817702a20ea478a81dd02f2382c70b80ed008205b42ac8f23019a217404084410e1e1c4478e873920860614793841d099e2a3c1cc871a82f305440b48e7324161cb483287110e12214474c84930872043478e849d08823c9c8268f22821b41f4a84403782a204340a8837f052a052478681a903a6432c01b8041026a3902084c0ff02a20dfc1bb837b0da60a5429393010bf24a0409081371cda042402c8f3b0ab64ed4aff8eed1ae243147698f0d1bae06a4abc4109a5021b4c2fc93010bb20422086ce8d24161cbc3a88d6f1e19042e1cb8a58821339b429386d302e6042c086810882cf03349eb410d8a4e01742ab83e30d2604840a883a902f23bb4862939f021a36246ee8dc909f636fa086c10d02ce39cc01c96e682cf482c39787511ade3c5477e84fb1de9042e0b98e6d026e048429386d31cd23ad46ce81d5019e042c2ab904507c60174b7083a902ce05e6015832e82cf04840a88eed1ae25ae2085c52702131d641a440ff8bb203041bf83770da60a540b380ff0d8a042473d9301250204b408380e901e603d40858d511cd217f417790431cda16dc7708d9d1d6a01cc0ac80d5007221640da81d50e5a1cbc3888751172e085424f8bcf0da2271c4f4879508ea4524376410b82120dfc0b3837b021504360ee81db1d21042e9808e7b025a1b4c2fc810b0aae57ca085d2810bfa39b4293875906964eba084c16701820dfc1bb86d3052a04c433785d10b9e067c0bd80590ab204247038e5500de17f47058e1712160aec16182c11cda074c72d8e391c4638ec72884cf07ba0b4410e804b01b63b142f7410986ee0dfc0cf817902fa060476f837706fe05e40be818110f2067c098837b0da617f4705890b05760b0c16080e301920b3c75a8ee11d963b1c75e80db008e087408581f50212140a085c10b1392272c0fb810d0a05042e08b810b13e207dc281417d86be281408b89cc82f70ddc1bd83a90cde17442e781670da605ec2fe417982f21bac4e3417b86ee03041bf819f0262382c03a890b05760b0c1608e6d01c605ec064842102fa05fc75a8e691dae3b1c75e8ecb1d86054c132901482ff01bc0d380ed1ce63c547938eeb1e063c7477a83db008e0cf413286f482fb385c7038e471c4638e471d8e3104ca19aa0bdc13100b6227c37b41798222044c5d640ff8da617e40fc816701820dfc1bb837b0da60a542e8819f0bfa03fc190817902f628540c0817d250204c433b8e0682fb28542d493ed208639b477086e91c16367402a812d01d203cc73488590e5a1c44428849f213505ee0fe81111992060470381311cf604b40798ec082f303fc36985fd06ee03041bf85d1033e07e40b3837b1d6a01bc0c0817d02f2332450a81111c2e3c3409885270a9239ec79d90431cda04b47398f271b6203dc0668323079e0e3c8888385077503fe36985fd01820ddc9f6837f0ba2067c0fc816706f60a54638893f13da250c64b81fd022216a475a8e1702fe05ec09885270a9239ec8218e6d025a3c9c6d880f7019a00e4191832505b63c0c15980ff0cad0b6e1c782da87770ea478a438f859e0b541d68f14864b250c49f8c850df20b3c2824323899e134c7918f2f2516411216dc473093e0c8c84d42078b5206dc3a38743211242448ba41f982ce03041bf837706f619bc2e8819f178e2fb44e98bb703fa060475a416786fe0ddc1bd816714aa290c522838707520d1c7e4416786ee0dec1d4837701820dfc33785d1033e16dc1bd82db135217640b38e7b2602041c09680f303f245543c587950f1a40a489a884f0f624b941038a8d0d5657ca103c3871f1e594cb108dcb1d2107e653581f91e2a3ad41dd8e7283f3479c0ac8e9082cf17440cf85b70262059c2ed8a7314d65b2c53886eb090607e4103851f0a82391c7038ee50ab21fd41c78e550f2a133c19a91491c960c9428145db8262176c1c3815f1c8d059e78a8e1702ce0e1c390416794e65b2c53886eb0906147c2a0813902cd176e5428a830e4206e2241ca6b0dd637d47238e0707770e3465042db956a29f419082db155a149c73d9301020e04b419a80f70f2a213c349869b0d561ad456342ef8a4e) (ReplayFast.packedGroup 6 0x44d442787b122325aac8ad83b9076e0b4c85680ef02b6036c39981408477173c2fc41ab8f1617e481495de830b05e40be81090cde16dc1bb8ca5176621f47c7417986ee0dfc0839301185104260be837706fe030400a814502120ddc60641098da64fb408483870cde16dc0c2817911e2299c62585a903020eecb294179870e06142ec8107260205e20c2cb9d148206145d141798356045c0bc8c43034e17a20d5c321250e0e1c53088a714ce297c34e94ad0aea14ec28f810f0232219c434886d10661e343d088030f720ccc2c5962122f20f840d54179822e30ec0c096b4821331345348ba5021216a40c091550f16424489a92c504f217e42db858f08e219620a2c0c106fe0ddc1bd86d3028a05e46088109047617e2084c1072602042211dc5b7174a0c845348c4d030216a4a9e91550f16424489a858d06ae4b1428e851f04f25ba494087590c5e19520bcc14502fa03041bf817917f60c9c11d8a37165a060445287a321120cd4b40810726022c9a11dcac5070a0c9ca9e81b30f323abc6988181114a1e8c84483352d02041c98086471a3d06ce193878d0f420cd4b55810703024c041c74179828a0ddc65241458da657c41bb8f572a7a1aac1bf86d3028a149c98092810bf23cec2b284632bfe173c317906301ee0cbc9cf8654828b0ddc0be86af002a17640608295028a0e347c786a51d0251fc43380db0f1a1e840bc8327107e265c856815b24161cd439787ff0ea21604107827b2d022fa20bccf8f10da1ee4434879b10ce1e344d08bb2828b05f41bb942f06ee0dec1d4817d1eae54f435580150bb203041bf86d302f208ec0988151074e05a40cf84c50bf217f40a28c0717263014b65851f06ba1e2c3f683350a860c741f882e705790516357814522aa1e2c3c9878d2052424489a87f30f621b7c851965322f21a8c6248181058505165ce8a411736060428f85a9064a39942c681f7028a201439a87f10ffe150c229858282f305e40d98b9d14822e6c0c0851f0b52163440488070f4e21ac75c41b386420aec52f8c3b03660604b1f83bb8f4a1e9c403886d299a163215dc11714c908ee1bb837b075205f4060837f0da639242e8819f1bfe08ec6038a57180a5b2c28f835d0f5e0ee49d585fd12160aec32c435da052424436f82730b1508ee0be80c106fe08ec5308a4122aa1e2c3c9878d205242443f987b10dbe428c8bc86a30587297c16b851f0b4a56b42c5854307b6126c3ec423b86ee0dec1d480c106fe39242e8819f1bfe01bc0be86d303022e74704915504024eac3c585fd12160aec1618e6d2052391471b8e1f1c861b7c57284d307b60b7411d821d1d890d2e1bf837b0da60d2c0118017291204d402c816d26e10d2e3e2835d0f8a0dec1bb83a900b20dfc9808171113e0d2a1aec05902e60d721a5c34b1be2039c71e43998302344408b8bea871f344c08b8bec867b0e1c70483b90f621ebc3a29029217a2fac72b8a52864b0e1c0c08e570e8640a489a8eb886470fa4b5e42e78aa211949bf9062857b0dfc2b28533056f3a3c304417d86f60ddc0be82c1064a1b4c1bf80c1057a4c04083829505ce0adc19a878b0f2a44d4427833d071e0c8c546438f866a1e54427878b212242845478cc9030217e42db858d0cfa246219ecc7121422d82192c31f06422ffa191ccc719b20604610896a856f18ec36980c102fa4a04aa08607056e17e4767865885cf0b9c54285a72a822a02173c5a90b6a550465a42dbabba2462160c37b17850af694085270d5654f47ab87591e76118c1f185630c8e589a0bec17d0cdd0ace0c0811713dd085e3398652840f5984acb418388ca5b7a0bec01501820dfc1bb837b0b6e05f4662818318ca2ef454189f1030204440b2820683072a2c636851f0b4a060a108c1810565060e5e18181030505f60a880c106ee16dc00a837f06f6085c0be87c5042229ac5ff8c672d9631940c486a50a3e1e2c81490910b161b64139c4710cc2194a108c5d9042209cc5ca8c19182e045c2d481810a3e0aceace915484e71abc1cb8273197225245de8b010b0216a40c087f9036a21042928523047608dc3764273872e09ec5df811704e509ee2d981810a3e06d2108c10b150a2964541851f0b4a1a9485188670f42200c46c81f90b1505f62db86d3042e17441d4819f0bb247fc636817d0422331c65c8c19177e0e5c08b8880842316a40c08ecd2bfa0e5c28f8b950307163408b92f7100905f60858a8514b23b347838327030608444cb817d0ea1085e6118a8f18e22f1c6648cc111d6147c2d281810b1a49ec40241f988e207d613c8658836b39f4b55418997fe25c45d34185830216a4383417fa09a0fb42b2417b86fe0ddc61440158da600542fe41799726295c08b8c0482132e945348117188903fe6648bc7198223ac0dc40378216477a00ac37701820dfc1d3819f002a3b4c1bb80c106fe03fc1d3819f002a00dc1608d9d057a3af402180e502a217641bd86d3052a0ea476b85f91d6a173c0eb90cb019e382c0b488b92ce500de07f837701820dfc1d3819f002a3b2c2ec837b07523b5cb1482d502a20a5401b829501ae3b241348ebd1d860adc0c48efa806f0b540a88eb503ae05ea00ac6d30bf200dc00a8dd701fe042400a837f02f105ee06d8305042e08520bcc17302ea0524b784015806e173c2e8806f0212)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56c060801506fe3434a7682210085094e8aa8795109e03bc8114221a2aa1e4c3a48aa92dc6343a0adc01501820dec1bf8cc3043e05e402180a902b658e4656415ba9da32e48aa87930fe61d243c5913521220c840ad8a83182e060472b86a1258a4fdc0fc85e10b1d087e00a837b199605e4054804322aa1e2c89a801501820dfc55c821f0302349a10fc8a518a106d634a944c80870ddc00a804319310346204860480870ddc06880c1015205e41bf80152a5a06d4021856d1915010e1bf837728ca29c41028042836b0344060837706fe0054a96817901520deca768c6481a30dec1bb8c6d06ee0dfc0bc80a901a206d42bb963914d906d610f88450f1a06d419a421fa046295a0dac31f14ad0346060837706fe0054a968179015208140da804380860ef48c287b10cfe51da021c37700860344a6c869d1949034694c820504a60b5413880d10d6a19fc19a87930e92206c0db81bd258259e42f881dd09963592068c845109a1d143c6881b037a45242f884a71131010e102825305aa4a6414a86b72a7e21144268745103606dc0de96790be2077402180d10996129c37c41b586ee15dc0bc80a9043e42a43d8878d0369087e1bb9639043b585463d41b5a7de58e4600417981520054060837f06ee0dec5f3815702f22ec45d38baf036a2eb410e85772c722ea210ec205043a4bb45c9421d97260e345db41b5840a15b49709311176d05e600a8bf101822fa41bd80a9002a055c060837f17ce05e410282c082f3060436486951cae11ec3a387430e961d243f89091103e1edc0ad8179177a06d42dd8bc6836b17ac2c785ed0aee125cae441799ada58ec1dc415b8ada52f20abc37f14a102a60ab80a91741055e083930106f6055c65e837b01820dfc0ab8117150a005465f815b046a181c31d86b7108a1fbc9e4888c82b70dec060837f02ae045c5428015197e05e48a887930f2a1fcc427888d0d6e1ad41f8815b0d3e501c54441b38d3e18fc3594185822e31020abc157022e041c98080a9188105f6324860682f73d247d282651ee1055e083801506fe055c980817b157a15b4556417b820e4c040bc80c106fe0e1c0bd856d102228b40be85bb154905f61c394ad29aa21b43dc827122f105ee00a837f0152298a0abc17906421a5400a80c106fe0a540bd8157157a0e1c34e89ff1fd24b942e087771546074c422884f0f42161c3dc8355043e45e416880db1169055e1bf8179018200540bd8157158905ee19088b1155e2ad41c389ff1fd24b942de8aa303f6082c422884f01da061c3d087b922060d54838917882c3193c303415b82b60dfc54b415b86fe190c51941578b763fa20a2c8fb077102a60839301015205ea08ec10714d62e9c08b930118c902a600a837b06fe02a4083811d260232fc65e411d802a03041bd837f0152330c350811d028a2a14522851f294e1ad411a88450fde4cac3044145822e2f0a08ec37b015221d465e4109a086194a054c3270d420a541c2810920464bb49e3884510860fcc3d087970e5a02a48104109870a0c9c3508107002a0dfc1bd8295260205143d090212d56042419386a1070a05143d096ab215a03b4810878d0d5e05840d389a302ae0d0437f879b109e1ecc35983b701b60b440ad83070f0a1e0c3c387290e761d4c9108935041e3644525811d008e53f20adc27129fa29420abc10702720d240b74145870a0c9c35087990f6221148ad833f06820ee41db83f301b6245a084c3b9276e1ecc0ab920b0f361cb4054c33f221a0b64110827c802b03041bf8377052a176400a817d028a4fb40848185064e0e140ad810726024a1c15d86a104f606cc161878d0f4253f481096ab043a03b48568325036a1e0440680a904ad06d61c282c30f425aac076878d29fa408410e80470d420c9c15e83311d0206d42c343318da605842fc811d0b6e1c944cb872b07e50af61c282c30f1a53f43d09021043a1a84369853b0a3e14f419881b50bf216dca3f94d501b624420dac6a1070a4ffc9698e8109b2183c3bc41b38da6041c98082bb070a06cc55a8aad0a76147c4be95f1036906ce083930104f60e1419381b3022e1e643d8884522b62c9a13dc3850da60af41a58a5517da09ec5f2434b8c760e142ec82c30f424084b558279064a292c2b88a470c0a196432a83ff08120cf62738490864b0c9c35090ad0302069c1af93ff1d0229349db42bb820e4c041c286d305762fac5298be304f757c413d42bb8576349408b8ac6857704f40a89287070a0c9c35282bb2c425ad474087b10f5e0e643d09029156640842c382790cf50aee1c283270bb217e42db8f8f28fe265c43380db03aa0fcc3d0872f2d561d441cc820e82b704240be8185070a0c9c3698377002a0514060837f05760c9419a878b0f1a40a43cb91350f624084b558f1b12de1a9470495f91f1e58948bc84d905ba056cb0d432597fa2fac5298181107e1e9c43682e7abe23e3a15dc10902fa06141c280c10da600540a2834b06fe0a5407782bd05762fec16187a12d564ed41c283270bf217f42db85d10a0e52b419e947f132e0b3c434886d01b6056c423879b0f72482c8ad873285871b4c43395f129590af635083850d66211442185f90f4240a42db96ab295a29540c08bec85770a5400a817d02120614ab580ef8d420e1419393b9066a1e2c3ca878d0f2e) (ReplayFast.packedGroup 6 0x2492011ce2704ce387200bc64b069a50b408380171316008c422878d27de2412011c6a10d6618ec02e40178c960d3402c86e5285a005c011903b0269192e3258677112119ae264841e8c33161424846158b0a061a2f5c3852c9e408202cc0592b45094e363968280bb0174a0640bf863e094a02dc37f01260b3202cc059290a1b849964059869202fc33b80590c9658e444340598cee0164083805a817b0764107405b8bd6224202cc0bd0cee262c9b785b700b214e40b9805d00b6008c00b8133112a38fc714866b111e186430a929c8cef016417c44a38d22128a325c05902e502fe02c817305f2221205ed5a3017e1b043258951017a0ebc02d892513222614469838d266919ae02e805b202618e431d8b2e8caf1a4423d863785220dc2307c05527c1182e144836f03e2469496746018d260da48b945f38d3e1a8457445ef8d1e1a4431b95a911cd17ae02c81708bd3194c32c82f122e517966c183350d061a24a1845dd8c9a102c30245dbaa924e5a2e2d5f30a8e35c21a1d14f068516e611386068b270e1449c93c50365160e2c18df68b0f161c0d681a91c29161e00281a71b5d160e6d181b1034e362a2a1c4e322a5150669c948b1a2d14ee03680731b3114962c984e507d9141e5c7830119ad140e296854c89ff0e5c63644fb9dda1532254c0311f3d127e0d28f9e89071a4c23dc5370a6a00d223ac56d164911ce26684fe889f49e4063811888431934068441d8dc259321fcc21711810f8674795090c110f3e0e884e7259d0eee2d6952087331b143648ca6871f24d4b33814486bf0a1c32a435d82ba48520eec1dd03b607540f08eac83bb0d740e981dd1cdd0d76b5f8e62864b0ddc14482c8860f1a642d981171d410b6632686c085832eec54f85af19fd042e03c8f18806f00dc0858a7c857b0dd41b542bba04640aca54427d8ae215b45b3421f8d8a4c5a0dcc3911352045c4e741899d4a00120abc3a92ace4ca20a2c03b01aa057c030413780e20b44895411981ca146207fc595026e152a060c4bf0be612ea054c4e7289d012e30380438812193a00ac04306fe02a456180150086030405480ff02ae0ddc0258c9b02320c1c08382c0823334a40c0811705b1012e02180c1015234bc0258181008602a482c404b82ae046408b80ff040a0054021837f018202a4a99869906ee26dc3a387430e9642243f8909127de051436386d1181e012c4324145ad02325208cc119028a4c0408383770152010c07f832502ad05160548043018234bc0ab80ff0302081402180a906ee0dec138844f028904660218d21015303fc0ab80a9002a03041bf837706f61b4c14a82bb1a1a04640c481b9043e09f464542b390920ee213ec6d306f60ddc1bf80c1002a02a40ab80ff057604640c481b9052a343410f820503020af210fc2050566045c28f821f040a1b1c34c827d0f261e543a487f30da206f4a5e85430ad612a48bf427d822e4fbc606421f840a05440888131068e383a0dcc18901fe0dfc369837701520aec0ab8aa914ca28cc55f8a79070a147c18f86c70d321a9c75787990f361e343d0883d0f6653f419a96511e36408430085ff076e043c9a286ef0ee50626060837f15621b4c1bb837f01520aec0608d0f023203fc10280c106ee055c64996810f1a1ec410f83b8823b15ac70b4119818200541bf86d306ee02a415d8d0d01fe055c14a8d270da60aec64c8ab90302046468a8c3d114a1e8c590879b1d5d04660c0851f022e0accb4081f70f161e4c84891350e921fcc95e858d2ca63ac42a184d1093a01145cb85c510161c3a07fc01506f6332c07f80c106f6331207fc04301fe0dec66a40ff8da60dec1bb837f015203fc15d8cbc81ff0dec1bf815706ee03fc6368a8b03020accb4085e12b7e1e2a07fc37b06ee0dfc06080a902ae03fc08e8181151503fe13e87990a3e1b1c34c811d064206e444481170232043c07f8a8914b222acac186a7100a289c419824f0c0217fc91a40ff8a7216ec07f411d94d604740c48357a7be52f213ec5390fde200ca5e8d7d01fe04720abc37b17860ddc00a80c102ae2ecc5f8827d17d10aee82e86ab0a4e4a043ac82bb2bfe118cb1342bb8d560aea0adc8a1279e3aba054c0430152056c5fc434b8f42200c1ab868910690cc68498fbc82b70dec02180a902b63352192cc0f2a16329a183cd2903020b6662982c3a7de4274450404b8a3e52f4ac192bd0a8615ac2dc849b00960fe20adc2c3002a010c06080a902b60a5482d91550f161e4c89a874905b2060469742d9aca647dc69e42c3808602a40ad811710ea3482160d3011a310af61388c408577149c8ff8f3b0ac509f60c08205174209c61c2879f114108861c290b0843f0e146244179ac6a49e20adc37f00862b0c054c6d32b21010e110815b02f2010c054821f0aee09c4a52427ba7f64092138c64306f62c12129c6a1123108860bc8043064202a406091550f16424489a822104a6246433e95dd0b52095e0c092c503f21642129c37f018202a40bc804302b6088412980150c862cc2129d1550f2a213c3c987490ed225f48fb422182f202a4021829504a600541bf8a6302f202a402191550f2a213c0ad829504a640941bf8a2282b705e402180a901820dfc14a821f02b6094c11082572c72296a12bd1550f261d24b719639184d08860548179043e)) (q (ReplayFast.packedGroup 6 0x84c44e4ab381ca4a424d4c9a915652ade6a29499292910fe224843e956b10442884ab39fc2111c7ec4a85950a3f42557c4f31a0d0d2e63c8cef18560d2c6714a8588823f522a0d48b0a823382539cd0f0b522aa2488c9112bb529be53785b50b4e29ca537cc7f0b5229ba540ca85196a16a45404aad84de4422530d6531ff6455228dc57718de146c8124a5d8ae255824d1c9a314ba169c530498babc2262a553c07900ea4f52552c56d2c79140e97f84112d82090c2814aa380f201d41654aa18ae22f32542c5b50b4e2a1254ecb7f2aa62c9a54dd6791e2247da54cca4d13f92a5613c88d8947f554c51f4a91aaa62dea38fc6490e3d2a3e3c6884915b92a261348fa2941305dc1e241b983720e445044a878cba16c41fa89a094ff03740a949e98afa2d72406c0cd101911ceaa589e881bf037c23945938d3e164a53ec0cd1ad529ae06e8a6a8ebf03543af4a798c92561a4e6c649139914ee037853a94ef14acae74a758d32551a4aec2d312b9109e2b68426886b10d432a492d89ae5862406c0451259077e0ef880c851700ac14546318c8e18c23e5c52f0f95096603c825885eb1a8417a462b82c618aa536c0db2e4d028e0ec80a294d713249284a679e2e398252dc6c927cd09f613e8b6a94b31aac6c24199adb206623c2cf170f0909f65b2827d0aee2dda52bc693237a151cb3f45418d5e1502527cc510b563102526c5710afa28224e9c0310866274a468cc870b46322243fd3b50c76102cb3488d110fe00d2525cad70b4e2b62523c6d3058924462d2891091f323e459c431b8326595a15fc2bf0635291658c863f1a0923ee47d8ace942f31442b68c40933f267c50b4a43946618fc55f4a3194622baa520ca41155216bc68b4a418b5616cc55c4a39ab962fc2518c63f18ad1c7e21796610e3e2732515c17501e605ca50dc31f1819285e67985b5155128560f491a4881b1034029854e941b065c506859f0d22466a506c1970b41282e4ff863f15c527fe5a48b5493ef37046358da51d4d27c64e894a72a3527be5e88bdd0b622f4a4f6c9ed186a16c461e49ed8b5a16ac61849e986f21d2cae849e78062274e29895ea93a327442d785b518690eee1dd8b170b5e28aa432c37510c9274652e85ad14c524164828c310b6a297a482c5b30b622972481c9050b66240a4e6c6ad281d22a645482c4939716cc08b9506939359a43b149c799ba16d454b48b3938a22cc54f49c58b6a16a467c49b78d5a149c73d9281080a176a4d6c57d0aee285a4d4c45b08963f4a3ecc7d92601268e2da85a9186526864be867c933f16cc2d88a9e93231e2c3cb907e931730ec2d38c30930b2f94a538c4492fb1a0429f496f95c61b6a4b2c6a1063e04542ba93f692bf10143b14951880618124a1cb250c7e347249fc04f00a6073a49cd56915b924962088604922f52ecade8d16912b14b444a49118b6233e2482cb150b6a28b2481c5b1145523f65878571164923ee31f8b8a91f318fc6a048f191e211d623a8b3091e318fc69a856d1a3923ae59885ab1649239e05980c70a2d237646e8b0f0c7e33aa46ec6430c7a2cd2469d5fb15a50efe1df922e8a8315dc2a048d1882e22e631d8604916b045c4584171abe605c2458ca390cba2a42454d4f50591229eb18860687fb0ff43b148a58a5e2342450c5290d25227e00a82ca8827104c2a5854908021f62209c52b0a5a1f64209854e912b1f642a548938b4a16ac64848918d3a168c2dd9080911f16cca87488783e20322442d2d916550abe32e82ae842316a41084881a2a24cfc8bc487f8246140a097c0f5025d21f611a950c90f30d347f1486587461e120a9c1531e812126a95930086970e5cb3b85bb03020d2c433483d8b4a147cadd91548e030c7c19a85b70e021e2a2b0c5670ac210cc990483586fe20ce04981ca903f16eca4d48179d0209c42db81771ce12046b5195ec900317243e7430b915e0c2c3e747ff8d6642843508c2e8cdb19c433980c8843b0874609821d0cda318210ec21d070a585461747f9900216423fbc7f70b6a16bc66d47f7952a16b454847f181664a3a0c6c18d0f0519fe673857b13f9088619082208caf0dfc33f4017802e195a2e2c0170b89140e00b85028217005c0854483802e120a23dc01708f513ee00b84fa8bb7005c2ed47ed802e35c23ecc0171dd9055e00b81568faf005c6bb4207802e081a3e5c01711b91f1e00b8d468617005c1854259802e096207cc01701f11f1600b91168143005c05047c1802e42320ccc01703311ea600b95aa8f3f005c9cb4787802e49b23c2c0172ae51e0e00b96848ee7005c6dd4771802e59623b4c01718ed0e8e00b83a28ec7005cb044505802e14123acc01722411d2e00b95668e67005c7fa472d802e535a390c01728291c1e00b87c68df3005c9ae46f7802e4c7a37ac017210d1bbe00b90568ddb005c92a40c9802e032201ac017006914b600b852c8dd75ab42fd46e9876e09e417d94168cfb4ec433e95308dbf0df499746839ea227f233fc0930595182e1bb860a8cef005c1bc819527ba123c7fa409b8136504402786088c9713b43d543df8d8a33ba140c01708f6490c01a416b84f20a0202cd0b90be1005e0b5895f00b2005c082c6e32659005ead1801702090e4e2d585bb10fd092e193824b07260cfa02ec43b0cd60f7c29f4017802e) (q (ReplayFast.packedGroup 6 0x30400a86af035e182430393b5255e10145e3828711a600d21c5c6af0692182406085f3035e257483e81a1002a310c197810d086a09e41f88607276a22ec32786b7170e1ab442280510d261e843f7851d134614fc1c58a5e92bb1824060801518861abc0d78607276a4abc20280351207149c3278bbd2dc203f44a348d3a60247ecaf945f3ad8e014421141af852a181c304843908ce0d245a48f491ee20f4c7ee416187be1fdc89840c18c12181c06088d302c2100c20a84872962187c0d7829d8a5e17a20d7d3b50e9628bc24141618182181c5a483130d5e0d24324860907e222ec0d785f31e7a306c0b08679053917ce3048607035e2d2418986af06920fc445d817b0d6e21143f78c1b0be506be3038b4906261abc1a48f3d035d095636a8bbf0dcd06be4698609080a03043038649276a22ec60d81af14de26dc5df41af91761abc060860716921adc42287a10f1a182420b941106260d243068f491ee206bc7d28dd704362b244ae825491a70304303831316921abc1a486490c120fc445d8abd25fe3cf446948fd9e8a3d9c1328fa291a723f435b88450fde234c4818b24957b181c1898b490d5e0d2445d8f3d15792b2630484050c0e4ed43a58a2f0a5a316255ecc1b167222cc5554a2f86562f12516cb1d04a62cb2481c88d13aa2b62469ca2f111a28b245ac2392759058635789030d6621143c687ef02c22aac5148571164d0a764818aab11a505863678161053a15c445a94e094df1abc1dd8a29155615dc59945f39206268455e429d95ae19745644161959a197458a40c18c120fc445d829d02c210240608a6f18bd058614e85f302c129ce34a8a73186233cc1298d0e94e722345a34a6f979e55c45378a73105d2f3e5e7857107bd29beab886b3108a1e345378571152e2f344b88c2a94df1acc422878d1a462dec6208be1182e32f250cccdd0aee33fa4d1ca6f134517ce30494110c0e22ec357843908ce0d245a4831318a6240c60d85f3105e35746ac8d4b1ab628646af4c63970a15dc5b44c618cba33fc54f8d7b17a9317eaf188450fde317c4468a7315625a5c5f44c5fabc621143c695711a4629cc5bd8c4117c232f45558c17871a53f415186fa8183121ca5888c117a613840604bd99682275451e4b4799f2338c5438b8294330a841e941618d5e05824bec97d10590a7630386090d5e305a0d7c3a90c12504445d8d611e92375c7e48b47006e286414e82a700fe2f648988c39190a4fbc0d792c498ab4b141ad83271741313614380ae977b18848268652887f3d9c7e38f45087e0f4a583cbbd04392bfe42787b9108a1e845768aff29de2c1a54cc84f0f7221143d08c4d192e53bc6644a4d953229342ba8ce0978b181c5a4887095ef22345e28397071a14fc633851d26112bc657a8af115ee2f9e2b8888c94332d1c01b8be70cba2862469caed11a620c2629c3131e79313eb2e8f4483c7078c6bc4c2f985e2d62625c26d1ec9310e1438434987b2e142d58b7a987714142fe4c35a04e51c42b14c338806182215fc04f057d30c6679865d16f530be32e8c82984f2d4432e8c368097012c3044c2184be2d242dc4c1b959e197458c4c198c0e182460bc40b0c9d305635892c9108a1b2434087ef0a7e2bd2609ca831719304620a8608981336547018004980f0a1c5e34a838cba341a540c03501f203cc2b14a71911a33ca1d0c03d0741297e52f8a711d122a0a537ca6f20422a02602c1891c3513b627688c094e729cc2d985a51561300e2b68b7a95772aec8104c01993216ac6454bff98d216ac6324bb7ab2a349c2d28d1691174c8c2de888a94073de45014abb84f2051a546cbb7151a082455d4a8d93ea2edc5464bfd90da4e2a5fad439090e23025f9c5cf16cd0ebe201803486d71984a5841e986d60ebc1b581e906e12fb69908beba426194a50cd16117cd26ae50c89aa972b2e542fc4217842e4e0432c4be797ce0e5c1c68c6297cf300c1c38c1497c717241404bdd832a14d424785a08a6314c49004a03993a280c6674bd3816602d433a4bd18d4a1b6c6578868979f1b143638d12978f5b141624bc5806e16cc5dd4bbf8b9233da5deccab0ae22eeeb7495fd070e0e346024bb99e7e19625dbc1ff03fa33325dac6c91949286650c820513e92ebe7f984471fd92eae99086529753348c2b68d3a974f05947874ba5891a4a8a5d1d5710d692e7e909823e9737173c2fb4b97890a1962589d3b5170d2c0eb13843714032c4c2b145ef886617ba4ecc9d9049e280256dcb0315b52e5626f8514972707ac2b34b5587c641a222acb5508ba11524d3c24f134d2d766cb84411b2a00145ae81a91c012e1e9c795c300692dae99094530ca52d9ea2788c096cb527472784411ca52d8672c937b1c992d7670884411c252d5622a845308b24012589c0c524192c2659884f3163105667518f2d1bda3b8c0ac924a88b7022428c445588b6114422a901894532c245888a2922c22c4a12ad45904aa0b4c7e145838b06099c4fb4b49ad462cbe3118654962f1524b38852c950b3a4c5424b0388b2114c7c042f185e20a4a580c09d0ca9116e804845b20052ba6574826704d23d0a574cf6504de3cda56dcf8308a23e2a569cf331b720a747ad4ac19f0611047c34abda4362c9a55cc7510429227626e81188697339c1a58a96842b035410a42139dee) (ReplayFast.packedGroup 6 0x22340b18ed502c62fec01393b517d22ecc3e593e90cc250820b1cb410cba2f52086c11727c6460c35840c199c60fc404dc51f00b9010e02188bb0c1203044828ba11882181c086864918ae1a7c532811707e2026c42885f3184d026e0da8d832a6d017608b95bb12e1010e35086090c0e0434231864908ce103c21c83f11692030402188bb0d6621143c687a10fde026c02e831f04aa556413d837b0be62f1c4288c2904f22364691897115890176a7b8bf717e22b745288bd517c2093c2b6936102263cdc7c58f8709ea0f548eb805c813722ec35086b3108a1e34060804301360c7c12a955923e209ea04dc0c1133e22ec3508607021a19245a4804317ee2b7412791f117aa294404d8b410cba01fc6a4882e82c3268490d8be4821b043406081611856299452e8c4082c32e84086c6a10d5e181c3278609018241f4086958107e2010c45d86b3108a21343d087ef1036092ca7b81610be60cbc0b1832910a230a41608cf319c22aa46918dc31a2d0ca61bd958113f22c4c02882cd079605d2160d5a10a7d058e060824b29ee22ec35086b310961f4442287ef0fba1abc303864f0c1a18241f88bc917e22f3456e8a5117aa2f8428d84f30a8a22340d8845f239a0c420b0c0c1049653dc45d86a10d6621143f7878d0c120fc40b0854104aa058c4d08a9082c31abc5e481608497010c8f8824b11761a8435988450f1a030412a955304f72dec4b88a3c84ab2c944b88a3284971a8402191f1018222ec359884504aa1fbc5e68bd516822a1c5f0421b869a3cf2060d63907a6086c11e88bb0d421acc422878d04360304021837b0c12105c5e383bb07a64fbc41881070aee4c3c144834a843709ec61b827b11761adc42280c100860dec3048417178e5a8c1e983bb04360ca4125869505824f442f98c828497337454f88bb0d6e21143c694fd27de1b3c35088430f2e213440d87a106f6182420b8bc70a221fdc27884f712d209e414a865f0512320c1259241072a20723fbc5f1036209bc1338dbd2d863d8a194c27b07a633fa13dc8bb0d6e21143d080c100860dec3048417178e0eec10d83d30652314413c8a6518560a2428d8c0d06421fdc13d48318f4220c2194c8bb0d6e21143d0878d0182010c1bd8609082e2f1cb51827907a614441dd821b052a0ecc9f794fd106222c4b618329051231e446c8cee8653011c35b884d1036146c279876103b2017c13383291b7922c6b518ae8906309e41448c9911b234ea1ddcba1018222ec35086b3108a1e84021837b0c124abc2f98bc7176609e446c8bfa8437086c587857715d6030456e821b07a6010c1dd830f11761a84359884d103621143c693ef163214445198b0f161231bc30481b1256a379a1ddc8bb0d421acc56e80c10436010c1bd82c504f221143c693ef07762c623fbc1a706b50eee426881b108a1e845198b0f18de23340d38c5515f5086e1e98b3081830f4c06088bb043615dc61585770fee0f7c34a86a110621acc458884516d2230c50c421b87a60eec06088bb0436314435086b3108a1e34aa9875b1331030645a8b5111761a8435888450f1a240c9f7810701821abc8e086090c0e58d498784170c9e513c32c86530c3e2b242939172916b22ec48183bb12320f4c61388b492331a84a73955292070f4c0b048b58d6e42ec48140c187760f4c45d80c11232251c4cc88b5047926664cc857707be1fdc4188b4a933328ec5a78b6f0b6a1a84a5f8831020e1b1c9878b80928f144435b88450f1a240c1608b8516d22dc489884f31ac503061e980c10776181c5a48ae89233086c0b049038472554c4e88dac8eb7309caa98b8482c31a5445d86b7108a1d6ca8d87dd02c218241f88bf114a22d045ea84f309611d6e3658bf114a22d044618bd487770f4c1dd88bb0a22306c5988b0f15d615dc5848d6310610f4e1e9840b0c110f4e02186e520d60f4a33fc6ad1ce90f4e1e980431566575a1e9c0430dca1abc9da86090c0e101420b83d32bae225498085470c9e0a34b56867f24ca1d6a428c919297e0c8460643d38c0e2d2445d86af069a3cf41e98aeb15ba28cc17a89b88eb759345de89468cff1bdc1e6837507610f4e3578f3d183628a42be89bb136a45844cc438b97c252f45f44355935a19fa12acaa117c108f662885771855086e5f885771799058e6188c6117b1030650c865d18c5010e35786090c0e030414a8163092610442048349169209540d0804307522c1c7a28f67189e086c01e823d0eb61c4c4288dd11cda3f1c22c83d284ab005497e91f480871abc0608163069218243038409002a2d24965841107e24ed445d81a1086a310c1d4827900862e1c18e86b7108a09543d087ef189e0d5457840438c0e1abc021860884ab182406081a1108640a442287ef02c610441f88bbb006e22344ea8a9915ee2e720d0c377051210d20b1c0c1052a181c30493b50d5e17cc1d4838b002a09541a48b4902c605f42318467081e10fc5e38bbb050e15b42ba87211406039c0a485670b922fca0b1c3490be60ea414a9581021a41f4583832f0c9e1ab45c3869300a214bc62781a11c7a374476681ad02c6378212ac0c1002a18242f98607276a1abc9578405178e0a1c01a84050816095448148d3850e0d7c32c867109210e2e30480c10be6181c35781af071614bc469895dab0241f4197956c91a7)))) (q (q (ReplayFast.packedGroup 6 0x10d62d487f888670374828442d8d9e4e82140d40505010fe606383f8884f15c408643d3863e0c84570424984921de20c6c8cd08463b5403a818d079e0e8a1e5c1d1079e12421e3c6a11889063614481d12dae4b3c273818c87772e841cb8bb2869715dc3b0424b8b6215c41fa824a8653172c24692da8583197467c427b8a4e13ea125c6950496211435886792afd092e3f7897c847b173c2fb84e1021106d635990a12add021eaf983e080872e1c01a8691086615a200bc65d171d0036021801711760034304808704f606d481e840b276a1abc3738c3718a23174615823d09e6224410d8c48836b102c6138c3718a208f460685ad1951021e021801704f60034357808710ea22ec5768ae1291e2b5200bc8bb001a18241f88017036a27b46208a17186e31446248c5d2b36224424b8aaa836b005c02186af04963c7c3578043001a005c0da860907e222ec6208c51181a309c36484268497010c0068017276a22ec10d89ed142e309c90d8c5c836b18249da8379289206545ee81c90c1e1d2cb3f8473145e2e1c39086e7078e0efcb15877101e60be479e89ae802f22ec021800d1312005c00681b51316010c45d86af004e092c60d8aab15d906d645d8043001a26249da8609046e005e60f8c41174230dcaf48c0d10a216c435986c9020e20bc4228c270f420f140bb965318b90036021801711761a843598027001a06d20d7cb310b5a2c6200bc8bb0d5e06bc00b80430dce0034a2482c0863721143f78160802f0c6c45d86a100861acc4219029001a005c160c6a10d6606d642287a10369005e1be8609276a06545ee860f0e9611cc00b8a2f07060efc97786930ee216dc2ad90a305f226ea0d7c32900860dfc0d7800d0d4222ec357802723e21acc160834a872b4abc4af434b908640a41d486090c0e0a541a48b4915fe2bbc4b786610ca64134821843e86530b0418dc00d0d4222ec35988450f1a2b749f7810726021a8435988470d2a306c516891115550b0645d800d0d42010c35988450f424ed43048237036906be0d7804306fe22ec35086b1001a009c4c483a90d5e0d2457f8aef1f9106d659c824d15f506be0da804311761a8435888450f1a211c0068695035e09ec9f68c1b10522124525427b8c12105c20293b5145e1d8a12ac16317d2094c5ea41af836a18241f8860711761a8435888450fde211c0d78255058229cc48886c50cba19248f141b591761a8435888450f1a06d49f781072602010c45d86a10d6221143c693b50c1208dc0da83f10f42003460d8c1515e6093454e85b1163909369f4816b11b106d602193b50c1208dc45d86a10d6221143d081b50a522ecc1268bfa836b18241f888bb0d421ac442287ef036908de4c48379032a2f743078733002e10b40ab41b582c62f545f085b1134105ee85389fc801b1abc021817b010e1824205800d0d4222ec0da86b3108a1e34aa9827b18c608da13dc6070d5e1824205864f082e10149da837f11a600d4a2e96e0846f2e145b88b832ab622445c741b58d5e010c0bd80870c12102c29481b5214a0d520dac6af008605ec043860908164ed400688bb123206d481e821b0dcd06d65b4805f214e270a043c989010d06be5388cf882f706bc0bd80430d5e06d411b837f0c12310c9da89170a821c840a4811f02d908de45d81af008605ec1bf8609086a009c35086b1108a1fbc3d0827907e208dc46c82559a62223469142379926223464541b586fe182421a8283004e181c5a491f1069206d412a817d16ce46ec79e421b914a086a0d7c04302f622ec350837f0daa1acc0d788450f1a003435786e7046e54ac1e242379d52063c10dced506fe2e943e5878305060b120d7c04306fe1b5475486af23e20d240da8c4d0c0e18245a4802704aa0c6c390417b8d5e181c5a4821b02f61abc021824b0c12003445d837d0d421acc422878d0f421fbcaa9827b035e300c11b427b87e22db45b78b5716e64d8408395b3107d08de35086b3108a1e34aa9884d10361e840d785ad171e2d64445896727d2236411b91ef0ef106be3ad8b770b6206ba0bdc6af0086092c30483f10c0e2d249da800d117628bc1a5832904f605ea1a5c34b2aa61e5442790a117510d2e357827d137a103c1ff877086531a843588919108a1fbc160cb7b111a2e0a13dc37917ba06543078733077e0f0479e424b8c0e2d244c4821b8692314a0d7caab17110586abd8be0801b010c3578161001a021e3038609082e10145a493b5214e086c189963506320dfc6268087283600d2006c6af02c20d243038b490d42010c45d800d17c21acc42287ef035e15b45e48bc102fa314c5f780270b262ec20d7c00d13de1abc30483f10c0e010c29f851d0d02092c0d7802712b9092e00689ef1176058c898400d8d5e0d243038b490c12010c0da824b06fe009c057825502fa119c79e969d001a194c2fb9145039509561d48b07189d092e35783490c0e2d2462941b58692181c5a4860902f60dfc0d780270c9e41f4ac0832f1e7a02bcb1a800d0632073c52b94410c3e194a0bdc3490c0e2d24189817a82c318249da860700861abc0b08be10816101420b864f0ec64c0429390a70d5a4e7cb5e887a82c3010c4c496910c12010c4c4853911761a8435888450fde06d41f889ef02c106d602189890c120fc435088bb17e21acc2b688450fde) (q (ReplayFast.packedGroup 6 0x7479a457580e249722a0c45908923faa00bc0171a1105ee18c859a82ab24fc12240c198660032016c02d0bde2e1a04dc15519da030404d8a9702f626246568c2b0a8215ec677838d19c215d42ec863b0c0e08d44b08b0f179a0c7c49995b12a2a1e3c26c82d703b20c0c912457b81820f7e0aa863b2cd20f7c3034541818218ec0aa8ced0c0e08d461594a7179905ee0608ce70c7605546768607046a30ac5e6817b0a82529a0bdc155179a18ec6768607046a30ac04d8a9702f6529a060c0c119dd05ee2bd817a81832f340aa8ced214221143c680c1046a53f461540c1979a026c54b815519da4284422878d001a030463c948f020e4cec5b495b5161d03060aa8ced018232b485088450fde026c54b815519da00343788ce725fe1824670854107e24d84446810728f2338a060c15519da4284422884f0f72210c3cb878d161e2f349898c2a81372f340aa8ced0182003411a809b275a30aa04dc15519da0304006809b0c760554b3483df8c0a258c98085c50d5a563204dc15519da069406089c719c235ec67383df0c7630ac302931907e24a5404d43df82aa33b4060800d046a045c19c8795109e1ffa060c15519da550467085b3022e030467790a1108a1e343f794e127960ce2060c15519da550467083df117630acaf4823501820c1a2e5d4a322a914b6b60852d2a89030667081170d9e055467694bf201e18ec2a0860525fa030204dc09b19c5022e965837705124b3c0e88b970f0a1d2c911808b0b95055661581550be61a0e32390548be71a0c6568bcd19d617cc48285b719de1b8467385bb19c61aac297855f2642166a482c15523fd17ce677838d063e17ca341c9050d0517ce50b88368343009c14486090342051c2f94905979a27e4673815519de30ac5068a29071a2412514c31f0d7e149c656854b020e42c2506cc2b19de27e4673815519c204544fe8904906f1a9419f95f5106d27f618f838d216127e60aa8f56920b1afc6564155941a33ac6158b0f02aa2da46778905046a090c12089f90f161e5c4f78c7913fa198496749fd985633bc352878b205205545b486ab12c61b642db81d114b21e7a4fcca2913fa28346158bcd2986045450d8ce0920b28a41a386e3141a33ac6158b0f13fa05545b48bcd19de18244fc878b0f2e27bc63c8027120a17ca4fcd3f113f22a5c0138c78945305545b48015141a33ac5e68c2b063e33bc1a28b0f195a1ae43cc86ff0f361e343d0886d0f660ccca5482350cc253bc9678c7882ab30ac5e68cef02aa27f41a28b0f195a0c0450cc2392a2905565068c2b179a0c7c0a88a190f2a28a46708155145a339c4c48346945b1a641ef85ab11121b44671865d17ea33720aacbcd145230ac50c878b0f2e05445068ceb19de1a9418f8131161e093c1a1833f070630ac6108154945305445068a1b8a4e1aac940854b080a2c0c43d4a19a96a4fbc43a8ce086870c7c12783432aa5285e1278b0e941b1aa43238c2b0d7a1aa45e68cef0dc61b84b528cad19ce08d4ad88df30b6e16ec09c8da919c509de1279553060209da501c6472a7927e6ada915516d2044481e8a9693df0e5c60e42aba6820aaa4f6cb8306022caa2facecf208617d24eac7b90f2a1e9c53049d18486090401a48c78456231a4e1c057274653d41208778937b0354034426d99be09d41368f5e937703cc8de87ec936f15942b3852f20d919ee19386a528fe45e42db87b327b2158a31ad6a30c690d6e2a8906283eb11c40fa835a88e71a1c239867a897f0de42438f29141a412c25f49b58cb20fe49c0475b881252043ad88c093671a6475045578aae154482f49af809e3d848254273908a210c401902904e5116e22d813e935b05cc17c89b2934f131c24a90cc934700fc03195c101aa3bca4d0cdef296d267e571919e9333031c8dd498b934e2672163d6a31de20b1a33ad44309211386270867492fb4bfc006496f9ed613547b94233850a08ca4b5c9110a5a15224afc6710ca9257627285d683db25440f689468b0f161c75985871b3638124a3d661006a090c3034919882e1822488c2410c1114b6957852c8f97417c3e549058b9e068244ac8950a5a240e202854891a7121c96140059bf60012461c05700691f5e27187d6916b1a5c34c8be09163422c0de488b9a7216ac690487190e22c842d28b2890e3168c58f4851ab6e2fc2425cccb0b5632f20c4c00503120a8471a460f873e29da2a6c12b0c1e1532418cd390b5a341a3fcc4852a2119e61be867888b7508c3b0845b21051fde027813a8fa334e45578cec8f974e7c5e34787a5e6121c18c4677aaea1f2a1fec3fd0f0d13b63c687a10ced12fe25f86530cb20224085431989da194a141c4850069016e049837f0cae016c99d81cb05060a1c93c80f5063212fca2084c28f9732e42d18cba8c970de43254779a05e0a02285c50b21811d86240875b8eb6194a08fc191023e07223adc48109c212ea399c3970ced1ac66c38655052200d233cc1252b71192e24394b11e520654506864a8cef4554565896a8c3f187c3b9465f832a19dc095860f26190dae1b594a88c3f0a443c242739ff209cca0c45cf890e0742045c289258e0f3c04583a28b970a24967867303d115161908a1a89f70cac43843cb803e0f2a27ac0150701125e2c2904c88e709e4b02445f88222c5a21fc699241d) (ReplayFast.packedGroup 6 0x1c2438687110ea61fac6b78ebf03063da40b38493093202920b3c5ab010a3dbc06580b11f3a020c27c8e29098e059a0c1cf71007216ac99c870d0fd61c1438880851ede179c05180b1094a3ffc4d38f9d033504de2ac8e7881c73afc052d1451ed9028e0428f6f1ee6028c2ef8f7081473dcc0518db91dde07640428f6f099616ac06580b5014a1f9c40784f9092612642528f6d1ed25be4a2740a5807216ac89c8740814702947b58f7301463db40428f6f1ee604dc0718f68826f269c3f287d51d3d038e7b683dd1dde07640708f5d010a3dbc26585ab0196038c7ad90f7026d038e7b680e1010a3dbc07181830572180c96141839e7a0e8479940e387ba02147b784cb0b56525a051c0e11eba02147b784cb0b565c5c77780851ede132c2d587e70fc644a41b58edd014502967b980e303063db40528db906d703841b540a59ee60294071436b9eba0b5c168836b1eed02960c18f6d014a02147b784cb0b56032c38587030e1a202c3f5974c8eab06a475f470b9dde00e42d58740830702147b784cb0b56060c3f387e522721f543858f5d01c236e477780390e834ce47b8470b85aa0b5c7b382fb0b563bbc3858f7513ae1d540a2815110c24634714470b9eee02147b7862f1d3e3da20c1c5ab010a3dbc06584f9093236e407097171eb9038e0428f6f1ee6132c0718db901c23d7432b8eef010a3dbc2d580cb030619de3f387e32272028c00080628caf16ac04297171edd038e7778f7303b201b40428f6f099616ac065881d01561f8c2c284f90926126407145ab810a143e7b7850588b23dc20cdce2902cf14947b640e3a09a3db2042c0cb01ca038c6dc8039010a3ddc182819b00c6059c0e3962e833702147bb819b07af3dc40e3c45308ba11247b48f750c5e3daa0cdc7030f861dbc0428f7701c636e4777819b014a029c0ec81d703a607547b98f671d7e39e43a0929f2e1a0d447ad93471e660f5c2ac8f6a83371c243a987050e221c0c39c83051dde038c6dc80e51eba032c059819b1c5206c40e38fe5041a29f47998295076a3d6c9c082291ece0d4440c91f91d7d066e7b887050e221c0c3e180851eee038c6dc8eef01ca3d7406580b10a0a066c7b5809b0a1e119c7b489571ee6149453e836a8a4b06940d48ebf01ea21ca287c7050e2244e423590430ca23d6c09b8a7d12de06a42cb8ebe8a1b0a641b5c6511eb5066e0428f7701ca02d405683e90336378c83486c113ae57cc58889ad06d6155428687ed0019066e38587890e0a1c44381876f010a3ddc77780e31b7203947ae80b108ca143c4eb86511eb60b4453e8299124606940d4827f076626c475f83511456066a282c0e31b7203947b696431ed6026c232846113ae3aec7b4436b9ee23bbc4d68b0d0ab217847b943059dde060e0b28f70810b3dc41b58f6901ca3d7416b80e31b7200e40368eef0196114c99c8703010a3dcc26c81d91039021606580e501c636e4777836b1ed200e42299339060a1c243a987050e2244e40b28f5d016a02cc0428ebf0352074c4068a7d0106020410690371eda3d6c2498295076a135c29293811ece3dac1b183e90306418c30240858e0a1c44381836b1ed203947ae82d701c636e401c806d1dde032c2828a6d103a3d9c0ea8e7901f6021424e8f6d0b2e246c0d181a514fa0d9c7ad4085810a020c14c81a5271a3d6a282c0b1016602b426b84d31ed63db4a1f85970a0a41b2182c70b0f121c1438891391eba0b5c79e8f33038e3efc3b382a11c5212740d281a9060a3db475f81f701ea40dc7cf84d91ee50dae0728f5d05ae038c6dc803900da3bbc065836b1ed6135c7b8844926721c0c382870b0f862074388878903b2074c0ea8f731d7e39e41eb8f330ece0a840fb8f3d06090f5e07d90bf01f602b42ad8553083e0f5c3f6436b88c202d41f1906901ca3d7416b80e31b7200e40368eef1ee205941b585591cf216ac2698f6d0966410c2e485108b5707541f180cb015a44244378f3d01d2155c461436b9dde3dc40b280e51eba0b5c0718db900da032c0588f730bc213640ec9225015606940d48585186a3afa0afceef10c2057c9068e28853b1f8c73f416b9482519c0b5864b176d05aea338a4f06d6293c14e88930cee34ac32b83850d4a21c41808eab02d651f21b5c29d11260dac4258c7311d62aec85a822c86d7293ca33829d11262ffc45485ab045a51ec1b545ab993a16ac647429da8ce2edc4288a4111260a5432584870d5a0a72428c8eb14822edc3258c0118e6222c44988d11a6a18fc85088450f1a56d442848d198e6222c2d58d1d23de293a445ca4106fa4cbc44548a995f216ac57a48939482519c0f68c3c8c170654144860a90670e142f247f99222598432695808907090412184828caf224c468413f827e051c1439309082a11ea1d7d29b17f107b6049837f276a07b496593b506fe4cec41980f50ff2195c3048287075d1fe69da86030ff227420f6c9250c0e07b4b2f41f9ad021e2c8489135257a07e4962443f8a3e045c21f46e9ac6a22a2305c60b1e41179699d810722aa1e2c3c691350f621ba4920433f8d2e1792124c33f11b216f41244905952a1952458c101065d221e2d7811127e207fc458427182ee09c23ffc0d5244911565cf84548a8315045d745f38b2e2df22f8c4df110d17be0ff85af0be106260c48c048af7))) (q (ReplayFast.packedGroup 6 0x74c3818f73103a137c0f780fd859e0322026c04d028646ac033cf6d01463da400180a50872019c2328f711ed600fc49e87cd0e1a4ce477740679eda028c7b480a508723dc4033804d00a636e46db8eba80cf39e47b680a31ed2029421c8143060a00fc07e80670e061cac905827c80cf0c140338e9913ae36dc8968db881fb028c7b4803f014a10e418281a5101a36e40df8eef1d7e48f499c40a38006029421c830508c23dac0978e7901fa3db4051893d1b721f247369065037e037a07ecf6b1ee203f40af412f8006000409784b3030504be052800308c23dac21c83051eda04bc10a81bf03c108561828214825f3db4052800308c23dac21c8305025e085673681e1814636e2097c001014a000c9da8eef1d7e074c2308f6b1eda133c06a8f7108720c140d2812f1ee6137c0f780c9059e1c72097c28b1255000e7b78f7103c23dbc77780dd042a3dcc18a8f6900aa3dc40528439060a0d4c1ae8db9025e3a6407181730e1a07bc3f585251eda131c001435d81ba000423c8493096e3db426384f90fce1f9489c87d52672001e003847686a73dbc77782151ee60c547b48f71014a10e418281a501c636e40df8ebf03a63fdc3a8872f06a6066a071c0dd060a00e474c87050e121c443a9808326d635bc24980e286a7069410a8f731ee23dbc18281bf1d7e074c7fb87530ab240fc7b542159ee23dbc0528215034a3bbc21c892b1b9e1d5a10ac2151ddd04be0a18305025e1d544d242159ede3dc42ef80a508723ecc0ec80dd060a1f9c3f4867722721d4c74c806907aa08546dc82ff1e6644b47ae43159ee23dbc18283531ee6177c2658eef2b82191438681a50fd60c5486643539dde0fc405283532d6239e21a9cf6f1ee2179c06e80a508720c14ae087090e1a1d4c3f5875d034a140418ac0010926129423c8db885cb45ac6db42d1863e26449f740a5814a0a767b48f710527114c04d427da3723afa052c27d1ed63dc4052849301fa3dbc77784c9089229ac3f391292272107c0039338814b09f47b5844902860c14000967f07ca3db4052893d1b721f2495a81bf0ea63bbc0d28ebf1256074c7b98ff70a263dba145d101127909f60a1827d2a1203dc9c78bec84fb050c02a83e3083237e40a1805507c610640f6827d256e57cc303862517d909f60a1805507c610641498ebf006a07b414e86070c5e3ddc7b8821905a2181c7998f7100020c5406180c705ca0ba414592751eb63d9c341835304fa2f2463a823915f90b467998493060a3d7479e912f11321c346dc87eb097246b47b7429d9ee20f8c00086031eea117414e89d716162c342b686c116210a7618a80c705d635a2149cf71028603d41f0814300aa0f8c20c807701ea0a4c01a81bf03da5b542aa855d0d064e7c3f68ad304f90a4e02a80f502e604ca0a1c30502863dbc7b896390526116414e817313f50a760a18f6f03c23dc2149cf7102863dbc22c8f7102863dbc1498f6b0a720c142ac8f730bbe15fc3fd97591ddd0a4e7b881431ede07847b881431ede110c29c83050afe1ff481f41e18bce3bba0cdd20b1cf1050e0a1928082bf00040c14143828600040af818389b6145a0afc15f0872050c0008d731ed63dc429c8f6d03063dcc26f851683070f74182868b1ddd057e28881438002050c7b584dd2abd050e9408f7101fb0c1425c84b31b7202947b640dfa4163afa052c44901470f7426794971d31021625287168007126427c40018162000c0528db901c23d740008f731dde02147b785ab01be3d6c05182b91e7a26f46e7870c81bf01c4065c2d10865028e0528db901c23d740008f731dde07640428f6f0bc6132c051868f0d22032c0598231052618041b18ebf1ece01bc1da8e66800705440af4001814602147b780011ed2037cae087030e121c343e1872b0ea61fac21d8f6b0ab23dc473c800324163d9c75f81e102023bbc2f3901d134e06947cf8f6c81bf0544051886101fa498a000c0851ede000405384cd0992131c7bb8f6b1eda18bc2ac8f711cf2218477780851ede179c06f87030e121cac3a9885924164074074849f1d7d037e2d58e99137a36e407089d680033dc400081651ddd000600080a30b5602147b78eef0bce037c73c80fd0ab242fc7b58055207e1d4c3fe857f0a72050c0e98ebf06ca434a0a1d21f1fed037e0428f6f1dde000c39a87eb1cfd000e77781d5014616ac0428f6f0196216490580031d7e4d5c1d980de80033bbc7b381d7000236e403680a30b5602147b780cb00723dc42f3816501be4ce438187090e5620743a982df071235bc80e93911d7e069473c8369253d00062d580851ede032c0708f5d1dde0ed40eb8f7101be00040cd40df8bce05948e19338814702147b780a301be13240a18f6a81bf3dc47778165010a3dbc2f38f4b03063da477780a3010a3dbc0568003007600f47148f3301be3ddc14e8f6b0ebe39e42ad855313750a760c18f69014a36e477780e11ee2028c2d580cb0ab218bc73c89d703aa0d7206fc003000e00047b880a51b723bbc0b280851ede179c0708f5d014616ac16b80df10de1f9c73c91290ab2107c7b5419b94da0a720c1cf71014a36e47778165010a3dbc2f380e11eba16ac4d187090e1a1d4c3f58657014e08541d983b52bca3d9a0b3c4c71ed9029677780391ee2028c2d580851ede179c99c81650e0a) (q (ReplayFast.packedGroup 6 0x38a401d8305009a018438187090e56202c3fe89591cf2020c9ad8f688107176482185850b6e01ec0018e2900760c14000841b1ace3dd42308f6b12de24b42e18f7703ca47f47b3404d8002021420d8d6713ae36dc23082bf1ed636e4041804d1d7d02162ec8f71000638a401d83051ed2114c29e968c80af000c714803b060a136c26e8f6d26f23daa008c30500220214097885d052a034c02b81351eba0a648c38f5a826b0004b3a40d3852a01f40008135270e2b4a042cf711ede000c7148041060a3db424c845902bd00467b78f69002211347b840119ede3da418280031c523dc47ff87130e52034c29e92210022021209acf33060a3d7479e95e6815300040018135096e0b640a08f6f1ee24ad49d1830502863dcc2ef84cb02ce413405485670caa0d7c8c480a1001a052450e41679ee6000c71483050b0a229481781e3252639e20a1c001096e4e8c1f292b5000617cc1e24141826a12dc26d904308ce181c28b89af138504d6980931a825f10e400085051ace3dba074d7030345038e1f98e78817b000c71481a7017a3dc206fc0010f8a136c0018e290e7a47e406f8f5d0e0e0ba442d40df800638a407681d30e7a061c2c280010f8a037c7bb830501b6083c7b890431ed2000c71480ed060a029c91085e10e4a3dcc3e18559025e3daa06fc30505d60bdc7ae80a51ecd02f60018e2903a61cfc7b780a701aa24ac3158f731ed215648218f6b0b0a112439340a783a6000c71480ed1cf203546ef862b0e7a3da40c385852085029606d91da81071764777806d09aa000c71483050002076406781b1244a083c16787510f8a1cbc0f383611cf101360018e290bb206b47b880031c5203b426a830503be16148218f6912ae567c91040458926126420c80511b7100fe0018e29060a07bc0f58e791dde3afc0d3875c800f57048d389a68007001c02280031cf24a0407982b68007001c7b48f7108a63dc409c80071ed2011400185d9060a3bbc0b980390e121ff42bf8539026100e601f9338800f001c7b58f71089200e47b780451cda36e402a83051d321c0c384872b0ffa013429c813501e603d406f8e78809b3dc400185d9060a15fa01cc0071ed63dc402283050002110c02687e7227200e47b680831d3236e2041c4b708f101360038f6b1ee23b9c77740399ee2110c9e14007810601140038f6f2a12151caa2846109ba000428a4007800e36e401c80831ee2000c2ec8305009a124c24c8f6d209a3d2c26585c91ee501361828f7108b23a6438687eb0e121d4c06680450006176427c84cb098e3dcc7b68f9f009a3afa003cf71008a0c1400084791cda12dc2498f6f1eda131c06c8459014a1f9c3f291390faa001c0314083860a03a407980f51cf23afc0ed80831b72050439a87eb014b01147368f6f000211e47b880030bb2036422c806680d312dc7b684c7060a10e42318f7501b2019c3f387e32272207403482cf05ca56ba041c0f31cf203d475f81db01d2000c2ec830502821cbc3a8804c808b020c7b480451b723bbc0df8ebf03a6000c0d285d9060a00fc06a820f0ea244e403184531ee1020e0228db91dde06fc75f81d3034a000c00080830972028c7b585d9060a035410787510ea644e40528f3307aa11247b840a59f5612e46fe82b9135e3d747ad896f1db1020e0228db91dde06fc75f81d30006176418281a51ede037410787570fd61d4489c850f137a0f547998067057e180c4eb4067892612dc0b384f8808b000c0d285d9008a3da477780671ede141406683051d32038c3848f730ea602f2033c0671d7e070477780451ed2000c7b88077019a06942ec83050002020c0518f6b08923a6438287090e221d4c107892b03ae3dcc7b384df0f8e1bb47ad8a7d1eb9028e2309384810700e406684930106412c38a8f730ea624aa033ceef0072033403e8003034a1764182800102ee35bc0e587510e9e1b4c89c87111d32020c21c8493172a17f2022c1831ee2011475f80030bb20c142298e990e121d4c026cd6f1ddd01160d2800303823bbc0268f6b087a01142528f6f0c8a412c7b94045808a0c140af404d9dde013473c8045034a000c2ec830500ce124c04187150ea6083c0ec81e080cf3bbc02281a500061764182806701061c3c38a87bb0ea6083c05381d91ee650fcb9f8f6c80cf12740518f6c809b000c1858045034a0c1403387c90e2a01340418f6b092612747b6904d0b0a028c75f81db04a1028e0d2943f1ee619147774067834a000c2ec83050ea61d74777404d87b210f402285d9060a253c20f893d1ede029c26b8f6d1eee3bbc86582951d3614347ae4003860a029421c800301463da40268067034a050c24984b51b7201140af4183819e3bba0afce99019a49aa0a1c00302be0132033c04d0006000403384b508f104be26b945a80cf36e403380f51d7e029421c83051d321c0c39580f30335019e001804d09b602940a18e8f087236e41828e990e0a1c440008f330a2e124c8bf8fbf052a2b4c7ae91a90e0d01367b8812f1b72050c0338183009a019c05180a508d63da40d28eef0c8a07862ac8f72830703ccb78412f814602947b48f6d07b610e418280cd093a5282026cf6d0006029421c830508ca3dac0f08f6d014a000c2328f6b099e028c7b4800100ce00fc039843900ea01340d281bf1dde3afc06a93390c8a) (ReplayFast.packedGroup 6 0x11ac204846d09be145c05689b70e42154c82f860680071aac00180071b524b5c297859b149203ec82f87c10c09001e217842b000d003e0a48346800f18142108b66800710a421586ab2a7a15642a8860729e6000c2eb80b702da57cc3f640038aa259bc355842f29e6181c2ab8559000611bc39095f302d9000e822860480033bbc1828001001e076401c8f6f002203742f18db9000e3da40208493256a0694107875100c6003c01c8f6f0bc603740088db9000e3da4000804109264ad40d28051013200fc03a85b7009a3db40018e2907c6011429c92db078a012473c803b02a501260d180fb0e961d8c4e882328083003c01c8f6f0bc603740268f6d09a2076403980031c520c14020912b0e36489488681a5034e3afc0318039000e3da47b780dd009a3db400784d103b201cc0018e29060a0f8c02494751cf101260008039002236e40038f6900a2025414a807501f651c494f803503320d441b3821922f63d6a020c039002236e40038f6900a200fc03a8001059e010473c805700c601847bb82d700923d72031c0391ede3dac03184431ee1018e0268f6d07ba44a401c866b1edd01861f192130c5e13ac35680c90aaa1a4c0a686070e9608ac19740578072003c7b785e301ba01347b687e720a501261678039002236e400082e305ba3d9c7ad82b507820c5a020c0031c52003c01c8f6f0bc603740268f6d09a213f4b7b87e6800f00e40078f6f0bc601347b68305000d00fe00780391ede178c06e804d1eda13440018e29087200fc7b4804907b6125427c87e70f7e24347b8403f80ae3dac21c8039002236e40078f6f0bc607640268f6d00e6000c71480011ee20104034803e80af10e401c80111b72003c7b785e301ba07640268f6d060a00041ee80571ed23dc433587c922521d4c3f380671fed015e0268f6d07ba003c01c8f6f0bc60374268849509f21f9c894866a807f069495a40399ee201347b68073007e3da400784d103b200e404f803f053a000c714803f1ed2012400783050872018c38487fd1ee217849ac403f801e07640018e29060a00fc02b8e7907e61cbc83287510e120204167809f041a0ecc03081448103003c02b8e79000638a4075804d1eda13440ec8073060a03548754057807e020475f807703ce3dc406a804d1eda003c26881d900e60c1400085e100ae03f43ff408181aa000c714803f009a3db400784d103b201cc1828589071e24d4881873923ca1d34167820d0766018617f92791eb9010601d93392276407201fc0031c5206940d88e6d1b71003e0268f6d000638a47b98f71001e133c2698f6b1eee0f5c01d93390e061cac2ac80e2801f3dc40208f77038e01047bb800f1ece075c7b88f73009a3db403980031c52000401d80d526720204382870905aa0b7c38887531eba042c030803f03d636e42f38ebf056a3dbc0d3862b1f563da2030c1d7000638a418281b100223f94052820d052a3d741d98e9a8083003c7b381d71ee201347b68073000638a417180611b7201040678081000638a40308db9019e003c7b382e303ae3dc47b9804d1eda01cc224912b1ed6377c09b406180c23da47b88083000211642248f6f1ed612e40514083801e3d9c17181d71ee201347b68073000638a401d80d50103435499c4067834a019c95a4061801e3d9c17181d71ee201347b680730073114c06a90d50071003e7b88f73009a3db40018e29000207c403084df0df23d6c0078f69009214f41ed817508a6035401c870522721ef41fb849d1b7201d43778f770aea074c0ea8ebf1cf203ec931400f9ee607c4000806109be1be47ad8f71009a3db403980031c520c1406a800f0892071c7b58f770ab20b74b098e78801f03540018e2900763dcc0f8800100c2137c37c8f5b1ee24ce43828711001e36e40d8808114fa0a547ae82e92519003e38290df0e061dbc89c80d5000638a401d81f10002137c37c8f5b07060c1403a8fab1cda1bbc2f886ed052a06947bb82cf1eba474c2ba827f268a003c0e9811a80c33dc40018e29060a3dbc2f3803b1e9500460018e2903620042026c0bd00c236e402684b71ed2124c25a8f6f000638a47b8853d0092113418295c10e0a1ef41fd404d800638a40268f6909ca006c75f8f710106007c248858508a61c9c7774083809a3da40308db90002025c0d28eef000638a47b8801b1d7e03b418292210e52074c3168f6f010607bc053404d80c202a46dc401b80c236e403d8001009a3dcc272859703d6032404281a51f3e067c00d8101012a4b1c3779420810b02147b78f7100c236e40268f7309ca165ca288f69000638a429e8049019a39e477785e714fd03360268f73000603ec85f404d88e202147b780d90099021600080611b72021405ecf7308e23bbc06a804c810b12d42cb81eb0be6242c018801f03861e7404c92cf2096452a030cf71000638a403e80411dde033c0d8806100223dcc0428ebf0b2e410c7b4853d017a39e40a985d91b6502f62cb80e91235021677780611ee6000c71481b100223dc407681d3014e07bc04187290e6202f47b4874f20861cec30a40838ea2037a030c471019a01367b88f6d000638a401d8305009a5db47b7404d9ee2000426d804d0a2e000c714803b060a124c25a84b31b723da4229815f03623bba026cf71009a142425982931ed101362ec8f710006))))) (q (q (q (ReplayFast.packedGroup 6 0x50e372942915f647c44c48c1b14660214aa08b248283562457541378d8a2ce209ac5af05420a8caa6412f94662cdc56e8111026a04bc592413594662b744478b36825f28cc57582f5017e15f408dc0cf07bd044e001809a82170df40a8830b295e0d32084c0fd164a04247c78a8f10cd03f607e820916620ecc0a88add068e25947ab8b36821316dc07e820916621a942fc93010dc2041c56e8b37063e05949fb40fd82122cc407e810b164a2bec74088170b762caa084c38d02122c949808add020e515a084c109165605442d2810d166e543c56e410d87664dca085c5d901fa2c9474085b70b762cac7848e71146605dca0985af0f621d1443a953a8213172407d8a332a6a2b7207ec38d0d4a14e4598816b041215bc99985b70b762cac29780fb1466044ca0987b10f6e1d1440d8a9a81f74b6496b827115f503d63509515071a08d445d86fa81db05ac2138d1681d31fb498340e380c2068206fc14711a6180c8c4942281bb141c59c40d992a2251a06acd43070e3352069ca750379033e20588b88007193400140cd83825a6a065c52907cd02f60298e82815358cc30340a7987e2c8c5ef955316f102967e484491f89028e351947c813f16d432e8828812f43248c38eda810b06040fc4083874a22b2040cfb91f123a7479288531fdd01d62d9810c80d30ddc1668a4701220a1401a4067854e0cda031c4a90be5012e5d0824f15b90106357804b0019006e0208bfb1766006c1cb8ba080372e845fd8067008201a434e8bb300362f840248be90a3e1a5403a8571013601344da847100c626245e180810d6618ec45c80d120863b3c2fb4081908a210c3d08827205211ca03ad2e52b4a211433087a1120901a65fd8041176601a4329866100ea22e467a407597f62b740208bb300362f841f880750ae2026c5d0871f23de2fda03ac04900360c6c972406988e22fec0208bb30092019c03191f1015e2f0c0f6827906fe003482682b90ca201a485088450f42072c0bb930a80d318ec31a893880c72fec0208bb300922fa400d8be114a2060495e88090f4e3eda020c049121201040e883cf259e19845fd808b095a0fb4a27904d0d1e22e494e85b70abd0106020837900362f8448480630ae2026c026893f219205548c3861f044e196432a89cd2445019e0248be900362f845f88a39008a4b92020c01b17c2018c2b8809b0082013699e800c80832fec34e804d1786006c5f080630ae2026c0208a5100922fa42d286c7121208d4033882f02c61024a40833b256e013c04a8bd30d61019e04d8b4100362f840248be90b4a1b1c34a89070c7622e40688ba107e22f540b1838d21fa0bb41578e210196217a031c0490036018c45c95e907e24bac0b0406396821abc35b884f0f7201345e18bfb00c60e0c5e58adc80c72f0c1a48fc9071a2e82026c6f10083006c5f0804917d22fc451c8041008a2fea024c01b0092019c1bd904914722424026800d00c22ecc5fd80630b6e43c45d04063809a00340338bfb0d3a006c024837b209228e435a88450fde2f845ea85b100c614fc3448bf126c2213440d88430f2e1f743d0890900c22ecc120824315ba1de4528806909e6026c5d0871f13de2fda034caa50362069c0fa831080c7006c5f0804d17aa2fec0068067121201845d98add07e20fd4302809b0c92018a033c01b17c201345ea85b117f601240b191650036200451c404997f61b1400d8be1009a2f542d88695120e2f0c024816316822aac8b2882b10aa20b445c857114721f7c81487b117420fc494a94132bb23e3c23882fd086612aa024cbfb009a00344848061176601245e1801b0b6e3fa42e48a3880932424026800d00c22ecc120824308f62b745fd801b17c201242b8809b2a06018e5fb91ef17410126026800d048601245fd406183a20904121906f091e00d202bc3f11171013697e8487028e24243ad845b082a100c2978bf50eea1ab42ed8693273e22c2022c51f04e5006e00d96390135006e00d8bf12a822f5402b8577009a003402286b7109a206c1a585b714a22b7428d81ff139e090c120890900c22fa414080310fb1018600d8bf12a822f542bb84f311222fea022c0570089013602680579172102cab5404d97421a84aa0800d00362fc4359884320522fec0228241004e090c5d983971e0a59dc2db877917d1011600d954117aa2fc42d68bfb02c62aaa00dc01b2a822424006928126021ab420285c48037550400d86e5250259342fa83190f9d006e5fb95410d5e24240228529264e4c3cb2b8cd301ea00342028035044e2b741a492951742093c00d404597ee1a7c02295410d2a242400692812c7210145e6857d0c7a273c35987d9108e090412a404597f601145f49541001a54644008049974224245e182bb071a198443186552c3e16dc13c8229006a3a24a728bb2808b55040068bfb0b0a1a5448492e5108e011412a8241072a4a02022cbfb25ca211c2c295410d2a01148f88254808b29445fd92e5108e550400685850d2a24245e182550482090c44a89cf03fa53245d04041a0462e8201fce2504ce38ca01dc69904b500e6180838d28f900469d68b50801f0f4c19a400799563c1a001d05d0d821aac3718003000e003c91640078006001c2dc846b276a1c82003c00308da2734a9e846b0812239c27086ab000e509c2978108800f) (q (ReplayFast.packedGroup 6 0x180c35f834513ce00549f9891104860b241e8879f21fd01f64d0809b041e262a02ac6ab0dc61afc1a286930a66053c8a180c301060f4483c8b0080631aac36f86bf068a00c41cf8131086e589c2938a0080631aac35f805529960d143718031029e031421b81f707d500c601892b7086e4704011405593421afc1a286df03c2262c02a86e30d5650a403e420f9812114c705407d8a9e4c84107807d07d64a0c5b084bd13b1083e4e789eb22aa1e4c3a483eb086e589c2628da902d606ec0c08a11049e277202ac6e30d561af435f834524ea0f8c05d84e900aa180c011820987924cba02ac57b00aa2a020f0c6ab0dbe1afc1a281e10412411410795f30941083e7188e2f041b116404d42098d7e0d1435581ff1c6238b40fcc4490135078636f86bf068a07e40f0809a83ff075c09841f981362b6c941839f1c56114c71841f7a352020a0fac6e32b2105363f0814c83cb4b3c60641e19582114c2248f7e8047008c13782691c31077e1808b8483b71dac80f41d78a4e21ea0e9c31f2b620e34a3f8265106d071e32a8b0117a61ba20e1c6271dd106f65cb8785142a19520dbc31f23024fba066c6e10daa4c3c29480cd114504fe0f6813e83631a840d7d089108e53f445e86b2835b14c45b5419f8af215cc68b41439e7a04220a0c5dd143504de11a897c821304bc0938f5101f72bac0308acf023a28cc07d8add02122cc44dc8131110e01fcaa08b1880c3049c08e8a3302122cc403081ff13723d44097cb3715d6046e56e8109166203ec0838883164a02fc80785770235018656e80fb020e04dc0938add023a03ec08381091662018459281430261018608e80fb024e01840cf8141025226e4a65812e833f003459b94cb024d018607d8107023a28cc0848b310b5e1e4c3a481b702ee06f440d805302822c6403084a70bda16dc7388b2b0b762ce2030cb19046a422456e811d1466042459885af0d32235c1298a5b1656018457d4141ad82117a093cb3902122cc456e80fb020e04745198b052a162baa08ecb390d8a042408e81af01f6041c56e812718360502093c00f004e2bea007caeb023a04240d780fb020e2b7419086c9001e2c1484d8c1b22aa1e2c89a902104f202ba007cadd021203ec0838b3115d6003c0938b250287220c7a88b36801f26e456e835101f6041c0848b31001e1e544278f590dbe2cda08ec0fb020e2b740848b31023a2bec57581431372003c3ca884f1eb22cdc1108b0506fa04245988add01f6041c4dc8221265e2c120a1c10916622b7407d8107023a049c5928883166e05ac5758afb0d92003c3c5878d226a1ec47a88b05070a20cc8109589076e0a6c567411d81f6041c56e8109166204745828b3915d64fbc1c6878b20523e3cb3b85b7110904760848379265e2cdc59c814308ea0474972414382120de49978b3701f62cc409389b90fa60476422878d01f6041c09b8adc81f74c0456e810916622c9407d8b3708ea35ec5198143160a2bac81194a7108a213c11a87a10f72003499d811d15d62b740848b311af628cc3258b2b0c120fc46c8414395d62c9408480fb166e11d435086b5108a200c3f787a115ba2cc46bd8a3306fa2ce41c981c9165605dc0ca883f15f503ee00180fa826f4fbc575411d95f617ac567410b86ae4fba07dcadd02163d445828b2502122cc459c80fb1466081408b94eb15d503ee59c810b1ea22c140848b31164a026c2b5816b023a03ec59585bb1d022baa07dcf51160a2bac74085b701f5047659c810916623d445828add0d56026c46a81fb04162bac1c6811d165614bca3c8afb07521e0433d85b70b363c4c6d485111d2e04e44198ddd1be60a84567411d871a1a9418f86990b76302c40f95b128fe20dc27882a31f35042e0848b311372042c10481ff160a1b7c519410b813626e45928add022a042408e8b30821303f40d681371656042c5828aeb166e28cc46a8add1672050c0cf8107021106b659c810b160a2bac09b8b2b0d4a0e3437080fd1466235456e819f164a4c042fc81070e01067e34c86a5071a1b1428f843f12e2045c3c5878d29d60b4481482250f6207dc10090a329520edc2e0861728bd038e9da80e280731a9401c419b8c462f6a0cccee9058d061e205896a823f0de408f418386f2197a0a6c5b5029905be2d2927e82cf12fc3254161ace2140a0afc01b17f1002e338800a80871ab4021403d807a2ab20a9d3bd17c501762d9805c829b1974258413795ba2ce457580fd1466042c582814d164a25c408b8136829b2ce4575810b160a4c3c08393ef026f050c3c58b3720521b841734109a6022c9207ec109164a04dc4dc810b160a2ce407e8aea826f053409b8f57166e2ce40858b0515ba2bac0a1810702de04e46f982350099050e575831f27de02fc3c590290f2e050ca54414d826e3d5c59b8109164a2ce40858b05013615c40b98aeb02720e34a698adc8213042c5828b39214e26e40848aea826f2ce409b8adc828718ec330907f048e184caf68b34826f042c5828aeb021226e41c6831f0692592c2db8f8f132e219c09c878d27de041c0b6410b826e042c85381428217042c09b4143964a053456e413794662b740a18137029a2c949808801020e2cac2d481408217042c4dc414d828604dc3728989285228cc6588afa828b0fd404d4143a3e2306c0a192fd1655) (ReplayFast.packedGroup 6 0x3d3429d400f931a04ac07e895300b6003c4c188e912422fc41c6831f16c6233a007c05b12a6003c08288e5123e2404046831f16c6232a082c92713260e3403780731f7a4574b3b408d923e0e344bd4079822a27f2007c00f00b6059c4a9806b011a05ac4bf807911d902360ca8bdd06f214a40c1854d114a055a03cc0791326241c4b486c50d321974415407980e601b43ef8993124e241c4b4838d0d4a1a6432e86dd095e3882007c05b11da24ec03c899312a601bc03883590f421ec4b22800e80f301e4046838d072e24c2046c915070e244a03cc05b11de25040378071121e3df446d405b86fe0234039806d00b6009c0388dc72cc604946ed405b82fe009c082805b018e031427383ad00f212040c8405b80b6009c1d4806d011a01c401381251b89016e3558027020a194402d92e300f24d4c6ec869280f305fc0138105011a01bc039806d1b3e36846c986d700f2062202dc17f004e1944046837f00de01b40c9966300b6367c6d081cd1b261b5c083818e80b70dfc6c3835f011a01ac0c581cf006a014c02d4193820a0fb4826942702ff041404686ab032603140f581ef0a7620d40bf4193820a009c046895d0d5614ec9a985950d250416046837f020a06540e5418f9282053e0a7890e820b07b40824125824a254a082c08d06fe01bc036807112a604146c79663024a364a082c953011a01cc0368071031e04146e392e31bb604964c98387127504166d992a1174a14bc046819300f201ac0828125050e0cbc464412586fe0b2c9b481ce820b166c247837f039e04943bc8105050e0d7c82782cb0d521fb20c4c94112f625cc95e88090f4e024e78d890e811b0234037807312fe254c4c989751f7a16ec403886b03110236046899312a601bc038860b12764c2c3d3886d25ae16dc7828926811b0234049819512a624ec4c9806f00e24c2c3d3886d254216dc0c4cf8f124d024e049897f00de01cc0388953132624ec4ba83312615054e0378071226a054c4a5897b261624da0a9d135212201bc03980711f7a1644973894081270744046c1531b66023404981890ef2123411588c8831336cc04981891b6606460d1904d0d563a542b48675018a37620c4c09303720234035819114b200d20a9c06b011a024c05786090c0e0a1c1f2864d0ec6106207ed2390256241ca5783792c9616dc037807101fa238c47088ef11be1a94b0640fd80de01c407e893112262504ac988c481fb4d2c11c80fc829f4be478d412b80462632091c65d1715023e25d84c3011e053a073c0152c72001c94093011cf6550420280e720de03dc9c78bbf047a2d9a073d3b513a2301c01a40a58a82026a04ed09b02bd00962b38b550ac5001e293854b01ce0274b1c90a7004a01e400a85270a921b540918007115e1ab405295ff0b8a086a073c09d2c72429c0128079002a149c2a486d5000e22bc1ca82411831029600a85270d5a5b840fb832e800f1b9cb2b8007014a0874073805f133d02961d4834f020e3f2405281651e0d029604d89cf13d61174a4780bf13c5001e1d4834f1956001c7e4809b139e27d44f580a508ba17945f68bbd1f95001e1d48cab1f920594003409d8a4e15240918015004a1534853809d025622bc0cf412b8a4e240a04ec0150042067c1f195eb0d1e25e4922932880f34a0485393010a4e1aac43d83e3024607d49f587ed2d4a0502012d0a70a4e01dcabb93010256048c0df80250d564a042b283e3006a1fb40cc4025a14e00941a6809c804b4c0409180770256429cabb9281098a00941448287065e00d403c81532b862d9a012d0a72aee4c0426291f100ee04ac00a81bf2c72149c16486590caa58d43968561142a00942e88188813b4c0409180770256005436a81bf214e55dc29386e703fe0b2432c889f0caa0c346d9809d0d5a417c02141ff802a1b543739301024601dc095914705120a1c1e6832f006a0ac4ae18c1883ef417c62141f5802a1b520aece8b02ba3f720f0c34d1fc104168c782cc800f0ea40034029805600a408241b980660a1c09d419f806a1d2ca684199a73e227a0c4c5c90eb101e60a7865900f200d4209839f080254420a7c07b050504ee32a833d0cb1041601a93b3025902ce54689aa812b1b4484d879506420ce457e823916b5020e199815e80fb1ab44e9405587460db2025d6a31de20b12011c10903ea0414011403f80962fda011c6df00461afc1a28107260206e2018c6a70685008e35586df0d7e0d1401182631f42097c6998ee904c23bc400e802f006615ec15e80b30186031c0a784370aca159c28e852f0b6e00c40cc8189134200fa027cb3d167e0e5c5a2403f939e27ac4cd8211137d00c604a80150589008e36f81e1006200fc011804f0d7e0d1435581ff0dc61af4301932f06f604ec5b2809a80471afc1a286ab03fe008c10486be807f1afc1a286ab03fe015403e820f061e020caf581f70a5e149c06290ed007e160ca388b92807f262c4d081ef007e17dc54996a7033e3972107c6bf068a1aac0ff805500fa46a404181f7abd6053c29790271342160c4c5407d8d7e4ed41a286ab03fe279c37186bd0c06020caf589d10a5e46a40a7902700f9020e299925680ab1afc1a286ab03fe008c04185670abe1a4402a40838d7e1b8c35586bd068a07fc3018083256e57ac9318f4d00f9020e37186ab0d7a))) (q (ReplayFast.packedGroup 6 0x422007c16b063e0e34055812b140a003c3cc87b110ce589483f83b707723e3c16985bd0bc206fc07880eb2639003e1c686c50d3201840d2878d0f4220b4a7e93ef001e08d40878047076e0bec15189bf06fe0b14a77828913d5011e10581fb063e1ecc3d787b70f3640a440d962520fe52a47c78a0726460b840dc400fa7de043ca7e8047046a0e34352831f01de3a0415983b90b7e088c3d9879b2c4a003c2908d7f0bfe5a94508412b93fa045468740ab871a345c50794b5022a1e2c3c682d120521ec4a548f8f076e0ee417081d909b2036c0554079969a2dd44df80791701049e11c83010d320aac82040ef81de34bc6628127189204ac0bf8d3101ea2fa2095cd2f0d4203bc662806103da009c0068be9192608d418f81b10b260e1467e87a324820a0469840ef97d2018469780ef009a08d44c48d2702a63122077c0ef170601846978be90136047411c8643025503be697806103da00341218241046a34c44bb8be9004e26246498d2712ce1ddc31d80ee829f428442287a1049903be2b689c91a1d025e32c813b07ca122c00f80970c110186030814f02fe33146988be918922e0c50c810880c303bc14580610dc234ba030d2d5029e331403080ef1a5d0186ac88d3117d231245588c930a8a018469686a5070a056c12782d1034e0aca077c14f198a03bc5f48d31189227b407a40efa76a2fa410f8d310d8a577434a82951a1e0a146248ab12ac2045c04580ef1925087e5f48ab1043e0a0cb38852c8507087c14b800d048609044bb88951425087eaa0800d046a0a0c62489c5043e34c214bcab117d234c40a78cc52a6a3122145cd271a623124558814f198a2fa4a858107022e4c04687414f804634bc5f480231aea34c4362869d029e0a160068235189222cc0d793ad10520a0c08486430c7e026c38f8d2c829f2fa46248ab1029e22e445d8411081208d4687809b0ae2529a0a7c31f026e053c687428385822e0a0d1c6690f5a068a140c2790caa1984a41866717a109fe408865484fb4ed41bb802700b509d69da80fc84e733945f84137826e4eb2138c9d517f907fe35780410c9e07fa137c6af06664eb43ca8c251ea9099e195863684c301dc1bc800d0c1206f4201829106ce1dca0fac57103e9097611a825ba2a230a419c42578116012212ad4a7184e36b2129ca53292629ea128c6b7048f21143c68082847b01d44468ab084672dec51e822d8ae201d2112d01124561812041c6af0105088631d80d111b9020e041801a843b1abc43c41db8602076c116421b8cca06fa10cd0c90c0d085693e8a66840f41bc1448659040e4c620e6d4a91f1e13641c6831f0f721e5437f83b7077253f483f80db03b20732108c3790c3d083e3b286328413101430440e3acd2038c30241ff8152461a0fbcc11001907d62bb8d16801f003c91b403d801e00f2055c00f015507ae0078eb6839b003c43b41bf801e21ba0dcc00f21d5068e00787228343003c8f2419f801e1c6a0ccc00f2255064e0078308832316a489a909104ad012e774804a831f0974131822f1bd5062e9879327107203dc3b4418989fe335a0c1c4850eb505fe4f68cc482a7054c687856d294d054e06793ac829f045c16d412ba75a312208dc117036d04161bc94ae81fb005402d40e38b8a181a066c0cd04d209d47c840cd98963f02049c64f0c0611a2041c545010502363528e5e80e31a5c924406f97ae294c03f8b4280db16f4331929c80d7068411a83390666041c18e81610093038c256400f801e01ac08481b3130e0124af486b30c8622e404d840907fe04ecb5189cc80a329e48f489cc8093003c03581090092249c35086b3001e01bc0388643117622e404d82350812033c9a5818312d225b4476865d0b6201444c9406b908a1e343a2800f120e249c03588ed2aa6046a035c00f00de01b4a7e8235001a07b497f88b71d6225b202dc2890116071a028c00f0d8a1a5403680710559003e0958953001e0144476400f801e04ac093400f801e08e4483400f860204144c6800f00de01b403882a90ef61dfc844874925820234758806b0672248448e810701fa4c3c02d408d860201b403882a90efa1ed4479822d121d01ce11c810880d70c7c0368071060208e414b405180a225fc00a817e80a304142d7812b01262634007806b00de01cc036808d12f6256c48792c1040a1d1c3a18749086a422484881530f6e147428f858f06ee25cc2db86ab2a86158c4979471110e4fbca7e83bd112e041c11a82fb0a9e052416683e300a2067a046c06f00e60234960874321223ef44ba8093819a243c493814f019a04ac4ad81890126260a0c4d2c10e8e42249f78971020e4c3c4b94093812603344a0837702ff52bc4c6414f801e033445f4093819a003c45f80cd01264c3c083814e81270334037806d12e6024c3d287491d62243a049c093019b04ac4a980cd00de01c408292c10e8644d4985817f0307038c49d417f80de01c4066810525821d0c89a930b0b9e24ea082c00f116d03364c6800f025601bc03681051156253437092d5126223dc78d87a50e923ac44a4930f019a041c4a285b50375041608281258b9e038a082c98d020a107464c410580de01c498587a50e92241c007806f00da22dc758896d261e249c08382c281fb1b844bf408d8256254a02dc5fd0a9e152c73690430bf2) (q (ReplayFast.packedGroup 6 0x44402486550c423a4a024c019013604243218571029e21143c686af069208d41149189026a20ec0244135864a020a088c60301360c4c1588a8506461962087c6af06920424028809b0c8602fc0238fe30c064e240bc962e821b09540b140bf82fa02fa028c051009903eeb1c801881eb065407440ef9172102406c40eb902a003a02bd13100ae19f2074c3790b8e41ea072c59b001d034e738800e8067347c1278b26803b101c20683fd00660072065c1fd0222034a040c08114ea5532040c6cf085a511c3a3874921121edc19c8135077901e608b919080eb2d0408b8b7a80d72794234809a80bf0e7406b819280b302fc11a9637009305d4016c09b01f6190c016821d0d5e02fc07d809b0c860d3401680590036017c02482350c0601ac9c48a85113a070cb17406b80ea26249d6899c80bf017c04d40598d5e057c00c809b01f602fc11a805f0c860162030d479001d01669d689da80931abc00c809b02be57a452680fb0d6a213c02f89f313c203bc50f402d949a006600c9300803b08a409d401981d602fc00e80190179007607380190136032c00e857d0aee273c09b89de803b026c05f802d0196007400c80eb046a1adc422884d0f1a206c02494a722a201ac60640498136273c1398bf10bde017c510402d803a006407580bf046a0d544f880bf046a1abc12a815e803b006407580bf0d5e1044302864f003a4abc33f8160803b002c208860f256e03a40874019aa8202fc940801d0a22180c04d801917da08fa00cc09b019602fc00c928100b200b49da823500921a6c12386b2809310142e2852729b6231c0b6402da76a180c20283750e9601248c3907b0276195415e80610b0a1b541df802d00f101669da801d0a2202fc9408603080a0064357809b047e2fb400f85270692016200fd0690c52138c329401d817e4a04301840500321abc00f93b5003a2254294832920be0d24834810c803f02fc9408603080a0064075809b076647c437287cf2bae1bc49809501047603fc9da8515112a0394869822b044e032c1e68a570426499c83481590892020200ed3b5027608a444a4019803a006400f841704f503ae8539541017e1abc04d800701d62624288813f0c0603d4114822b069a4b0c32a89a92642150c945413faa8203ac4c485110d5e026c4f4834d271103ae0039541017e1abc04d834f01d6144409f89e9271104fe288834f0136101430180f5045208ac9618655027622844d484e720d103d620b824481d7001caa080bf2502101420b8245017e180c357834f276a08a4113831301b2195409d89d71f4e198411b899f07560372074d67120d2149c07440bf827e003c30483f112fa22ec04d81471882054c45d897d013618241f8813f001e051c0a7884d1036210c814884510061e843c680f50d5e056c0fa8d1702be03ac05f415b801a07dc4be8609131232f4a548f8f0cc216dc32a865304f212cc25b85fb11b2591c369810703964fbc1308bac82a722ec4be809b0c120fc409f800f028e348a0a7d0a1078e1aca0a3c5710dfa2f9a09fc00d0c0e051c24380f503da059c5dc82310a5e52c462c878681eb026c45d897d0d5e057c0a995e90d66210c3cb884f0f7240a4422878d0c12003405f8391027e15c40fa8aa91a464bf4b5d814f1a3a056c65e94a901ea5894a0986630435056e3e795d720860c620a7cd230c1a053c0e68c8b0de232f209fc7ef0f1a25f430483f1276a003445d815b15522b1411e813f046605c6aa9810882b722ec18f878d12fa4ed400680751a46053c5928c8b2ab2022c5bd4153988208b45324125947e2952076cbf129fa03b4531411d97ca53f46224113801e223468b8ff9022658045bf823917c9044e4468d171ff22612087c09b069a2a12086d4b901350406a8f8dad294e2d4c32e8c3881e34b2490d86a1188a092c61c40efa01e0c7c3dc94c905760e3443193cd2bb2136416b81d901b64a9c0cc40eb8b7643c42d185bb2cee3fe4448931106960e741cd932309ee07ac0d087db220647e47de858d0a4611da06cc09b0197190c0844079a44605ea030c607276a1a34348859909064b0a016c0a9276a003c03c80cb2cc211ec01694b1028e036403080ea805b032c09293b501525984302802d20fa2e1c003818a81d7011c808402d805a00d2065c6d30c0e02a49da88d3019603acb348047256e03bc01a9187114e0a34af681e925161b9428889a9013503be30388d3256e032c30282170f821ab482f40eb81964c641fc86590b421ab43004079808e2732030c651251604042d040598d26417c3a5832f118e05c2023c19b0ec9003e007802301dd003e6628be900c2003c85380ef02263124698807902d603ac077838d063e003c0a88061034a10e4687856b023a2d8c5c181ed0ff233e4288844507ea01647f99507220e043c7c5804704d20eda075cd2700f303bc1d980612c9648e42db817f28fd003e698800f0bb2054c6248a13001e03c4698400f9892003c69880ef1a4e1b840d58848801f003c03c8d0e801f34c40078c4680f301e4086823915ca03bc3708a1301d634c2086c0ef0dc2284c08a8d31067206ac6244079821a01e20a9c00f189104ae18f838d0f1d043608680ee81d706aca5a4079942634c40758b4d170201e4078c87513f903ae69880611892001c0074059aaba16b402c40ab96c6) (ReplayFast.packedGroup 6 0x2ca07dc001075d03d60008d3e81e3000494d40ef80022a0a076c0010fa103a60008c1281bf00041cc40d9800204f2068c0011955033e000898e818f00042c040c18002335205fc00117ad029e0008d06813f000451a409780022b0a049c0011675020e0008b9080db000469c405f8002350a02cc0011a15015e0008ca2809b0004607404980022b1a023c001163501060008b42805b0004568401d80022b7a00dc0011a4100660008c5a802300045c6400d886211f41f74005a05e003a000c01b01f600b400280010032004400e81ed001a08d44b38c8a800b00040028942805b007400881ed001a08d400c8ca522a21e544278001003a00440f6800d0482001408481b50366036443f8d1e800314e4008801d03da003411a8019000a00041d98989003602fc00c801d00360014ab8801103da003411a8295021206d49e988450f1a454464f8ca519323034036824f2232011c16a805e80030424000863f000a007400881ed001a06d4422878d0059000600e8005002207b40068ee90d5e0d2400080af056200641d4810913fe2a2200ec6af000a007411081b5108a1e340208235003204240af91510a8a55645ac401d81f6004400e898902d60124002957100320424026805700b2005a02bc01915562ed4417404d800a34146a0812315550126008801d1312006400281090c7e237447d8a45019e23c464f8d1d1a6a19742d686c900ad00b611a8019010500763578005008208d418980190752308408483490002006c00e802d1f4609ac9d68048805b00640028a0b275a259c606401d86260ea406e8fa313fe093c62e401980220064026801d06f2009c07a802d004e03a44c483790812142419d924d231206f200ec019009a1abc00893b5014e003c04f801d012651240c184090ec2142c37383a3042219e448b4093814e006402686af0022009c9da8005012e0a4414790c9256e1c8412c865b0ca6230427084eb0125029e00c804d0022009c07a409f800a00440138ba3108a1fbc04f94bd0b0a1e3400c804d046a58e40028109014e18fca9f838a813f041c3578011004e4ed400c804d06f2432404f94490812073cadc87610a161b9c8c48864813f00442c28019009a009c1bc802d812e0a440aa401980220de400286af004e00b40ff864f1602195405482f70f09004600880190022026c002809f0d5e193c98c865307f2138422a401180224ed40c3809f000a00540e3827904ea006c060878b0f2a44d442781b511f228c446c90728183097400640bf91f241cc4788776813f02fc0268011276a101c04580d10c7608d400d8005013d02fe00286af0c9e042404d8643003600440028607124a08d413a809f836a21143c6825a80eb11c43ad401180360014ab8801101de01d447c4011800a55c4084801104721abc9d681b514ca317442280750f1a02fc0c2833880eb1b1408480110472001434a8075275a06bc521809f148901d60028a3114ca30dc61391608023001403a800d046a23ec0084075800a04243578041171628f405f8235036601d49fc40bf880e193c4924059984e47bc617405197160c04668404996a20c0460f40478c7e093c8af81b2808b0ddc18787830746065c1b7402da1920302002c1090d5e014404d80190c8601240fa8005069201640af400580a2006402380050152089430283f100920424028809b0c8600640fa86b7108640a442287ef017e09fc330802d01be044a016c0510092042404d8643003207d435b88450f1a02fc11a93b500890016024810900a2026c321801903ea1adc422878d017e08d49da8005005a01160458082805b02fc00280490212014404d8643003207d435b88450f1a08d40168621259e020a016c04900a2144405f860300d5001605f860300920424028809b0c8600640fa86b7108a200c0b5802d018e002c06f800f000a19e48c382450caa1964115828d0c4211c462c851d0b1616442db817727761bd474b814b03e60efc55b4005817e08d4028809b0032012406380df001e011444d800b256e180c084864303ea1adc42288030f1a011c080918901da1884329847101e205dc4fb8c0904d211442c381191b4e069c00240f182d64af42c78d170b760472076c09b16ba067405880f0808b042432181f50d6e21143c6810d01da011455440ed83ea1adc422878d01d904360928a688203014400c80bf1136031c06f800b256e180c02481090136190c11a86550cc2188407880b1033a04045ae809b003207d4128837506de0dc41c1831d075609bc52a41018fee01aa078c51900d5031e05f86030092014406386550c420402063c0bf045220ec8c480c70092014428892b70c06026c00c81f502d608d4b32852f29b60cbc1b480f1181211442c340f1821a459407841018a2201aa078c10114a9031e05f823500a20064024809b03ea05ac08681090c86003c36380f080930124372906b017e011c0288049021e180c95b90c9022208a48c480c7001613043788651065e18e41ad87ce818f02fc11486e5026a194c3789381018e17e42e48490826b1bc41784111817e432402486550cb2257c339811110021242088c6e5276a41241d38c3a821f1b9400c8605015247c410c92c3083212cc2fe40498212014404d8643008e1abc1a4810f0092275c0bc84591fc10126028809b021e1abc1a480bf0c06)))) (q (q (ReplayFast.packedGroup 6 0x149c29c868f1382128c274802b0bb2575c8f881530ba213bc3f8851515660074735944b015a2ba4212874b018e0ec43fd81dd157100ae027802900b204344e084a309d258e49408405024204a403e81070a2203b4000c02b006a1d2c11880df00ee0fc408c941101d2047404a8857000202fc0a6804080b358e403e80290a4e054403f8e7b025a0d3407b94db01ea193c02c407fac7200a4027808f00525a3a03ec04f2c7200a485392ff001201f44c4851101da01fa03ec02900fa0432047c51101da057203fc10d069a057203ec3a9069e03447064059835e0682027c029009e002402780f300b204a49408405276a28bc01a4077802a2f1a02cc0f3123204b2027d2ff005201dc02780f300fa1ab43699639005201fc85381c1241a498c0eb86eb01a6125c02c407f809e246403e93b501e6082401a85270d5a431430483f1002a041cb1c8029253e527c1c0807f2bae13bc5598f3d003901fe07481b101da046403f80011da206a4785407d80523062027c0290a4e013c03dd4db183100de0799577241a04b4058803680ef05a41a6404f8a4e4a042088417276a03cc20280350d1e01dc90690a70f9600a447f822f009e1bdc1d480d1189e0422027c029250210440d893b5082e10140798077241a429ca4f963901da047447f8035045e0fc4083807b21a603a408c80df003a313c04a8073009d01ee014928108224ed420b840501e601dc01a82310caa19b460c40778d1e02c40f3814b1cea00de0039424805b1b140168d4e805701dc03d808e805300a40158140805300ac35595910c8e01f43699301286a181430380290b8900ae35580230056564432386d32602038c3038aa727b500ae29390a52a82177435592812602334c20281212cda49948ff86c10da6180c0498023016a4a042028527214a4c0466986ab0bba59b4932814b23fe1b4c36086930132260430195410626527c01b8f3d0055026698081210fb20cbc05c8214805700acaa48157133e4e9a01bc023062602d404c8036816b4a042028527214a1aac03b87d92a924a7c07f8562806f4c040909281080a149c66990a50bba1aac011818301a6260403d8769264216dc3f695490aca0ea401b926511fa288c5108a27144a1e0451b40998a4e4a0420286ab013255249da87d881334a0420285272a8217743558b6b0bd243bc2af409395461f2c01a408f816e1eaa046c1070012023c049847100ae03a41e2865302ee198402f808d0031023e004805700de03040838809011e1e9c07483c502ee017cb2080ae8127147c0b785910b6e05dc33781c8811f1a5c81c80898d8a017a03fc0ed0a223752035c1090022040407486990032554c3ca873700bd010eac480188017025c042801a8013057c0358989001205dc021801b0016003402f812f003201b4aa993631af901ce00c81090076057a035c0c102be003402f8019071a0c7c5b1812e8087057c02180730019010e00680432a8203ba021c00b2a82010c2d380a68087002c3639301020e26cc0af4021806a0a4432a865909ce1862006c0270021002e0a780208013009c1bc8267276a002405a804303921844a12806b06da002c3b884030019002e005918d00fe0c642b3406b80161a44347807f0632157a021c0b5004e0de424094248013009c1bc8021276a072c30880431d2e0024044861907d20f94035400986f2099c004809900aa0cb4047404386f24ed430880210086061c1d281ef04220494460404386f24ed40e4861104ce010c07c865906c61a4c35688c080870de49da81cb0392184404980e10162099c1b683cd065a23fc02188c08127009c9da81b50192026402a83a3065a1d2c46080d72c0e04ca010c11f00f602b405b80b90176008404989890f51047e1bc86d5023e06d61bc828f2d660dba08fc14706f2099c0e486110ee600d400280f3023e07c408681c505f1051e0a38163030506ce0c5801a830b003c04fc15502b21ea202cc51101da01647ed4093829e0612041c0c10bca057a024c0e90232012203fc0c5016a02ec3eb406f90ea262401180fa80b33f7c2c48ed0809326cc037401d81261b1400e4047a0760d3a016c059009201fc041401d808e00b400e96e5013d06c62058ab4835f063c084419583424ed4361810d035e06547ea84dd07c641a4980852705f203cc3f68606835f06340d0c6c3021a2e9c7f1419d9ba607e4574402f82f62ee40c180e5005e5aa20cdc177001d026e220809a8333111c04d419788a2026a0cac44b0135064e22b809a831f190404d418d88ba026a0c5c56b0135061e2c285d6801f167400741858b3e003a0c1c5a1001d05fe23f800e82f7121c0074167832e003a0b1c48f001d0586244800e82b7173400741598ba6003a0aac5d5001d054e2e4800e829f065400741478a6a003a09fc537001d04f6297800e82770bcc0c7405586ea015200fc01f16d504de9da8256826b1a9c84b41258d5a0f0a06bc52b213100f606b803c81174ed404541238d9230b2022c37b051223341e7818d008a0f2c5e3411d8d3201bc6a641198232025c2da80a68233046400785a9012d046697e806d0b5e025a026c321063e0132089c4f3013504469da8206821f1e843c6915110fa4902040c20501010006000825280df0004037410d8002287204ac0010129035600080d48203000441840b38002) (q (ReplayFast.packedGroup 6 0x34636402580222aa2001c0030009008e3268004802700340094021aa7a001200fc00d1785007636080048037001436080050c9a3f7400d81f91fa5006e00c93211fba0a4c5f58fce80331a0c0024015831e3502008c10917c2348c0068c41063e32f41c680111266555c1328bd0802300346208cbd063e0e345b18b7b0cc2004468e824f0d72195413e800705a21e6413c8c8b034e2e62008c0050d56191c107400f9eae0012006c0230009002eab2851080133f4404d8fd4800b000402f86c500361a5c005816b000a01b442a9091001a007400493a908e20742004c00d003a0064005816b00361a5c00286c50da21e5400480cf001e08d40af80fb298500360af80570036003404b86c9000a32c2006c00500361a5c0068057001605ac0f686c90086057a005c00d00162624005815f0036025c378805723e201bc8aa878b0056147c0c8400d8022002c1bd82950036029c2d88697000a017c36286d10f4e1e540af8015001a015c3998018802b057c002802c8023006c05385b1000a017c36280730021002e0af80150016046400280f1292600d200ac15f001603c408c8005292600da005c009003603440af804d0016030405580108017034402b815f000a1a6400c8083014e16c4a4981071412048a002c02901d2002c00d805f000a007c0608057070e00643528327008a17640af80210f02005404b80af09da09e43cc88670b960d04a54811509b2078a010c1a500160014060801f00ae0064022815f01f6008401786d4800b00a400591f100da0dec053805f00361b3c00c86a5000a05140c580ed02be0c7c4e59507012e041c0048057072e073c1e2968702ee16dc420813d046a039498d8608800b017c00c86a5001647c4036837b019e0424013840f004a015c1938397008e05f407a815f049e27bc41b8bd1036e1e642db866101f6043c1af8653000a0282023c397064e1a9414a823502be0ccc3c590290f2e44d478286db026a0922013c609280e08d407a827d02be015c1908333229e27ba005c15f0052011c0138057014e017c00d83210016262403685bb11120434024883d020e00641cb8997027205b2024c3f1093618240b78235224d009e023801b0a3e00a405393b506f6009c088805b012e0064324815f028a0172023c01f00ae006c023806d02be00a406a86cf001602bc13c808d0b95011e2ec8045802a47d2020c4712b3605ea01ac01f00ad00be09e809700360354373807902a6066a014c029012e006c367815f01f600d400e801100ae0c84017851f030206443a1878b00ce06ea01ac15f0052025c00d80cf011600d402b402982be00a402381ed0012006c008805f131201b40158049275211c43ad89b5008a18241f8888d0fea1e540204049900a4224020402b82f603ac32c8bb900560c62014c15f0182011c014805e808f002402b402983da0e1c008804705460a7c0149178808f562c14d8880805708c4015402f827a00ba01ad2cb2d0202143c5817b226a196413c8287258a05dc0a38183027e00d2022c1b300d9010e414908900220106ada8108806f007402b4029a16a4902012c137004a0742007c01f005202c4062816700aa1a4401b815b001d00de00f802902ce031405880550d22030c0c24029803e00a418688cc805300a400f8377209100a600f8029008200dc0224041919a007c0148691061e1e0c0b0809f01c900de96a832d0d220ddc3a5806901221e0c165817f06d2060a016c119003203ecac440298052007a015c13d29b500a61bb8289258e0f04162402582c61d2a00fc3770daa1b9c00f8349005205d40124029804a05cc00e8027004a00040a496f11d1e108a012c01d004e000400f80d902620d3c720810d02ca383a00fd1f1003b00240af8119000203c404b8019003e00740084021a7de1b4c0d5805e803b030404493ef0f1a1ec43c987490f161e5c8149589019603bc02f94eb05a20e343528f8f2952589400e8201076e170417082a52a9e06ea00fc37520920064000815f01e20464010815f00d6006400080f127de1e2c848806d0036017c00f810b275201d40c540218112562200fc0e901d605ec0aa81590f56196418c86ad10410076075817b2609001e18f86a50565000698095412502001c014801d000258e43018009003e00840d881950e32011a010c1e1069a06347ee401f805258e427780ed2bae0d3c1d480d10342064c7e440078002001c00e80bc800f00a400e810d0002014cb1c8527000e005483a8037069a536c07a864f035e0684047401d800200a40909281080a007406789d0803b000494086030a4e00a4b1c90a72a8210144539501046a041ca6d80f5035e00b40248ded041a07e46f492831bc9000697f801f01ee00a400e807d009e041cb1c80210a2203b4015812925022704251840509d20002010c01f063a00a403e8119009e041c07389c101d2054c363809c803f013cb1c801f25021014b70802105de1fc426f84e102a618643294021803e01f401480e701d24a0408c804f020e58e42938b9b004a057c0a986c70085007e014804f003a01f4b1c851101da00ac9408405024204a437385272c725b84b3693b5003e00d436a856709ea0c6401084fb0522018c0aa813b06e500ae1a780b31e150076014852700f600a402c810d250210141f88121025258e41d9807d009e) (ReplayFast.packedGroup 6 0x4408b83390f1640a43c8876d0b66001431d8003003e0c0480f8c5d0d8a1a8c00380810db20074628401f8002005c01080110046007c01540238472045c19c8791104a001431d86a3000e010c127861b0c3a1a1404d805c804300bc5a88017000a18ec306801900e5006e00d8109002e317400fc0050c761834039401b8212007c00d805b000e007c05180092892080a00fc0430037002400b801b2892002a00dc007063e093cb4981350f321e34aa9802e801300240024017802e042200cc007049e0e3400c401797f6005c5a08005008a007c5d0803917ed005e00b8004803352a45e888690d0e204a00bc04504fa2fec0498bf7174200fc5d98007064e2f4200ac0010049001600b8607006e04240108015000a023c024800b1dd209b200ac0010c0e006411a80150036009c0118055009e5452011c607003600dc0118108804f000401b81090c0e008c5f040218002181c01b8109004a008400d8023ac624f6c95b80590006062c066806500ce3ba200dc0190212181c11a8015014200b45f881df2475006600080150d8a2e840218c4116a2006453281170b66020401140198002181c00c8ba1046a010c00a8b51003622046068c41000a01dc30292c318a2062c1f88040803300045d08607046a010c00a8b51003622046068c4102121b146138c37060e01c42d88a650f2a0de4199831d024d005e3038235002a005c0138ba10086006462b86a3000e520c13e8c0c804f005c3038019004e0424303823529fa1e2c3cb8029008e04d413e800a80530c7c0848607046a005449995151be604acad886b909b20b5c18181d50345009e0008017002a181c00f838d00322fdc01f800717a20c9c0888bb280330004121806700da0f8c0018418802f181c00a801912a207b400b8ba1003e242452889d1004e015c0478bf115ce14cc0a49158804f007c00a8ba1071a04245fb803f000e4e2c5e8886910da1a1c41187b922c654740d7806917e1005e00081ed004a181c11a80170086013418f94fd022e16cc3c58797004e019c047948107e200b40c59506804f010c0298109002a011c4f780fd004d005e00081ed0c0e25442498295021222d411a8015002e299449489d10052008c0008607046a009408b83390f26206c0189678805300043038235004a299408b83390f261d2400a85b700c631442dd91f70a66066a00bc6c503a624cca7e9515025616dc0ec84d905ae422406d8017033e1bcc41440178002018c0b5401597f6000462e80150d8e1b2c36486810d9a348c652860507e2017419f8ac5020e018200ac021002a042400b807b0006016400a8c5d002e598412f803303da00a2019c0011a76014428890191f1a062c01940298002005400c80872c3a1814303805f0da601e4b3089d10f820744aff401780ae022c035806d00ce1b4c1f1807913a20254af983c50006000469d8d230052029c8e58ac4802b000462e810900de00840b5801500ae229c30380670d2608d41f8851d29fa1e4c3f98d23007a14fa00ac015171e00ec03b801680f7000c00a406f804201ba039c0291a8209dc5c7406f806e02247e0803d8006000405340318006062a005c031001500e600380388063080c97d402380423142009c0592c4a3e3c09c9158801f003c016400b811a010a003c031004600f401880070cc2010c0848b4900260674005803700de4b3ca1780a4807b1984306803100462eaa009c0430212180c32a8279002608a401e80910486016e1808b50806300c400386610caa181c13c948d015200f611a8ba1048a562c0f240318086001e0188007003d00c6306866100620a540018109006e06bc0ed82351842194c990819c8063001c3308109071a19545a08279259e2ecc60e93cf11b1001e01e8007052a183433086550ca609e413181710f1644d446c8027012e016c0118109003200dc99080310272067441d816c80b700f433080070caa09e40b8878b226a23640138097052a569c303403d871a001c18f80aa800f0c7c33186650cc20424127801902a2016c1c681d30d72001c3cc879b03b21e343d994fd007a0eda02dc60d005e195413e8279011a009c92093cf0269002602d8008809f015400d8b7a806b074c00ec5b700c5006e1808108803300d4004400f8226013a006c00d0211002e03e808280130024b518b2f00390026039800f00f6027c00d801900160274004407b803a01ec301814280f7003c03f807300f6006c00c80988017411426e93210015029e69d818b1a450286016838d18a1027e10681971fa102760fc82931f990266106819703323f449088fd4812b040c84a409181220a4c04a40978522195204ac09b1f69024e1dd8bfa81233eb40fc8fae80a357dc69d400d801a0142002c1050009023e5018004811b00340c4408bab220012044c00d01b902160d6800481070034944407f801a266203ec00d232901ee006844e80f3003455340778842001203ad239000901ce16c800480df00340bc406d8c620012035d6a5000901a667d800480cf50f40024063ac96001202fc6bd0009016e35d800480b31aac00240578d52001202ac00d1979014e0068954809f003465b404d801a2a2a024c00d0751011e0068cd0808b191c0024043801a307a01bc00d062500d60068346805f00345af402d801a332a015c00d184500a60068cd6804f))) (q (ReplayFast.packedGroup 3 0x4241c681d3076e16dc3d987af0f3640a4b12801302721a4404285668017005455f88f51a690026002804500023502003c00920790006000801b00160dfc00380550212183400181ed0096010c1278075001e1444008802c8017042400d800b002e001c306827d0002093c3538055009a023408d400b8086001e00d8109000e002c5628009207a006a008c18b1f15002e004903d000a18ec00c8a64800f005c084801b0022007462e8007001609c4606401d80124b52008c001034a004408b860d0d4e093c16881b7132a03f4005401b8212006c00e804d0042001431d801704ee007400d8a64803b000400b80210472) (q (ReplayFast.packedGroup 1 0x5c00080050212011400380471a8200d462b4007800a01140008c57001200140228001008e001402280170002003c00680070015003e00b8005008a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39826 : (runProg 6 (evenMask 217) (s39826,get4 s39826 0) p39826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h80 h84 h90 h91 h107 h108 h110 h114 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39826 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7801,(R u1 Z4 1)⟩,⟨Z772,Z4854,Z772,Z772⟩,⟨Z1743,(R Z5419 u91 91),Z1743,Z1743⟩,⟨(R u57 Z2522 57),Z7060,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z268,(R Z3990 u91 91),Z268,Z268⟩,⟨(R Z1049 u53 53),Z4980,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1900 117),Z5535,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2943 57),(R Z7234 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4283 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1193,(R Z5117 u84 84),Z1193,Z1193⟩,⟨(R Z2056 u56 56),Z5736,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3341,(R Z7437 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z609,(R Z4670 u127 127),Z609,Z609⟩,⟨(R Z1547 u90 90),Z5285,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2265 u43 43),Z6898,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3545,Z7607,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R (R Z4905 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u3 3),(R Z5441 u91 91),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2645,Z7090,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z306 7),(R Z4059 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5010,Z1088,Z1088⟩,⟨Z1935,(R Z5580 u127 127),Z1935,Z1935⟩,⟨(R u57 Z3022 57),(R Z7287 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z470,(R Z4343 u91 91),Z470,Z470⟩,⟨(R u57 Z1242 57),(R Z5150 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),(R (R Z5786 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3388,(R Z7469 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z650,Z4740,Z650,Z650⟩,⟨Z1578,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1578,Z1578⟩,⟨(R (R Z2346 u110 110) u125 125),Z6931,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3591,(R Z7669 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u114 Z897 114),(R (R Z4937 u90 90) u91 91),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1822 4),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2676,(R (R Z7133 u28 28) u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z329 71),(R Z4122 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1116,(R Z5050 u127 127),Z1116,Z1116⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5616 u127 127),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7325,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z4419 u127 127),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R Z1364 u28 28),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2159,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2159,Z2159⟩,⟨Z3449,Z7515,Z3449,Z3449⟩⟩,⟨⟨Z684,Z4777,Z684,Z684⟩,⟨Z1634,(R Z5345 u90 90),Z1634,Z1634⟩,⟨Z2415,Z6969,Z2415,Z2415⟩,⟨Z3641,(R Z7728 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3879,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4958 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1845,Z5509,Z1845,Z1845⟩,⟨Z2825,(R Z7168 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),Z4199,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R (R Z5088 u84 84) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R (R Z5669 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3302 126),(R Z7384 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z559,(R (R Z4503 u56 56) u120 120),Z559,Z559⟩,⟨Z1481,Z5245,Z1481,Z1481⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z6555 u28 28) u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3500,Z7581,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2461,Z7017,Z2461,Z2461⟩,⟨Z3677,(R Z7761 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R Z7813 u108 108),(R u1 Z12 1)⟩,⟨Z777,(R (R Z4865 u56 56) u120 120),Z777,Z777⟩,⟨(R u114 Z1750 114),(R Z5424 u91 91),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7068 u80 80),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z288,Z4012,Z288,Z288⟩,⟨(R u117 Z1058 117),Z4986,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1908,Z5544,Z1908,Z1908⟩,⟨(R u57 Z2947 57),(R Z7250 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z441,(R (R (R Z4304 u56 56) u90 90) u120 120),Z441,Z441⟩,⟨(R Z1206 u56 56),(R Z5127 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2067,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2067,Z2067⟩,⟨Z3355,(R (R Z7446 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z625,(R Z4706 u127 127),Z625,Z625⟩,⟨Z1558,(R Z5297 u127 127),Z1558,Z1558⟩,⟨Z2310,(R Z6913 u108 108),Z2310,Z2310⟩,⟨Z3550,Z7616,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4909 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1793 107),(R Z5447 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2656,(R Z7097 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),Z4067,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),(R (R Z5018 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1943,Z5588,Z1943,Z1943⟩,⟨(R u121 Z3046 121),(R Z7296 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z481,(R (R (R Z4360 u56 56) u91 91) u120 120),Z481,Z481⟩,⟨(R u57 Z1253 57),(R Z5165 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,(R (R Z7479 u80 80) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z654,(R (R Z4748 u56 56) u120 120),Z654,Z654⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5328 u90 90),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u62 Z2358 62),(R (R Z6936 u28 28) u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3609,Z7698,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z919,(R Z4941 u90 90),Z919,Z919⟩,⟨(R u4 Z1827 4),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2695 114),Z7142,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4150 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1126 u118 118),(R (R Z5057 u84 84) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),(R Z5631 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7346,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),Z4431,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5209 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6051,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3456,(R (R Z7527 u28 28) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4786 u90 90),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1643,(R Z5353 u90 90),Z1643,Z1643⟩,⟨(R u107 Z2428 107),(R Z6978 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3647,(R (R Z7737 u28 28) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3883,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u4 Z976 4),(R (R Z4965 u91 91) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5514,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7184 u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z387,Z4227,Z387,Z387⟩,⟨(R u71 Z1163 71),(R (R Z5097 u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z5692 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,(R Z7404 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z575,(R (R Z4543 u56 56) u120 120),Z575,Z575⟩,⟨Z1490,(R (R Z5255 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u107 Z2241 107),(R Z6886 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3506,(R Z7589 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z745 71),Z4818,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2475 u64 64),Z7029,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3692,Z7776,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R Z7828 u108 108),(R u1 Z16 1)⟩,⟨Z781,Z4878,Z781,Z781⟩,⟨(R u114 Z1755 114),(R (R Z5430 u91 91) u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2619,(R Z7074 u80 80),Z2619,Z2619⟩⟩,⟨⟨Z292,(R (R Z4038 u56 56) u120 120),Z292,Z292⟩,⟨(R u117 Z1067 117),Z4991,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,Z5559,Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R Z7261 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z452,(R Z4314 u91 91),Z452,Z452⟩,⟨(R Z1229 u84 84),(R Z5136 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2077 u120 120),Z5766,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3373,(R Z7454 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z631,(R (R (R Z4726 u56 56) u120 120) u127 127),Z631,Z631⟩,⟨Z1563,(R Z5312 u127 127),Z1563,Z1563⟩,⟨Z2320,(R Z6922 u28 28),Z2320,Z2320⟩,⟨Z3568,(R Z7628 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3822,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4914 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1802 107),(R Z5454 u91 91),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2660 u113 113),(R Z7103 u108 108),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u71 Z320 71),Z4091,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,(R (R Z5033 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1950,(R Z5597 u127 127),Z1950,Z1950⟩,⟨(R Z3092 u64 64),(R Z7300 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z489 u90 90),Z4371,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1296,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1296,Z1296⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3427,Z7490,Z3427,Z3427⟩⟩,⟨⟨Z663,(R Z4755 u84 84),Z663,Z663⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5333 u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u62 Z2365 62),(R (R Z6942 u80 80) u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3615,Z7712,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R (R (R Z4949 u56 56) u90 90) u120 120),Z935,Z935⟩,⟨(R u4 Z1831 4),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2761 117),(R Z7148 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4172 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z5071 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7357 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4458 u56 56) u120 120),Z546,Z546⟩,⟨Z1447,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1447,Z1447⟩,⟨(R u107 Z2226 107),(R Z6277 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3471,Z7547,Z3471,Z3471⟩⟩,⟨⟨Z705,(R Z4797 u90 90),Z705,Z705⟩,⟨(R Z1656 u80 80),(R Z5363 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u107 Z2434 107),(R Z6992 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3656,(R (R Z7744 u28 28) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,Z4969,Z983,Z983⟩,⟨Z1871,(R Z5520 u127 127),Z1871,Z1871⟩,⟨(R u117 Z2863 117),(R Z7195 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4254 u90 90) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),(R Z5103 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2035,Z5710,Z2035,Z2035⟩,⟨Z3322,(R Z7416 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R Z4586 u127 127),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨(R Z1498 u125 125),(R (R Z5265 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2256,Z6890,Z2256,Z2256⟩,⟨Z3519,(R (R Z7593 u28 28) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),Z4828,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1712,Z1712⟩,⟨(R Z2480 u64 64),(R Z7043 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3710,(R Z7783 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7844 u108 108),(R u65 Z20 65)⟩,⟨Z811,Z4887,Z811,Z811⟩,⟨Z1760,(R Z5435 u91 91),Z1760,Z1760⟩,⟨Z2632,Z7082,Z2632,Z2632⟩⟩,⟨⟨Z296,(R Z4050 u84 84),Z296,Z296⟩,⟨Z1079,(R Z5001 u127 127),Z1079,Z1079⟩,⟨Z1928,(R (R Z5569 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7274 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z460,(R Z4326 u91 91),Z460,Z460⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z5772,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3382,(R Z7461 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z644,(R Z4733 u84 84),Z644,Z644⟩,⟨Z1568,(R (R Z5316 u90 90) u91 91),Z1568,Z1568⟩,⟨Z2339,Z6926,Z2339,Z2339⟩,⟨Z3574,(R Z7656 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z875,Z4925,Z875,Z875⟩,⟨Z1818,(R (R Z5463 u91 91) u127 127),Z1818,Z1818⟩,⟨(R Z2665 u113 113),(R Z7114 u108 108),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4112 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,(R (R Z5039 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1963,Z5609,Z1963,Z1963⟩,⟨Z3102,(R Z7310 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z493,Z4402,Z493,Z493⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2136,(R (R Z5850 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3441,(R Z7502 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5340 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2403,(R Z6961 u28 28),Z2403,Z2403⟩,⟨Z3619,Z7716,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z943 u3 3),(R Z4953 u91 91),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u4 Z1836 4),(R (R Z5502 u91 91) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7158,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4182 u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z5652 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3232 u64 64),Z7370,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4466 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1471 u30 30),(R (R Z5232 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2233 107),(R Z6363 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3489,(R Z7561 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z714 7),(R Z4802 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R (R Z5372 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z7002,Z2454,Z2454⟩,⟨Z3668,(R Z7752 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3976,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z4976 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1895 u53 53),(R (R Z5529 u56 56) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2938 57),(R Z7217 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4266 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1177,(R Z5108 u84 84),Z1177,Z1177⟩,⟨Z2052,(R (R Z5729 u56 56) u120 120),Z2052,Z2052⟩,⟨Z3328,(R (R Z7424 u28 28) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z602,(R Z4646 u127 127),Z602,Z602⟩,⟨(R u126 Z1536 126),Z5272,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2260,Z6894,Z2260,Z2260⟩,⟨Z3525,Z7600,Z3525,Z3525⟩⟩,⟨⟨Z764,Z4839,Z764,Z764⟩,⟨(R Z1735 u50 50),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z7055,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3726,(R Z7792 u108 108),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R Z7808 u108 108),(R u1 Z5 1)⟩,⟨Z773,(R Z4858 u127 127),Z773,Z773⟩,⟨(R u114 Z1744 114),(R Z5420 u91 91),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2602 114),Z7061,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z269,Z3998,Z269,Z269⟩,⟨(R u117 Z1053 117),Z4981,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1902,(R (R Z5539 u56 56) u120 120),Z1902,Z1902⟩,⟨(R u57 Z2944 57),Z7241,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4287 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1199,(R Z5120 u84 84),Z1199,Z1199⟩,⟨Z2057,(R Z5737 u127 127),Z2057,Z2057⟩,⟨Z3351,(R (R Z7440 u80 80) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z4671 u127 127),Z615,Z615⟩,⟨Z1553,(R (R Z5289 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2267 u43 43),Z6899,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3546,(R Z7608 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R (R Z4906 u84 84) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1789 u3 3) u43 43),(R (R Z5442 u91 91) u127 127),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2646,(R Z7091 u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z309 7),(R Z4060 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1089,(R Z5011 u127 127),Z1089,Z1089⟩,⟨Z1936,(R (R Z5584 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u57 Z3029 57),(R Z7288 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z473,(R Z4350 u91 91),Z473,Z473⟩,⟨(R u57 Z1244 57),(R Z5152 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2100 57),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3390,(R (R Z7470 u80 80) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z651,Z4741,Z651,Z651⟩,⟨Z1581,(R (R Z5325 u90 90) u91 91),Z1581,Z1581⟩,⟨(R u62 Z2351 62),(R Z6932 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3593,(R Z7688 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u114 Z909 114),(R Z4938 u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1823,(R Z5471 u91 91),Z1823,Z1823⟩,⟨Z2686,Z7137,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4131 u84 84) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,(R (R Z5054 u56 56) u120 120),Z1119,Z1119⟩,⟨(R (R Z1976 u110 110) u118 118),Z5625,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7328 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R Z4420 u127 127),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R Z1365 u28 28),(R Z5206 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2161,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2161,Z2161⟩,⟨Z3451,(R Z7518 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z686,(R (R Z4781 u56 56) u120 120),Z686,Z686⟩,⟨Z1637,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1637,Z1637⟩,⟨(R Z2423 u43 43),(R Z6972 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3642,(R Z7729 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3880,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z969 u91 91),(R Z4959 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1847,Z5510,Z1847,Z1847⟩,⟨Z2842,(R Z7173 u80 80),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z364 71),Z4203,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R (R Z5089 u84 84) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R (R Z5684 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3303 126),(R Z7393 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4504 u56 56) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1484,(R Z5246 u127 127),Z1484,Z1484⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6675 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3501,Z7583,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4812 u91 91) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5380 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,(R Z7018 u108 108),Z2463,Z2463⟩,⟨Z3689,(R (R Z7764 u28 28) u108 108),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R Z7819 u108 108),(R u1 Z13 1)⟩,⟨Z778,Z4866,Z778,Z778⟩,⟨(R u114 Z1752 114),(R Z5426 u91 91),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7069 u80 80),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z289,Z4018,Z289,Z289⟩,⟨Z1060,(R (R Z4988 u56 56) u120 120),Z1060,Z1060⟩,⟨(R u117 Z1909 117),(R (R Z5548 u56 56) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2948 57),(R Z7252 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z446,(R Z4306 u90 90),Z446,Z446⟩,⟨(R Z1207 u56 56),(R Z5128 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2069,(R Z5752 u127 127),Z2069,Z2069⟩,⟨Z3357,(R (R Z7448 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z626,(R (R Z4722 u56 56) u120 120),Z626,Z626⟩,⟨Z1559,(R (R Z5304 u56 56) u120 120),Z1559,Z1559⟩,⟨Z2316,Z6918,Z2316,Z2316⟩,⟨Z3563,(R Z7623 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4910 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1796 107),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2657,Z7099,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4071,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1098 u30 30),Z5019,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1945,Z5591,Z1945,Z1945⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7297 u28 28) u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z484,(R Z4362 u91 91),Z484,Z484⟩,⟨(R u121 Z1279 121),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),(R Z5822 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3422,(R (R Z7483 u80 80) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z656,Z4749,Z656,Z656⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5329 u90 90),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u62 Z2360 62),(R Z6938 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3611,Z7703,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R Z4942 u90 90),Z922,Z922⟩,⟨(R u4 Z1828 4),(R Z5486 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,Z7145,Z2700,Z2700⟩⟩,⟨⟨Z334,(R Z4159 u84 84),Z334,Z334⟩,⟨(R Z1127 u118 118),(R Z5061 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1986 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z3181 62),(R Z7349 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 Z526 107),Z4439,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5210 u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6063 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3458,(R Z7529 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4789 u90 90),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1650,(R Z5356 u90 90),Z1650,Z1650⟩,⟨Z2429,Z6985,Z2429,Z2429⟩,⟨Z3649,(R Z7739 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z977,Z4966,Z977,Z977⟩,⟨(R (R Z1868 u68 68) u108 108),Z5516,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2849 u53 53) u56 56),Z7186,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4242 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R (R Z5699 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R (R Z7407 u80 80) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z593 u68 68) u80 80),Z4570,(R (R Z593 u68 68) u80 80),(R (R Z593 u68 68) u80 80)⟩,⟨(R Z1495 u125 125),Z5256,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2253,Z6887,Z2253,Z2253⟩,⟨Z3510,(R Z7590 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4823 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5395 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2477 u64 64),(R Z7031 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3696,Z7777,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z7829 u108 108),(R u1 Z17 1)⟩,⟨Z782,(R (R Z4880 u56 56) u120 120),Z782,Z782⟩,⟨Z1756,(R Z5431 u91 91),Z1756,Z1756⟩,⟨Z2620,(R Z7075 u80 80),Z2620,Z2620⟩⟩,⟨⟨Z293,Z4042,Z293,Z293⟩,⟨Z1070,Z4994,Z1070,Z1070⟩,⟨Z1924,(R (R Z5563 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7265,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z453,(R Z4315 u91 91),Z453,Z453⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5137 u84 84) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2078,(R Z5767 u127 127),Z2078,Z2078⟩,⟨Z3375,(R Z7456 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z632,(R (R (R Z4727 u56 56) u120 120) u127 127),Z632,Z632⟩,⟨Z1564,(R (R Z5313 u90 90) u91 91),Z1564,Z1564⟩,⟨Z2332,Z6923,Z2332,Z2332⟩,⟨Z3569,Z7636,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z859 u113 113),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u107 Z1805 107),(R Z5456 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2661 u113 113),Z7104,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u71 Z321 71),Z4092,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1104,Z5034,Z1104,Z1104⟩,⟨Z1951,Z5598,Z1951,Z1951⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7302 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),Z4374,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5177 u84 84) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5837 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3428,(R Z7491 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z665,(R Z4756 u84 84),Z665,Z665⟩,⟨Z1606,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1606,Z1606⟩,⟨(R u62 Z2367 62),Z6952,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3616,Z7713,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z938 u3 3),(R Z4950 u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u4 Z1833 4),(R Z5492 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7153,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R (R Z5072 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R Z5646 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3203 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z547,(R (R Z4459 u56 56) u120 120),Z547,Z547⟩,⟨Z1461,(R (R Z5221 u91 91) u127 127),Z1461,Z1461⟩,⟨(R u107 Z2228 107),(R (R Z6311 u28 28) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3472,(R Z7548 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4798 u90 90) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u80 80),(R Z5366 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2438 107),(R Z6994 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3661,(R Z7749 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3931,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u4 Z986 4),Z4971,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1873,Z5521,Z1873,Z1873⟩,⟨(R u117 Z2864 117),(R (R Z7198 u80 80) u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4255 u90 90) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R Z5104 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,(R (R Z5714 u56 56) u120 120),Z2041,Z2041⟩,⟨Z3323,(R Z7418 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z597 u68 68) u80 80) u108 108),(R Z4587 u127 127),(R (R (R Z597 u68 68) u80 80) u108 108),(R (R (R Z597 u68 68) u80 80) u108 108)⟩,⟨(R Z1499 u125 125),(R Z5267 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2257,(R Z6891 u28 28),Z2257,Z2257⟩,⟨Z3521,(R Z7594 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4835 u56 56) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1714,(R Z5401 u90 90),Z1714,Z1714⟩,⟨Z2488,Z7046,Z2488,Z2488⟩,⟨Z3713,(R Z7787 u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7845 u108 108),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4888 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5436 u91 91),Z1765,Z1765⟩,⟨Z2635,Z7083,Z2635,Z2635⟩⟩,⟨⟨Z298,Z4054,Z298,Z298⟩,⟨Z1080,Z5002,Z1080,Z1080⟩,⟨Z1930,Z5570,Z1930,Z1930⟩,⟨Z3018,Z7275,Z3018,Z3018⟩⟩,⟨⟨Z461,(R Z4330 u91 91),Z461,Z461⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5146 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5773 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3384,(R Z7463 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z646,Z4734,Z646,Z646⟩,⟨Z1571,(R (R Z5317 u90 90) u91 91),Z1571,Z1571⟩,⟨(R (R Z2342 u110 110) u125 125),Z6927,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3575,Z7660,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3833,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z878,Z4930,Z878,Z878⟩,⟨Z1819,(R Z5465 u91 91),Z1819,Z1819⟩,⟨Z2666,(R Z7124 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z326 71),Z4114,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1110,Z5040,Z1110,Z1110⟩,⟨(R (R Z1971 u110 110) u118 118),Z5610,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3115,Z7313,Z3115,Z3115⟩⟩,⟨⟨Z499,(R (R Z4411 u56 56) u120 120),Z499,Z499⟩,⟨Z1355,(R (R Z5192 u84 84) u127 127),Z1355,Z1355⟩,⟨Z2149,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2149,Z2149⟩,⟨Z3443,(R Z7508 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4767 u84 84) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5341 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2404,Z6964,Z2404,Z2404⟩,⟨Z3620,(R Z7719 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4954 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u4 Z1837 4),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7159 u108 108),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4187 u84 84) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z5656,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3233 u64 64),Z7377,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z553,(R Z4467 u127 127),Z553,Z553⟩,⟨(R Z1472 u30 30),Z5233,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2234 107),(R Z6411 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3491,(R Z7568 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),(R Z4803 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5374 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2455,Z7003,Z2455,Z2455⟩,⟨Z3670,(R Z7754 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3978 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z4977,Z1044,Z1044⟩,⟨(R Z1897 u53 53),(R Z5531 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2939 57),Z7220,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4274 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨(R Z2053 u56 56),Z5730,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3333,(R Z7427 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z603,(R Z4647 u127 127),Z603,Z603⟩,⟨(R u126 Z1541 126),(R (R Z5274 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2261,Z6895,Z2261,Z2261⟩,⟨Z3530,(R Z7601 u108 108),Z3530,Z3530⟩⟩,⟨⟨Z768,Z4842,Z768,Z768⟩,⟨(R Z1738 u50 50),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R (R Z2504 u80 80) u110 110),Z7057,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3727,Z7798,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,Z7810,(R u1 Z6 1)⟩,⟨Z774,Z4860,Z774,Z774⟩,⟨(R u114 Z1746 114),(R Z5421 u91 91),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7063,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z270,Z4002,Z270,Z270⟩,⟨Z1054,Z4983,Z1054,Z1054⟩,⟨(R u117 Z1903 117),(R Z5541 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2945 57),(R Z7244 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,(R (R (R Z4302 u56 56) u90 90) u120 120),Z436,Z436⟩,⟨Z1203,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1203,Z1203⟩,⟨Z2058,(R (R Z5744 u56 56) u120 120),Z2058,Z2058⟩,⟨Z3352,(R Z7442 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z620,(R (R Z4698 u56 56) u120 120),Z620,Z620⟩,⟨Z1554,(R (R Z5295 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2295,Z6900,Z2295,Z2295⟩,⟨Z3547,Z7613,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R Z4907 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5444 u91 91),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2647,Z7092,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z314 7),(R Z4062 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1092,Z5013,Z1092,Z1092⟩,⟨Z1937,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1937,Z1937⟩,⟨(R u57 Z3031 57),(R Z7293 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z477,(R (R (R Z4358 u56 56) u91 91) u120 120),Z477,Z477⟩,⟨(R u57 Z1245 57),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2102 57),(R Z5788 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3412,(R Z7472 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z652,Z4744,Z652,Z652⟩,⟨Z1582,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1582,Z1582⟩,⟨(R u62 Z2354 62),(R Z6933 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3595,(R (R Z7693 u28 28) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4939 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1824,(R (R Z5472 u91 91) u127 127),Z1824,Z1824⟩,⟨(R Z2691 u56 56),Z7139,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4135 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1977,(R (R Z5629 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4427,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1439,(R (R Z5207 u90 90) u127 127),Z1439,Z1439⟩,⟨Z2162,Z6029,Z2162,Z2162⟩,⟨Z3452,(R Z7522 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z695,Z4782,Z695,Z695⟩,⟨Z1639,(R Z5350 u90 90),Z1639,Z1639⟩,⟨(R Z2426 u43 43),Z6973,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3644,(R Z7734 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3881,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z971,(R (R (R Z4963 u56 56) u91 91) u120 120),Z971,Z971⟩,⟨Z1850,Z5511,Z1850,Z1850⟩,⟨Z2843,Z7179,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z370 71),Z4223,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R (R Z5094 u84 84) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z5686 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3306 126),(R Z7398 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u4 Z564 4),Z4506,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1485,Z5248,Z1485,Z1485⟩,⟨(R (R u107 Z2239 107) u108 108),Z6884,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3503,(R Z7584 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),Z4813,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R Z5381 u90 90) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2467,Z7020,Z2467,Z2467⟩,⟨Z3690,Z7769,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R Z7823 u108 108),(R u1 Z14 1)⟩,⟨Z779,(R Z4867 u127 127),Z779,Z779⟩,⟨Z1753,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1753,Z1753⟩,⟨Z2613,(R Z7071 u80 80),Z2613,Z2613⟩⟩,⟨⟨Z290,Z4022,Z290,Z290⟩,⟨(R u117 Z1062 117),Z4989,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1911 117),Z5549,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2956 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z447,(R (R Z4310 u90 90) u127 127),Z447,Z447⟩,⟨Z1210,(R Z5131 u84 84),Z1210,Z1210⟩,⟨Z2071,Z5761,Z2071,Z2071⟩,⟨Z3359,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z628,(R (R Z4723 u56 56) u120 120),Z628,Z628⟩,⟨Z1560,(R (R Z5310 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2318,Z6919,Z2318,Z2318⟩,⟨Z3564,Z7625,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4911 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R Z5452 u91 91),Z1797,Z1797⟩,⟨Z2658,Z7100,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),Z4082,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1101 u30 30),(R Z5020 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1946,(R (R Z5595 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7298 u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4366 u91 91) u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z5171 u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),(R (R Z5829 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3424,(R (R Z7484 u80 80) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z4750 u127 127),Z657,Z657⟩,⟨(R Z1603 u127 127),(R Z5330 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2362 62),(R Z6939 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3613,Z7705,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,(R Z4944 u90 90),Z924,Z924⟩,⟨Z1829,(R (R Z5487 u91 91) u127 127),Z1829,Z1829⟩,⟨(R u114 Z2706 114),Z7146,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4162 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1128 u118 118),(R Z5063 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1987 7),Z5636,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3182 62),(R Z7353 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u107 Z532 107),Z4443,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5214 u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6081,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3469,Z7532,Z3469,Z3469⟩⟩,⟨⟨(R Z703 u110 110),(R Z4791 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1653 u80 80),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2431,(R Z6988 u108 108),Z2431,Z2431⟩,⟨Z3651,(R Z7741 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u4 Z980 4),Z4967,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5518 u56 56) u120 120),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2850 u56 56),(R (R Z7192 u28 28) u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4243 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R (R Z5705 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,(R Z7412 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z594 u68 68) u80 80) u108 108),(R (R Z4579 u56 56) u120 120),(R (R (R Z594 u68 68) u80 80) u108 108),(R (R (R Z594 u68 68) u80 80) u108 108)⟩,⟨(R Z1496 u125 125),Z5258,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2254,Z6888,Z2254,Z2254⟩,⟨Z3512,(R Z7591 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),(R Z4825 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R (R Z5396 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2478 u64 64),(R Z7032 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3707,(R Z7778 u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3757,(R Z7837 u108 108),(R (R u1 Z18 1) u3 3)⟩,⟨Z783,(R Z4882 u127 127),Z783,Z783⟩,⟨(R u114 Z1757 114),(R Z5432 u91 91),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2623,(R Z7077 u80 80),Z2623,Z2623⟩⟩,⟨⟨Z294,(R Z4046 u127 127),Z294,Z294⟩,⟨Z1076,Z4995,Z1076,Z1076⟩,⟨Z1925,Z5564,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7268 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z456,(R Z4319 u91 91),Z456,Z456⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5138 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),Z5769,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3376,(R (R Z7457 u80 80) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z635,(R (R (R Z4728 u56 56) u120 120) u127 127),Z635,Z635⟩,⟨Z1565,(R (R Z5314 u90 90) u91 91),Z1565,Z1565⟩,⟨Z2334,Z6924,Z2334,Z2334⟩,⟨Z3570,(R Z7639 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R Z4919 u84 84),Z864,Z864⟩,⟨(R u107 Z1808 107),(R Z5457 u91 91),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2662 u113 113),Z7107,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u71 Z322 71),Z4094,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R Z5035 u127 127),Z1105,Z1105⟩,⟨Z1954,Z5600,Z1954,Z1954⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7303 u80 80) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4382,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,Z7494,Z3430,Z3430⟩⟩,⟨⟨Z667,(R Z4757 u84 84),Z667,Z667⟩,⟨Z1614,(R Z5338 u90 90),Z1614,Z1614⟩,⟨(R u62 Z2368 62),(R Z6955 u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3617,(R Z7714 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u3 3),(R (R Z4951 u90 90) u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u4 Z1834 4),(R (R Z5493 u91 91) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7154 u108 108),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z7363,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4460 u56 56) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1469 u30 30),Z5222,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2230 107),(R Z6313 u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3473,Z7550,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z710 7),(R Z4799 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u80 80),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2440 107),(R Z6996 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3663,(R (R Z7750 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3947,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u4 Z989 4),Z4972,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1876,Z5522,Z1876,Z1876⟩,⟨(R (R Z2876 u120 120) u127 127),Z7204,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4258 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z5105 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2045,Z5715,Z2045,Z2045⟩,⟨Z3325,(R (R Z7419 u80 80) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z598 u68 68) u80 80) u108 108),(R (R Z4639 u56 56) u120 120),(R (R (R Z598 u68 68) u80 80) u108 108),(R (R (R Z598 u68 68) u80 80) u108 108)⟩,⟨(R u126 Z1530 126),Z5269,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2258,Z6892,Z2258,Z2258⟩,⟨Z3522,(R Z7595 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z759,Z4836,Z759,Z759⟩,⟨Z1723,(R (R Z5402 u90 90) u127 127),Z1723,Z1723⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7049 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3715,Z7788,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7849 u108 108),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z4901 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R Z5438 u91 91),Z1771,Z1771⟩,⟨Z2638,Z7084,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z304 7),Z4056,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,Z5005,Z1082,Z1082⟩,⟨Z1931,(R Z5571 u127 127),Z1931,Z1931⟩,⟨(R u57 Z3019 57),Z7276,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z462,(R Z4331 u91 91),Z462,Z462⟩,⟨Z1235,(R (R Z5147 u84 84) u127 127),Z1235,Z1235⟩,⟨Z2083,(R (R Z5780 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3385,(R (R Z7464 u80 80) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z647,(R Z4736 u91 91),Z647,Z647⟩,⟨Z1572,(R (R Z5319 u90 90) u91 91),Z1572,Z1572⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6928 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3579,Z7667,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3835,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z887 u50 50),(R (R Z4934 u56 56) u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1820,(R Z5466 u91 91),Z1820,Z1820⟩,⟨Z2674,(R Z7128 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z327 71),(R Z4118 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1113,(R Z5041 u127 127),Z1113,Z1113⟩,⟨(R Z1972 u110 110),(R (R Z5614 u56 56) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7316 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z505,Z4414,Z505,Z505⟩,⟨Z1358,(R (R Z5193 u90 90) u91 91),Z1358,Z1358⟩,⟨Z2151,(R Z5852 u127 127),Z2151,Z2151⟩,⟨Z3445,(R Z7512 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z678 u30 30),Z4774,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5342 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2409,Z6966,Z2409,Z2409⟩,⟨Z3633,(R Z7723 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R Z4955 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1838 4),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u62 Z2792 62),(R Z7163 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4194 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R (R Z5660 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3234 u64 64),Z7378,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4487,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1475,(R Z5234 u127 127),Z1475,Z1475⟩,⟨(R u107 Z2235 107),(R Z6495 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3495,(R Z7578 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z719 7),(R Z4805 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5375 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2458,(R Z7005 u108 108),Z2458,Z2458⟩,⟨Z3672,(R (R Z7759 u28 28) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,(R Z3986 u90 90),Z247,Z247⟩,⟨(R Z1046 u53 53),(R Z4978 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1898,Z5532,Z1898,Z1898⟩,⟨(R u57 Z2940 57),(R Z7223 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4276 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,(R Z5113 u84 84),Z1184,Z1184⟩,⟨(R Z2054 u56 56),(R Z5731 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3337,(R (R Z7430 u80 80) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z605,(R (R Z4662 u56 56) u120 120),Z605,Z605⟩,⟨(R u126 Z1542 126),Z5275,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2262,Z6896,Z2262,Z2262⟩,⟨Z3531,Z7603,Z3531,Z3531⟩⟩,⟨⟨Z770,(R (R Z4846 u56 56) u120 120),Z770,Z770⟩,⟨Z1740,(R (R Z5417 u90 90) u127 127),Z1740,Z1740⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z7058 u28 28),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3729,(R Z7799 u108 108),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R Z7812 u108 108),(R u1 Z7 1)⟩,⟨Z775,Z4861,Z775,Z775⟩,⟨Z1749,(R Z5423 u91 91),Z1749,Z1749⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7064 u108 108),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z287,Z4010,Z287,Z287⟩,⟨(R u117 Z1056 117),Z4984,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1905 117),Z5543,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2946 57),(R Z7248 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,(R (R (R Z4303 u56 56) u90 90) u120 120),Z440,Z440⟩,⟨(R Z1205 u56 56),(R (R Z5126 u84 84) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2061,(R (R Z5750 u56 56) u120 120),Z2061,Z2061⟩,⟨Z3353,(R (R Z7444 u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z621,(R (R Z4699 u56 56) u120 120),Z621,Z621⟩,⟨Z1557,Z5296,Z1557,Z1557⟩,⟨Z2308,Z6910,Z2308,Z2308⟩,⟨Z3548,(R Z7614 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4908 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5446 u91 91),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2649,Z7096,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z315 7),(R Z4063 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1095,Z5014,Z1095,Z1095⟩,⟨Z1940,(R Z5586 u127 127),Z1940,Z1940⟩,⟨(R u57 Z3033 57),(R Z7294 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z479,(R (R (R Z4359 u56 56) u91 91) u120 120),Z479,Z479⟩,⟨(R u57 Z1248 57),(R (R Z5156 u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5820 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3413,(R (R Z7475 u80 80) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z653,Z4746,Z653,Z653⟩,⟨(R Z1600 u91 91),(R Z5327 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u62 Z2356 62),(R Z6935 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3596,(R Z7695 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z4940 u90 90),Z917,Z917⟩,⟨(R u4 Z1825 4),(R Z5481 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2694 114),(R Z7141 u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4142 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),(R Z5056 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1981 7),Z5630,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7339 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4430,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5208 u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2171,Z6031,Z2171,Z2171⟩,⟨Z3454,(R Z7524 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4785 u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1641,(R (R Z5351 u90 90) u127 127),Z1641,Z1641⟩,⟨(R Z2427 u43 43),Z6976,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3645,(R Z7736 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3882,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u4 Z973 4),(R Z4964 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1856,Z5513,Z1856,Z1856⟩,⟨(R (R Z2847 u53 53) u56 56),Z7181,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4226,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R u71 Z1161 71),(R (R Z5095 u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R (R Z5690 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7400 u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4510 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1487,Z5251,Z1487,Z1487⟩,⟨(R (R u107 Z2240 107) u108 108),Z6885,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3505,(R Z7588 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z742 71),Z4816,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5390 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,(R Z7027 u108 108),Z2472,Z2472⟩,⟨Z3691,(R Z7772 u108 108),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,Z7825,(R u1 Z15 1)⟩,⟨Z780,Z4876,Z780,Z780⟩,⟨(R u114 Z1754 114),(R Z5429 u91 91),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2614,(R (R Z7072 u28 28) u80 80),Z2614,Z2614⟩⟩,⟨⟨Z291,Z4030,Z291,Z291⟩,⟨(R u117 Z1064 117),(R Z4990 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R Z5550 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2957 121),Z7258,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z450,(R (R Z4311 u90 90) u127 127),Z450,Z450⟩,⟨Z1222,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨Z2074,(R (R Z5765 u56 56) u120 120),Z2074,Z2074⟩,⟨Z3372,(R (R Z7451 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z629,(R (R Z4724 u56 56) u120 120),Z629,Z629⟩,⟨Z1562,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1562,Z1562⟩,⟨Z2319,Z6920,Z2319,Z2319⟩,⟨Z3566,(R Z7627 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4913 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1799 107),(R (R Z5453 u91 91) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2659,Z7102,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),Z4084,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1102 u30 30),Z5029,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1948,Z5596,Z1948,Z1948⟩,⟨Z3071,(R Z7299 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z488,(R (R Z4367 u91 91) u127 127),Z488,Z488⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5173 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5835 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3425,(R (R Z7485 u80 80) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z659,(R (R Z4753 u84 84) u91 91),Z659,Z659⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5332 u90 90),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u62 Z2364 62),(R Z6941 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3614,(R Z7708 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R Z4945 u90 90),Z926,Z926⟩,⟨Z1830,(R Z5489 u91 91),Z1830,Z1830⟩,⟨(R (R Z2717 u84 84) u120 120),Z7147,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4163 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z5637 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3191 62),(R Z7355 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z540 u91 91),Z4450,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5215 u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6095,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3470,(R Z7535 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z4796 u56 56) u90 90) u120 120),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1655 u80 80),(R Z5361 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2432 107),Z6990,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3653,(R Z7743 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3895,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u4 Z982 4),Z4968,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5519,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2851 u53 53),(R Z7193 u80 80),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4251 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5102 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R (R (R Z5706 u56 56) u120 120) u127 127),Z2030,Z2030⟩,⟨Z3321,(R (R Z7413 u28 28) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4582,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1497 u125 125),Z5261,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2255,Z6889,Z2255,Z2255⟩,⟨Z3517,(R Z7592 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),Z4827,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1706 u113 113),(R Z5398 u90 90),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2479 u64 64),(R Z7038 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3708,Z7780,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7843 u108 108),(R u65 Z19 65)⟩,⟨Z784,(R (R Z4886 u56 56) u120 120),Z784,Z784⟩,⟨(R u114 Z1758 114),(R Z5433 u91 91),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2626,(R (R Z7078 u80 80) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z295,(R Z4047 u127 127),Z295,Z295⟩,⟨Z1077,(R (R Z4999 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1927,(R Z5565 u127 127),Z1927,Z1927⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7273,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z459,(R Z4322 u91 91),Z459,Z459⟩,⟨(R Z1232 u120 120),(R Z5141 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2080 u120 120),(R (R Z5771 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3380,(R Z7458 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z641,(R Z4730 u127 127),Z641,Z641⟩,⟨Z1566,(R (R Z5315 u90 90) u91 91),Z1566,Z1566⟩,⟨Z2336,Z6925,Z2336,Z2336⟩,⟨Z3572,(R Z7643 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨Z866,(R (R Z4920 u84 84) u127 127),Z866,Z866⟩,⟨Z1814,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1814,Z1814⟩,⟨(R Z2663 u113 113),Z7109,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4111 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1107,Z5037,Z1107,Z1107⟩,⟨Z1957,(R (R Z5605 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R Z3097 u28 28) u64 64),Z7309,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z492 u90 90),Z4391,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1312 u28 28),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5846 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3439,(R Z7497 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R Z675 u30 30),(R Z4761 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5339 u90 90) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,Z6960,Z2401,Z2401⟩,⟨Z3618,Z7715,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u3 3),(R Z4952 u91 91),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1835,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1835,Z1835⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7155,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R Z7366 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z550,Z4462,Z550,Z550⟩,⟨(R Z1470 u30 30),Z5224,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2232 107),(R Z6315 u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3475,(R Z7557 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z713 7),(R Z4800 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5371 u90 90),Z1659,Z1659⟩,⟨(R Z2451 u127 127),(R (R Z6997 u28 28) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3665,(R Z7751 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3974,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z992 u28 28),Z4974,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1894 u53 53),Z5525,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2933 57),(R Z7211 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4263 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R Z5107 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,(R Z5716 u127 127),Z2048,Z2048⟩,⟨Z3326,(R Z7421 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z599,(R (R Z4640 u56 56) u120 120),Z599,Z599⟩,⟨(R u126 Z1535 126),Z5270,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2259,Z6893,Z2259,Z2259⟩,⟨Z3524,(R Z7596 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z761,(R Z4837 u127 127),Z761,Z761⟩,⟨Z1734,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1734,Z1734⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z7054,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3725,(R Z7791 u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z821 1),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R (R Z5440 u56 56) u91 91) u120 120),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2644,Z7086,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z305 7),(R Z4058 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1083,(R (R Z5009 u56 56) u120 120),Z1083,Z1083⟩,⟨Z1934,(R (R Z5578 u56 56) u120 120),Z1934,Z1934⟩,⟨(R u57 Z3020 57),(R Z7283 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z467,(R Z4339 u91 91),Z467,Z467⟩,⟨(R u57 Z1239 57),(R Z5149 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R Z5782 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,(R Z7468 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z649,Z4737,Z649,Z649⟩,⟨Z1574,(R (R Z5320 u90 90) u91 91),Z1574,Z1574⟩,⟨(R (R Z2345 u110 110) u125 125),Z6929,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3589,Z7668,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3837,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z888 u50 50),(R Z4936 u127 127),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1821,(R Z5468 u91 91),Z1821,Z1821⟩,⟨Z2675,(R Z7130 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z328 71),(R Z4119 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,(R (R Z5048 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R Z1974 u110 110) u118 118),Z5615,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7322 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4418 u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1363 u28 28),(R Z5194 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2157,(R (R Z5866 u56 56) u120 120),Z2157,Z2157⟩,⟨Z3446,Z7513,Z3446,Z3446⟩⟩,⟨⟨Z683,Z4776,Z683,Z683⟩,⟨Z1633,(R Z5344 u90 90),Z1633,Z1633⟩,⟨Z2411,(R Z6967 u108 108),Z2411,Z2411⟩,⟨Z3635,(R Z7727 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3878,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4956 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1839,(R (R Z5508 u91 91) u127 127),Z1839,Z1839⟩,⟨(R (R (R Z2795 u50 50) u53 53) u56 56),(R Z7167 u108 108),(R (R (R Z2795 u50 50) u53 53) u56 56),(R (R (R Z2795 u50 50) u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4195 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z5665,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3235 u64 64),(R Z7379 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4502 u56 56) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1476,(R (R Z5244 u56 56) u120 120),Z1476,Z1476⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6551 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3498,Z7579,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R Z4806 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R Z5377 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2459,Z7009,Z2459,Z2459⟩,⟨Z3675,(R Z7760 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z267,(R Z3988 u90 90),Z267,Z267⟩,⟨(R Z1047 u53 53),Z4979,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1899,Z5534,Z1899,Z1899⟩,⟨(R u57 Z2941 57),Z7231,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4282 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1187,(R (R Z5114 u84 84) u127 127),Z1187,Z1187⟩,⟨(R Z2055 u56 56),(R (R Z5735 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3339,(R (R Z7434 u28 28) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z606,(R (R Z4663 u56 56) u120 120),Z606,Z606⟩,⟨(R u126 Z1546 126),(R Z5276 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2264 u43 43),(R Z6897 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3533,Z7605,Z3533,Z3533⟩⟩,⟨⟨Z771,Z4852,Z771,Z771⟩,⟨(R u114 Z1741 114),(R Z5418 u91 91),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u57 Z2521 57),Z7059,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3732,Z7800,Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39826 ok39826)
