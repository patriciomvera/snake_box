import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s32647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116998270033264704) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 8265123224305089069100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698569875) (lf 9371900864724097204300) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521802424) (lf 7453178237092054122508) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1155085) (lf 126454038577176) (lf 1155085) (lf 1155085)) (node (lf 136902151184567) (lf 136353133035596) (lf 136902151184567) (lf 136902151184567)) (node (lf 9150593986187708924056) (lf 1130488177992351752) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3326235) (lf 891813892429758502) (lf 3326235) (lf 3326235))) (node (node (lf 1253401) (lf 15033172008) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 981884781439172662) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 1130496975696117792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227993)) (node (node (lf 6375612447) (lf 139646433312808) (lf 6375612447) (lf 6375612447)) (node (lf 972888033719779464) (lf 8412634137495366893632) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315693613) (lf 134705074077790) (lf 7315693613) (lf 7315693613)) (lf 327691))) (node (node (node (lf 1597587) (lf 1008922874092453972) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 12214288438) (lf 58827831894059) (lf 58827831894059)) (node (lf 9002984002601856041108) (lf 1035940071595622476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1810621) (lf 972878684514615316) (lf 1810621) (lf 1810621))) (node (node (lf 1302673) (lf 8265006119719660945432) (lf 1302673) (lf 1302673)) (node (lf 12953559213) (lf 126458870415456) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956382669815962) (lf 137997836746760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391789) (lf 972870983906623530) (lf 3391789) (lf 3391789))) (node (node (lf 14563877001) (lf 105557411708968) (lf 14563877001) (lf 14563877001)) (node (lf 117111478853765) (lf 1035933474257109050) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 134702523777060) (lf 15369789635) (lf 15369789635)) (lf 3539297)) (node (node (lf 35736342700049) (lf 7084369473998944649260) (lf 35736342700049) (lf 35736342700049)) (node (lf 981896882577490058) (lf 9150593972437638709312) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 111830139851395718072385586) (lf 134703328591940) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94565113888779))) (node (node (node (lf 10000375941) (lf 1144037459110920203) (lf 10000375941) (lf 10000375941)) (node (lf 11611185293) (lf 14630469690) (lf 11611185293) (lf 11611185293)) (node (lf 1777753) (lf 9150611997831264501844) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 7010510433512864399392) (lf 3449251) (lf 3449251))) (node (node (lf 10805715081) (lf 8265096191712208519192) (lf 10805715081) (lf 10805715081)) (node (lf 105565935550622) (lf 1008906378532044854) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810645) (lf 1130507969470382092) (lf 1810645) (lf 1810645)) (node (lf 3440961) (lf 118759604551760) (lf 3440961) (lf 3440961))) (node (node (lf 10404224882845061103626) (lf 1008916274136809512) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12027736546106405347334) (lf 1035940071326974010) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1099004218327990436) (lf 134702523793446) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3285391)) (node (node (lf 123705863905425) (lf 7527136367765052981292) (lf 123705863905425) (lf 123705863905425)) (node (lf 120960038027404) (lf 9371864833728054919240) (lf 120960038027404) (lf 120960038027404)) (node (lf 9224480056518695862450) (lf 134704670769240) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15301640203))) (node (node (node (lf 110510650499205) (lf 94568200896536) (lf 110510650499205) (lf 110510650499205)) (node (lf 100067571941522) (lf 139650862661696) (lf 100067571941522) (lf 100067571941522)) (node (lf 14564368537) (lf 8486529217773582450784) (lf 14564368537) (lf 14564368537)) (node (lf 3244303) (lf 765702103586127908) (lf 3244303) (lf 3244303))) (node (node (lf 117108257235091) (lf 900814488306286632) (lf 117108257235091) (lf 117108257235091)) (node (lf 869299194305118368) (lf 7822338321638029361206) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140202699612367) (lf 1103472078994309146) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391821) (lf 972881980096708670) (lf 3391821) (lf 3391821))) (node (node (lf 10805747853) (lf 1008926169741606952) (lf 10805747853) (lf 10805747853)) (node (lf 57729259986953) (lf 1035953265466703930) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498665) (lf 138000118448170) (lf 57731273498665) (lf 57731273498665)) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 9371846803936382615596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 53331750395977) (lf 8486529204579442917448) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040055) (lf 101164197412872) (lf 2040055) (lf 2040055)) (lf 116557561364538)))) (node (node (node (node (lf 286739) (lf 1008916277022687304) (lf 286739) (lf 286739)) (node (lf 12215181474) (lf 1008900881645305900) (lf 12215181474) (lf 12215181474)) (node (lf 46734814781461) (lf 981896876067078220) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 828755799320117260) (lf 1007723) (lf 1007723))) (node (node (lf 9887797121270329483274) (lf 819738698957897752) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 136352328261814) (lf 125358553464916) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 1130493675550572552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 999900283486847014) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233353) (lf 16643981352) (lf 48930482233353) (lf 48930482233353)) (node (lf 97926681079912863791333380) (lf 8486511180285328752694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179297) (lf 1103489671583268896) (lf 123710025179297) (lf 123710025179297)) (lf 3440987)) (node (node (lf 10805829787) (lf 105564659515436) (lf 10805829787) (lf 10805829787)) (node (lf 118760746287240) (lf 9371864829330008408128) (lf 118760746287240) (lf 118760746287240)) (node (lf 2089167) (lf 1130511271360757822) (lf 2089167) (lf 2089167)) (lf 112159514787880))) (node (node (node (lf 1409359877) (lf 1117009265149542484) (lf 1409359877) (lf 1409359877)) (node (lf 11544125578) (lf 116560447045686) (lf 11544125578) (lf 11544125578)) (node (lf 1777875) (lf 9372062994310682837068) (lf 1777875) (lf 1777875)) (node (lf 1720444884832141374) (lf 855765300040679444) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1695903) (lf 7527172385566955733016) (lf 1695903) (lf 1695903)) (node (lf 35738356244535) (lf 126459138850916) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869901) (lf 134699302060040) (lf 6241869901) (lf 6241869901)) (node (lf 3408183) (lf 909831590682116158) (lf 3408183) (lf 3408183))) (node (node (lf 119307817394325) (lf 125351036928040) (lf 119307817394325) (lf 119307817394325)) (node (lf 125907840311429) (lf 954873077803057210) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 1103490771363348516) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457381)) (node (node (lf 10625756950164884619280) (lf 8412535047308448284716) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388921869) (lf 9371972915721065496640) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 1130525565549002822) (lf 2007251) (lf 2007251)) (lf 1138746))) (node (node (node (lf 13221666949) (lf 136348770959466) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 868410) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 1117009263874359380) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 855771895499833376) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 9150539907251877609496) (lf 1812111379) (lf 1812111379)) (node (lf 139650796011678) (lf 7379562420672666271798) (lf 139650796011678) (lf 139650796011678)) (node (lf 12913153249393756454942) (lf 134699570298892) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178821) (lf 7305793463174249873470) (lf 3178821) (lf 3178821))) (node (node (lf 10671579283) (lf 1144024264971190312) (lf 10671579283) (lf 10671579283)) (node (lf 15503777987) (lf 1008922871206674490) (lf 15503777987) (lf 15503777987)) (node (lf 13208400238713586335814) (lf 1130514568285077542) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3252619)) (node (node (lf 2617548835) (lf 8412580083304722071596) (lf 2617548835) (lf 2617548835)) (node (lf 5436465227) (lf 8486457146985404858440) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 7010483398720960593928) (lf 2040053) (lf 2040053)) (lf 1138794))) (node (node (node (lf 109960827576452) (lf 8264916047727113371672) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015777091763) (lf 123158724870216) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885001) (lf 9371981940512506298464) (lf 16711885001) (lf 16711885001)) (node (lf 3178773) (lf 999900283352629284) (lf 3178773) (lf 3178773))) (node (node (lf 117108257235077) (lf 1008900880973791272) (lf 117108257235077) (lf 117108257235077)) (node (lf 5033746499) (lf 8486421108292781178934) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 134702523695130) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178833) (lf 107759119499332) (lf 3178833) (lf 3178833))) (node (node (lf 14832377997) (lf 1144034160575987752) (lf 14832377997) (lf 14832377997)) (node (lf 57730333745221) (lf 1144040757645852730) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 138000118644778) (lf 66527500738633) (lf 66527500738633)) (lf 3539325)) (node (node (lf 88255274378863047984037892) (lf 8412634126500250615852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396644407632502292496) (lf 1035937872572366920) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783927) (lf 7969876220142187741192) (lf 17114783927) (lf 17114783927)) (lf 125351036928007)))) (node (node (node (node (lf 1138821) (lf 954875280517398604) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 9150611975841031946284) (lf 22542605918217) (lf 22542605918217)) (node (lf 102762974726248130400632900) (lf 8486511192379956658252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056411) (lf 101164465848332) (lf 2056411) (lf 2056411))) (node (node (lf 13758734477) (lf 864774695634288664) (lf 13758734477) (lf 13758734477)) (node (lf 136352328261784) (lf 139652204838996) (lf 136352328261784) (lf 136352328261784)) (node (lf 104576584816600607743361050) (lf 138001058430984) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227943) (lf 7969849215037097885734) (lf 3227943) (lf 3227943))) (node (node (lf 10805780629) (lf 918834384642424872) (lf 10805780629) (lf 10805780629)) (node (lf 125907571876035) (lf 1026920777712959542) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709958095008) (lf 137999447359520) (lf 123709958095008) (lf 123709958095008)) (lf 3211615)) (node (node (lf 1302683) (lf 119858310889516) (lf 1302683) (lf 1302683)) (node (lf 99739700883462732043010058) (lf 954868681233039424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 1130522266477199422) (lf 1007735) (lf 1007735)) (lf 126453166161960))) (node (node (node (lf 2483134469) (lf 1035947770391609434) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 126456051843126) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777863) (lf 9150566961834990714964) (lf 1777863) (lf 1777863)) (node (lf 1148555360443547838) (lf 7453250302382673575962) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214731789) (lf 8412616101106624823320) (lf 2214731789) (lf 2214731789)) (node (lf 69823216705583) (lf 15435907174) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305051) (lf 1103469879031496716) (lf 15101305051) (lf 15101305051)) (node (lf 3391803) (lf 891820490707484740) (lf 3391803) (lf 3391803))) (node (node (lf 101715631349897) (lf 139646432919592) (lf 101715631349897) (lf 101715631349897)) (node (lf 8412634141899923931268) (lf 1035937872303685690) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 134701180911652) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408231)) (node (node (lf 15100813471) (lf 900814488306401324) (lf 15100813471) (lf 15100813471)) (node (lf 59928551710733) (lf 1144019866924957760) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023635) (lf 1130522267282505802) (lf 2023635) (lf 2023635)) (lf 13422911560))) (node (node (node (lf 581639) (lf 864774695634141208) (lf 581639) (lf 581639)) (node (lf 1417361) (lf 112163071557696) (lf 1417361) (lf 1417361)) (node (lf 53332287234073) (lf 8486511200076538052698) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 891800694129475616) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 9150593950447406153752) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028256) (lf 9150449851752004452406) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321423) (lf 1130525561656688652) (lf 15101321423) (lf 15101321423)) (node (lf 3342661) (lf 882809987549134910) (lf 3342661) (lf 3342661))) (node (node (lf 10805797013) (lf 1026932871938015272) (lf 10805797013) (lf 10805797013)) (node (lf 44535120453701) (lf 1008926169741606970) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 134701315325990) (lf 127008828350631) (lf 127008828350631)) (lf 3449251)) (node (node (lf 11476967587) (lf 9371810775139363586092) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 8412697192288196706376) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 828752500516749320) (lf 8523817079) (lf 8523817079)) (lf 17046790270))) (node (node (node (lf 106507) (lf 10201022488) (lf 106507) (lf 106507)) (node (lf 12819308727) (lf 136352864600136) (lf 12819308727) (lf 12819308727)) (node (lf 136904298930389) (lf 9371981942711529554020) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424537) (lf 855774094523088932) (lf 3424537) (lf 3424537))) (node (node (lf 1253523) (lf 1144008871808172072) (lf 1253523) (lf 1253523)) (node (lf 15235326147) (lf 8043735279319965663286) (lf 15235326147) (lf 15235326147)) (node (lf 53332690051105) (lf 1130512368456482842) (lf 53332690051105) (lf 53332690051105)) (node (lf 3342673) (lf 972888577166475338) (lf 3342673) (lf 3342673))) (node (node (lf 990879889287708812) (lf 1144037459110920232) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 48933703852041) (lf 8043681241621995257920) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355992207901063921738) (lf 138001864130628) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3441023)) (node (node (lf 125355869642914) (lf 9371864818334892130348) (lf 125355869642914) (lf 125355869642914)) (node (lf 1745107) (lf 1144024264971468872) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 7969885227341442498568) (lf 2039929) (lf 2039929)) (lf 9329000506)))) (node (node (node (node (lf 1204363) (lf 112159515033676) (lf 1204363) (lf 1204363)) (node (lf 1333122667058085924) (lf 9371981911925203976236) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 121510599237829) (lf 8486529206778466173004) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056413) (lf 7010501419716539875348) (lf 2056413) (lf 2056413))) (node (node (lf 385055) (lf 1008889885857628184) (lf 385055) (lf 385055)) (node (lf 11585104751532957909034) (lf 14630600794) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029675210) (lf 1103490769484300296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522857) (lf 909828291207708714) (lf 3522857) (lf 3522857))) (node (node (lf 10805780617) (lf 1035927976698888232) (lf 10805780617) (lf 10805780617)) (node (lf 117111747322053) (lf 900825483422728250) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 137999447556128) (lf 6913040483) (lf 6913040483)) (lf 3408225)) (node (node (lf 1826975) (lf 11543593004) (lf 1826975) (lf 1826975)) (node (lf 120410416439491) (lf 8412697187890150195264) (lf 120410416439491) (lf 120410416439491)) (node (lf 1007715) (lf 1130512371275055172) (lf 1007715) (lf 1007715)) (lf 11543863340))) (node (node (node (lf 9463472261) (lf 1144034161448697946) (lf 9463472261) (lf 9463472261)) (node (lf 12684992683) (lf 12885426234) (lf 12684992683) (lf 12684992683)) (node (lf 1728711) (lf 9150593983432754987092) (lf 1728711) (lf 1728711)) (node (lf 3252619) (lf 972862187813601306) (lf 3252619) (lf 3252619))) (node (node (lf 5436088337) (lf 8412634115505134338072) (lf 5436088337) (lf 5436088337)) (node (lf 106115691372703) (lf 17046683754) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 1130494775330652172) (lf 15101305045) (lf 15101305045)) (node (lf 3309887) (lf 108863999836230) (lf 3309887) (lf 3309887))) (node (node (lf 7969822190145161560200) (lf 1144019866924613672) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1630279) (lf 954875276826345530) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304034852) (lf 1130525563267301412) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391851)) (node (node (lf 15100813465) (lf 1035922479140782124) (lf 15100813465) (lf 15100813465)) (node (lf 112713566560397) (lf 8412634141893413404744) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 134704670638160) (lf 2056371) (lf 2056371)) (lf 14228217940))) (node (node (node (lf 79790579942186610048679940) (lf 1008889885857480728) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3959840803) (lf 125357211287616) (lf 3959840803) (lf 3959840803)) (node (lf 12691900403601361141784) (lf 8486529214475047567450) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244301) (lf 999887085186564128) (lf 3244301) (lf 3244301))) (node (node (lf 46730922074131) (lf 9371972893730832941080) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115691389089) (lf 8265042165009354391606) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862815) (lf 1103469879568367636) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260743) (lf 972881979022901310) (lf 3260743) (lf 3260743))) (node (node (lf 10403094669) (lf 1035944469373550632) (lf 10403094669) (lf 10403094669)) (node (lf 48933703852103) (lf 1026943867054456890) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805189808295) (lf 1130507971483648042) (lf 135805189808295) (lf 135805189808295)) (lf 3187075)) (node (node (lf 12013854883) (lf 8412616112101741101100) (lf 12013854883) (lf 12013854883)) (node (lf 1695947) (lf 8412724213885960978504) (lf 1695947) (lf 1695947)) (node (lf 8523800631) (lf 882806691161735176) (lf 8523800631) (lf 8523800631)) (lf 1026920779927552054))) (node (node (node (lf 1155211) (lf 116558433779736) (lf 1155211) (lf 1155211)) (node (lf 12819292327) (lf 123158993305676) (lf 12819292327) (lf 12819292327)) (node (lf 136904298930377) (lf 1144050653250650218) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195163) (lf 972867686445547556) (lf 3195163) (lf 3195163))) (node (node (lf 1302675) (lf 13422362664) (lf 1302675) (lf 1302675)) (node (lf 8338874188302428700867) (lf 9150539923744552026166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555800657) (lf 137999044902938) (lf 53332555800657) (lf 53332555800657)) (lf 3473749)) (node (node (lf 990895282853150860) (lf 126450951569448) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 110514274869385) (lf 9371846814931498893376) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742821) (lf 16443179088) (lf 7315742821) (lf 7315742821)) (lf 9328607239)) (node (node (lf 1368103) (lf 8486457131592242069548) (lf 1368103) (lf 1368103)) (node (lf 1794259) (lf 8412670172889455689804) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583256) (lf 74773770665992) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 918839886428602432))))) (node (node (node (node (node (lf 155653) (lf 918844280247222279) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 981879283881033772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1744981) (lf 8265123241897275113548) (lf 1744981) (lf 1744981)) (node (lf 136905573990584) (lf 7010501415318493364236) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 9887652990688889487364) (lf 10201415704) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 136901614297241) (lf 139651667968076) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 1103469878763061256) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 909828290939273254) (lf 3178785) (lf 3178785))) (node (node (lf 18143619751945) (lf 15301640232) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042054213) (lf 9150566945342316298294) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517664) (lf 134702523744288) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277145)) (node (node (lf 4228112411) (lf 1144050653250650152) (lf 4228112411) (lf 4228112411)) (node (lf 110514207752328) (lf 8486421113790339317824) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315497005) (lf 138003608961118) (lf 7315497005) (lf 7315497005)) (lf 1138728))) (node (node (node (lf 1597603) (lf 1026937272601968724) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 105565330604086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002017000365523092) (lf 9371981929517390020684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 137455329837244) (lf 101165002719252) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1695889) (lf 8412580072309605793816) (lf 1695889) (lf 1695889)) (node (lf 1581245) (lf 15033253984) (lf 1581245) (lf 1581245)) (node (lf 1810525) (lf 1103500665089097736) (lf 1810525) (lf 1810525)) (node (lf 3457325) (lf 972870984980430890) (lf 3457325) (lf 3457325))) (node (node (lf 14564139161) (lf 109955995090984) (lf 14564139161) (lf 14564139161)) (node (lf 125907571875973) (lf 1116998268757737530) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 138001058660388) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 53328528744465) (lf 7379517379178834346028) (lf 53328528744465) (lf 53328528744465)) (node (lf 981897982089117834) (lf 9371954901322555981888) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 1130514570432561222) (lf 2023669) (lf 2023669)) (lf 94567328989228))) (node (node (node (lf 11074117765) (lf 1035953267949748324) (lf 11074117765) (lf 11074117765)) (node (lf 12684992653) (lf 15033172026) (lf 12684992653) (lf 12684992653)) (node (lf 53332287332425) (lf 9371972926716181774420) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 828755800662294560) (lf 3514795) (lf 3514795))) (node (node (lf 1187977) (lf 8412670144302153367576) (lf 1187977) (lf 1187977)) (node (lf 139650863194294) (lf 1026920777309962294) (lf 139650863194294) (lf 139650863194294)) (node (lf 1810637) (lf 1103489670241091596) (lf 1810637) (lf 1810637)) (node (lf 3506497) (lf 12348883024) (lf 3506497) (lf 3506497))) (node (node (lf 10404368998033136959498) (lf 1026930672914726952) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736546106338197510) (lf 112157300195386) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 134155788124324) (lf 138001058676774) (lf 134155788124324) (lf 134155788124324)) (lf 3482023)) (node (node (lf 123708011454617) (lf 7822284272944942678060) (lf 123708011454617) (lf 123708011454617)) (node (lf 990904631520952460) (lf 8043735289215570313288) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 991349) (lf 138003205652568) (lf 991349) (lf 991349)) (lf 15301959780))) (node (node (node (lf 110511187435657) (lf 7084324427007554584600) (lf 110511187435657) (lf 110511187435657)) (node (lf 1499191) (lf 112163608428616) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1026943867457142880) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 855785095276511268) (lf 3260687) (lf 3260687))) (node (node (lf 14295408787) (lf 918828887084204072) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 8043699250522946633782) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 1130493676758532122) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440973) (lf 891820483728162884) (lf 3440973) (lf 3440973))) (node (node (lf 12684894357) (lf 1026940568519524392) (lf 12684894357) (lf 12684894357)) (node (lf 48933703852101) (lf 125351439925306) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755017) (lf 1130522265135022122) (lf 66527500755017) (lf 66527500755017)) (lf 3441021)) (node (node (lf 1351717) (lf 7822338316140471222316) (lf 1351717) (lf 1351717)) (node (lf 53331750363153) (lf 1026930673317609544) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 855758701360300040) (lf 16712130743) (lf 16712130743)) (lf 119856096297018)))) (node (node (node (node (lf 548883) (lf 1026930675532202056) (lf 548883) (lf 548883)) (node (lf 15436406946) (lf 9150593961442522431532) (lf 15436406946) (lf 15436406946)) (node (lf 51133264076869) (lf 9150566957436944203852) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007707) (lf 7453250294686092181516) (lf 1007707) (lf 1007707))) (node (node (lf 13758505101) (lf 7084369463003828371480) (lf 13758505101) (lf 13758505101)) (node (lf 1116998273120780440) (lf 126458065109076) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 104576584825608357357961290) (lf 1130494775062216712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326241) (lf 101166210678822) (lf 3326241) (lf 3326241))) (node (node (lf 1261056276323049492) (lf 17046683688) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 97926681115943860034904068) (lf 9150593966940080570422) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890961569) (lf 1130512368859136032) (lf 123709890961569) (lf 123709890961569)) (lf 3473755)) (node (node (lf 1319071) (lf 109962706092076) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 8043735284817523802176) (lf 1663051) (lf 1663051)) (node (lf 17114652879) (lf 1130512370872401982) (lf 17114652879) (lf 17114652879)) (lf 116557561364520))) (node (node (node (lf 2483101701) (lf 1144030862041055243) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 119858981978166) (lf 94569476931722) (lf 94569476931722)) (node (lf 14967054535) (lf 8265123246295321624660) (lf 14967054535) (lf 14967054535)) (node (lf 14093884496544902398014) (lf 972858890352525332) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 113260302041226) (lf 7822320290746845429784) (lf 113260302041226) (lf 113260302041226)) (node (lf 69823350956091) (lf 15301689444) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 137997836943368) (lf 6510321749) (lf 6510321749)) (node (lf 3424567) (lf 104465953325118) (lf 3424567) (lf 3424567))) (node (node (lf 101715094446217) (lf 126450682773544) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377182341) (lf 981894675969933370) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069)) (lf 3506533)) (node (node (lf 10625756967207516225552) (lf 819749697295401004) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 51132458688581) (lf 1035933474525855808) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007219) (lf 134703462809670) (lf 2007219) (lf 2007219)) (lf 12885426187))) (node (node (node (lf 13221798021) (lf 139646433312779) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 16643981370) (lf 4228243495) (lf 4228243495)) (node (lf 48933972287513) (lf 1144030862041235540) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 7969849211738563002400) (lf 3211529) (lf 3211529))) (node (node (lf 1220755) (lf 9371900836136794882072) (lf 1220755) (lf 1220755)) (node (lf 1581121) (lf 8043645207327418089526) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 137998105182220) (lf 15101321435) (lf 15101321435)) (node (lf 3195205) (lf 882809985938522174) (lf 3195205) (lf 3195205))) (node (node (lf 14698143899) (lf 954875276826345512) (lf 14698143899) (lf 14698143899)) (node (lf 15503843527) (lf 1026937269984591930) (lf 15503843527) (lf 15503843527)) (node (lf 13208400238713586335782) (lf 137999850012710) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3375481)) (node (node (lf 2885984291) (lf 8486367059599694495788) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 954873079279550536) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 7305631303900850290696) (lf 2007269) (lf 2007269)) (lf 16643981323))) (node (node (node (lf 109961364447364) (lf 9150359763266782461976) (lf 109961364447364) (lf 109961364447364)) (node (lf 101717107957927) (lf 125357748158536) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564270233) (lf 1117015860944126048) (lf 14564270233) (lf 14564270233)) (node (lf 3195157) (lf 101166076461092) (lf 3195157) (lf 3195157))) (node (node (lf 14295408773) (lf 1026915279751708712) (lf 14295408773) (lf 14295408773)) (node (lf 13356277955) (lf 918834386655871030) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 138001058578458) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 972885278631592004) (lf 3211601) (lf 3211601))) (node (node (lf 12684796045) (lf 1026943867054456872) (lf 12684796045) (lf 12684796045)) (node (lf 48933166948361) (lf 136347495776314) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738601) (lf 134702926594110) (lf 66527500738601) (lf 66527500738601)) (lf 3359103)) (node (node (lf 125905692565667) (lf 8486421102795223040044) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396644407632502259728) (lf 9150620998433449492552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023655) (lf 8191237149027105013768) (lf 2023655) (lf 2023655)) (lf 125351036928011)))) (node (node (node (node (lf 1204357) (lf 981896878281670732) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 9371972904725949218860) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762974726248130400632852) (lf 1008918473831350348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007725) (lf 7231979437793722482700) (lf 1007725) (lf 1007725))) (node (node (lf 7527046280383705464964) (lf 900803493190123544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638576115739) (lf 123159932829786) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066955) (lf 1130507969201946632) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 855775195645329446) (lf 3309863) (lf 3309863))) (node (node (lf 10268876937) (lf 954863182198259752) (lf 10268876937) (lf 10268876937)) (node (lf 117111747289283) (lf 9371972910223507357750) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958062240) (lf 1103500666699710496) (lf 123709958062240) (lf 123709958062240)) (lf 3244383)) (node (node (lf 12819095707) (lf 123156845821996) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455107) (lf 9150539929242110165056) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 1130525565012131902) (lf 974947) (lf 974947)) (lf 9329000488))) (node (node (node (lf 4630618117) (lf 119853881704459) (lf 4630618117) (lf 4630618117)) (node (lf 1351139264859291684) (lf 12214681654) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 2023641) (lf 9371927890719907987540) (lf 2023641) (lf 2023641)) (node (lf 3162371) (lf 972878684917268506) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 900803495471939608) (lf 5435957261) (lf 5435957261)) (node (lf 69823216705567) (lf 136354877866086) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853205) (lf 1130491476795719692) (lf 14832853205) (lf 14832853205)) (node (lf 3440955) (lf 107764488208452) (lf 3440955) (lf 3440955))) (node (node (lf 119307817394313) (lf 900825483422728232) (lf 119307817394313) (lf 119307817394313)) (node (lf 8412670170696942895236) (lf 109958276907066) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280612) (lf 137999715794980) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424615)) (node (node (lf 123705863954585) (lf 918828887084318764) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535388872717) (lf 9372062987713613070400) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 1130525565817438282) (lf 2023603) (lf 2023603)) (lf 13690830859))) (node (node (node (lf 1122313) (lf 900803493189976088) (lf 1122313) (lf 1122313)) (node (lf 1581201) (lf 116561118134336) (lf 1581201) (lf 1581201)) (node (lf 66526963769369) (lf 1008926170412744794) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 972865486348484640) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 9371954879332323426328) (lf 1269907) (lf 1269907)) (node (lf 21475368992) (lf 7527172402059630149686) (lf 21475368992) (lf 21475368992)) (node (lf 17114603743) (lf 134699570495500) (lf 17114603743) (lf 17114603743)) (node (lf 3162439) (lf 891817185193279550) (lf 3162439) (lf 3162439))) (node (node (lf 10805797005) (lf 1035940071326973992) (lf 10805797005) (lf 10805797005)) (node (lf 48933166964805) (lf 1026940568519524410) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 137999850209318) (lf 16577781959) (lf 16577781959)) (lf 3473785)) (node (node (lf 12013838499) (lf 7527172396562072010796) (lf 12013838499) (lf 12013838499)) (node (lf 6375989319) (lf 8486484168583169130568) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 738665112659066888) (lf 8121147495) (lf 8121147495)) (lf 954863185889493046))) (node (node (node (lf 221195) (lf 105563317338136) (lf 221195) (lf 221195)) (node (lf 12416639143) (lf 139651399532616) (lf 12416639143) (lf 12416639143)) (node (lf 123709622493337) (lf 1117018059967381604) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490073) (lf 7969849213937586257956) (lf 3490073) (lf 3490073))) (node (node (lf 1302681) (lf 12214255656) (lf 1302681) (lf 1302681)) (node (lf 13624729795) (lf 8265096208204882935862) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 1130514567479771162) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375445) (lf 118754235842640) (lf 3375445) (lf 3375445))) (node (node (lf 990895282853200020) (lf 1035953265466703912) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 57729796874249) (lf 8265042170506912530496) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355992207901063921706) (lf 134703463465030) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3473791)) (node (node (lf 125355399856260) (lf 8043735273822407524396) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698586323) (lf 9372062992111659581512) (lf 14698586323) (lf 14698586323)) (node (lf 66528440295513) (lf 891787499989942280) (lf 66528440295513) (lf 66528440295513)) (lf 136348770959418)))) (node (node (node (node (lf 1335435) (lf 1117004867103031372) (lf 1335435) (lf 1335435)) (node (lf 1333122667058069512) (lf 1116987273641803820) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 119311307415701) (lf 1026932872340865100) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056381) (lf 828753600833699860) (lf 2056381) (lf 2056381))) (node (node (lf 647199) (lf 1143997876692008984) (lf 647199) (lf 647199)) (node (lf 11585104751532957909018) (lf 136354072559706) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029675162) (lf 1130512367248523272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195179) (lf 972878685991010346) (lf 3195179) (lf 3195179))) (node (node (lf 12416458905) (lf 100062672109608) (lf 12416458905) (lf 12416458905)) (node (lf 125907840344261) (lf 954868679756480570) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 1103473179177041956) (lf 7181475939) (lf 7181475939)) (lf 3440993)) (node (node (lf 14966841503) (lf 136350985551916) (lf 14966841503) (lf 14966841503)) (node (lf 8043708269824413548682) (lf 9150566950839874437184) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007699) (lf 134703328395332) (lf 1007699) (lf 1007699)) (lf 94561892663303))) (node (node (node (lf 10000343173) (lf 1026943869671735392) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 13422362682) (lf 11611234445) (lf 11611234445)) (node (lf 1827015) (lf 9371954912317672259668) (lf 1827015) (lf 1827015)) (node (lf 3318163) (lf 972862188887408666) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 8486421091800106762264) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117047) (lf 139654620758136) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305037) (lf 1130496974353940492) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 108864000032838) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 918844280247222312) (lf 1269787) (lf 1269787)) (node (lf 56630151028807) (lf 981896874993221690) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909316706469) (lf 134701181108260) (lf 125909316706469) (lf 125909316706469)) (lf 3441003)) (node (node (lf 12953329809) (lf 94565114003500) (lf 12953329809) (lf 12953329809)) (node (lf 121509793800333) (lf 8486421118188385828936) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 138003608223824) (lf 1859795) (lf 1859795)) (lf 14630469643))) (node (node (node (lf 79791760533807327459983364) (lf 1026904284635398168) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959840787) (lf 126456722931776) (lf 3959840787) (lf 3959840787)) (node (lf 15101272277) (lf 9371981937213971415130) (lf 15101272277) (lf 15101272277)) (node (lf 3326221) (lf 828753601907441700) (lf 3326221) (lf 3326221))) (node (node (lf 1243006692703223812) (lf 9371981900930087698456) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953575585) (lf 8412616117599299239990) (lf 12953575585) (lf 12953575585)) (node (lf 14967070927) (lf 1103472078591655956) (lf 14967070927) (lf 14967070927)) (node (lf 3342663) (lf 999903577189777470) (lf 3342663) (lf 3342663))) (node (node (lf 12684845205) (lf 116555346772008) (lf 12684845205) (lf 12684845205)) (node (lf 57729796874311) (lf 1035951066443415610) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108012517094375590) (lf 1130511270018580522) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3219847)) (node (node (lf 15235080355) (lf 8486403088396713525292) (lf 15235080355) (lf 15235080355)) (node (lf 14966972615) (lf 8486511190180933402696) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 891813890416492552) (lf 7986798647) (lf 7986798647)) (lf 1116992772475125814))) (node (node (node (lf 1269899) (lf 119856968712216) (lf 1269899) (lf 1269899)) (node (lf 16577454263) (lf 125358016593996) (lf 16577454263) (lf 16577454263)) (node (lf 123709622395033) (lf 1130480481410842632) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244315) (lf 828755801064947750) (lf 3244315) (lf 3244315))) (node (node (lf 1499283) (lf 13690830888) (lf 1499283) (lf 1499283)) (node (lf 1613893) (lf 9371900852629469298742) (lf 1613893) (lf 1613893)) (node (lf 53332555800609) (lf 1103472079396962336) (lf 53332555800609) (lf 53332555800609)) (lf 3490133)) (node (node (lf 1302559) (lf 1117019159478976552) (lf 1302559) (lf 1302559)) (node (lf 119310502125705) (lf 7822338327135587500096) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742797) (lf 16845832272) (lf 7315742797) (lf 7315742797)) (lf 10201686040)) (node (node (lf 56628003282983) (lf 954857686116761644) (lf 56628003282983) (lf 56628003282983)) (node (lf 1728707) (lf 8486457149184428113996) (lf 1728707) (lf 1728707)) (node (lf 1693419988130267224) (lf 972852293282758664) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 954868683447631936))))) (node (node (node (node (node (lf 286725) (lf 918844280247222283) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 9371927868729675431980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972369429) (lf 8412697194487219961932) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 828753600296828940) (lf 2056315) (lf 2056315))) (node (node (lf 9887797105876965343236) (lf 136349643374616) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136902151184537) (lf 119860995244116) (lf 136902151184537) (lf 136902151184537)) (node (lf 52233044189259) (lf 1130491476527284232) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211553) (lf 101166210482214) (lf 3211553) (lf 3211553))) (node (node (lf 48930482233365) (lf 15435874344) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042086981) (lf 9371927874227233570870) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944727638820388896) (lf 138001058627616) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359067)) (node (node (lf 6375596059) (lf 100067101294636) (lf 6375596059) (lf 6375596059)) (node (lf 972888033719779464) (lf 918839884214009920) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2089191) (lf 16443179112) (lf 2089191) (lf 2089191)) (lf 3892641799))) (node (node (node (lf 873787397950750852) (lf 116555346771979) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884532267570048622602) (lf 109963377180726) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834291348) (lf 1117004865827848268) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089087) (lf 7231979442191768993812) (lf 2089087) (lf 2089087))) (node (node (lf 1302667) (lf 864774698452910104) (lf 1302667) (lf 1302667)) (node (lf 1548461) (lf 136354475212896) (lf 1548461) (lf 1548461)) (node (lf 6510321755) (lf 1130522262853320712) (lf 6510321755) (lf 6510321755)) (node (lf 3522861) (lf 882809992917844030) (lf 3522861) (lf 3522861))) (node (node (lf 88520954912905) (lf 116553870164008) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377247941) (lf 1144019866924613690) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 1103486373316771876) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 53330676293657) (lf 7527091331768779194412) (lf 53330676293657) (lf 53330676293657)) (node (lf 1679437) (lf 8486529200181396406336) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 134703462613062) (lf 2056437) (lf 2056437)) (lf 1116987274916986924))) (node (node (node (lf 13221601413) (lf 1144039658134208523) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 15301640250) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526963769429) (lf 9150621005030519259220) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 972878685319921696) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 8486457120597125791768) (lf 1319057) (lf 1319057)) (node (lf 139650863194270) (lf 1035927976698921014) (lf 139650863194270) (lf 139650863194270)) (node (lf 1826911) (lf 1130512367516958732) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 118759604682840) (lf 3522881) (lf 3522881))) (node (node (lf 10404369013426501148682) (lf 1035937872303685672) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13893181639) (lf 1117004865827602490) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 1130507971215212582) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 8265006124671624741008) (lf 8043645201829859950636) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 120960037978252) (lf 8265096218100487585864) (lf 120960037978252) (lf 120960037978252)) (node (lf 958565) (lf 134705073422430) (lf 958565) (lf 958565)) (lf 15435874315))) (node (node (node (lf 83572548509828) (lf 7379472332187444281368) (lf 83572548509828) (lf 83572548509828)) (node (lf 11437512784544503578662) (lf 116561655005256) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 9150612004428334268512) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 101166076264484) (lf 3293455) (lf 3293455))) (node (node (lf 10268876933) (lf 954857684640038952) (lf 10268876933) (lf 10268876933)) (node (lf 4765294659) (lf 8265060179407863906358) (lf 4765294659) (lf 4765294659)) (node (lf 17114587343) (lf 1130494776270176282) (lf 17114587343) (lf 17114587343)) (node (lf 3457357) (lf 7969885260326791331908) (lf 3457357) (lf 3457357))) (node (node (lf 14832378005) (lf 1035947767908483112) (lf 14832378005) (lf 14832378005)) (node (lf 57729796874309) (lf 1144039658134208570) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 1130525563669954602) (lf 66527500754985) (lf 66527500754985)) (lf 3473789)) (node (node (lf 55528357437477) (lf 8043699245025388494892) (lf 55528357437477) (lf 55528357437477)) (node (lf 101553310987325458780586000) (lf 9150611991234194735176) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 7305793433487435923464) (lf 17114783975) (lf 17114783975)) (lf 123151745236999)))) (node (node (node (node (lf 548899) (lf 109958276907019) (lf 548899) (lf 548899)) (node (lf 126456052375714) (lf 9371954890327439704108) (lf 126456052375714) (lf 126456052375714)) (node (lf 51133264076821) (lf 9371927886321861476428) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007675) (lf 855785093665898508) (lf 1007675) (lf 1007675))) (node (node (lf 11610988677) (lf 8486322012608304431128) (lf 11610988677) (lf 11610988677)) (node (lf 136351858475160) (lf 14227947604) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584825608357357961242) (lf 1130496974085505032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195173) (lf 7231979452087373643814) (lf 3195173) (lf 3195173))) (node (node (lf 1261056276323049480) (lf 100059450884136) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 112713432342723) (lf 9371954895824997842998) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709958095064) (lf 1130514567882424352) (lf 123709958095064) (lf 123709958095064)) (lf 3490139)) (node (node (lf 12819112095) (lf 112161729380396) (lf 12819112095) (lf 12819112095)) (node (lf 58829979623499) (lf 8265096213702441074752) (lf 58829979623499) (lf 58829979623499)) (node (lf 17047535822) (lf 1130514569895690302) (lf 17047535822) (lf 17047535822)) (lf 119856096297000))) (node (node (node (lf 4630585349) (lf 1008926172627337306) (lf 4630585349) (lf 4630585349)) (node (lf 11476942986) (lf 123157516910646) (lf 11476942986) (lf 11476942986)) (node (lf 1827033) (lf 8412697198885266473044) (lf 1827033) (lf 1827033)) (node (lf 1720444884831944766) (lf 828753601236353050) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1187857) (lf 8043681219631762702360) (lf 1187857) (lf 1187857)) (node (lf 69823350956087) (lf 136354743648356) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 1103463281961631756) (lf 6510321741) (lf 6510321741)) (node (lf 3522871) (lf 972881985465417790) (lf 3522871) (lf 3522871))) (node (node (lf 119307280490633) (lf 7114014760) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670172896167502018) (lf 1008916274136809530) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162520133) (lf 1103492970386636836) (lf 59930162520133) (lf 59930162520133)) (lf 3539301)) (node (node (lf 10805829785) (lf 9371765739143089799212) (lf 10805829785) (lf 10805829785)) (node (lf 59928551710789) (lf 9371981922920320254016) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056439) (lf 138001997692998) (lf 2056439) (lf 2056439)) (lf 12886040640))) (node (node (node (lf 73735) (lf 10200875032) (lf 73735) (lf 73735)) (node (lf 12953428113) (lf 17046683706) (lf 12953428113) (lf 12953428113)) (node (lf 66526426865689) (lf 9372062998708729348180) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 8191210140623480274976) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 8412724187497681911832) (lf 10403094675) (lf 10403094675)) (node (lf 21475369022) (lf 8412580088802280210486) (lf 21475369022) (lf 21475369022)) (node (lf 123710025195727) (lf 1103500665357533196) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227973) (lf 7969876249829001691198) (lf 3227973) (lf 3227973))) (node (node (lf 14698111123) (lf 981896874993221672) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177416278210) (lf 1117009263874179130) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15504007367) (lf 1103500667102363686) (lf 15504007367) (lf 15504007367)) (lf 3408249)) (node (node (lf 2886000675) (lf 864785693569187884) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 9150539933640156676168) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 720650712538939400) (lf 2007253) (lf 2007253)) (lf 16644137080))) (node (node (node (lf 109961364504713) (lf 9371720692151699734552) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416639155) (lf 126457259802696) (lf 12416639155) (lf 12416639155)) (node (lf 16711884953) (lf 9372063005305799114848) (lf 16711884953) (lf 16711884953)) (node (lf 3227925) (lf 7231979450987862016036) (lf 3227925) (lf 3227925))) (node (node (lf 954846693886673028) (lf 1035922479140667432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13624713411) (lf 9150503894947532996662) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051161) (lf 1130507970409906202) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244369) (lf 972886377069412422) (lf 3244369) (lf 3244369))) (node (node (lf 14832279693) (lf 1035951066443415592) (lf 14832279693) (lf 14832279693)) (node (lf 57729259970569) (lf 1144050653250650170) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139051561) (lf 138001461477438) (lf 57731139051561) (lf 57731139051561)) (lf 3383707)) (node (node (lf 125905692565637) (lf 918828889097732140) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728595) (lf 9371981927318366765128) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 882780300735184904) (lf 16577781943) (lf 16577781943)) (lf 126453166161978)))) (node (node (node (node (lf 1335429) (lf 1008918476045942860) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 1035922479409578028) (lf 57727112241161) (lf 57727112241161)) (node (lf 102762974726248130400518164) (lf 9150593979034708475980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 893021) (lf 855760901994168332) (lf 893021) (lf 893021))) (node (node (lf 253969) (lf 954846689523875864) (lf 253969) (lf 253969)) (node (lf 34638576050203) (lf 125358956118106) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 1103489669972656136) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408169) (lf 972868785957175334) (lf 3408169) (lf 3408169))) (node (node (lf 12416393365) (lf 981884780365135912) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 9371981917422762115126) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709823844512) (lf 1130525562998865952) (lf 123709823844512) (lf 123709823844512)) (lf 3277151)) (node (node (lf 14966579355) (lf 125355869110316) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 9371900858127027437632) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 134702925938750) (lf 974931) (lf 974931)) (lf 136348770959400))) (node (node (node (lf 4630683653) (lf 1117012563684425818) (lf 4630683653) (lf 4630683653)) (node (lf 1351139264859242508) (lf 136351656640566) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14967005383) (lf 8412724220483030745172) (lf 14967005383) (lf 14967005383)) (node (lf 3187075) (lf 101165405372442) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 9150485864056349065240) (lf 2214731785) (lf 2214731785)) (node (lf 96111964126363120197550110) (lf 139653412798566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853197) (lf 1103472078054785036) (lf 14832853197) (lf 14832853197)) (node (lf 3473723) (lf 972885284000301124) (lf 3473723) (lf 3473723))) (node (node (lf 119309428072601) (lf 1026926274868150312) (lf 119309428072601) (lf 119309428072601)) (node (lf 8412670172895966150788) (lf 1117002666804314170) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678058756990325784612) (lf 1103500666968145956) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3457383)) (node (node (lf 10805780625) (lf 981879282807029804) (lf 10805780625) (lf 10805780625)) (node (lf 100344827939109294114947140) (lf 7822338331533634011208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056419) (lf 134703731245130) (lf 2056419) (lf 2056419)) (lf 13691347020))) (node (node (node (lf 22541666230281) (lf 918817891967893528) (lf 22541666230281) (lf 22541666230281)) (node (lf 12886311056) (lf 119859653066816) (lf 12886311056) (lf 12886311056)) (node (lf 66526426767385) (lf 9150593986731289870426) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 87967910199328) (lf 3178765) (lf 3178765))) (node (node (lf 1466515) (lf 8486529178191163850776) (lf 1466515) (lf 1466515)) (node (lf 12953575613) (lf 7822320307239519846454) (lf 12953575613) (lf 12953575613)) (node (lf 15101321375) (lf 137998105378828) (lf 15101321375) (lf 15101321375)) (node (lf 3211591) (lf 891817186803892286) (lf 3211591) (lf 3211591))) (node (node (lf 12684894363) (lf 1008922871206674472) (lf 12684894363) (lf 12684894363)) (node (lf 57729259987013) (lf 1117012562409111610) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 134702523826218) (lf 16577781927) (lf 16577781927)) (lf 3506553)) (node (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 13893198023) (lf 981894677043822664) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 828753600028393480) (lf 8121147447) (lf 8121147447)) (lf 1008906381418037302))) (node (node (node (lf 352267) (lf 109961363914776) (lf 352267) (lf 352267)) (node (lf 12819292339) (lf 116561923440716) (lf 12819292339) (lf 12819292339)) (node (lf 136903762026697) (lf 1144039658134257764) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522841) (lf 855774096133701668) (lf 3522841) (lf 3522841))) (node (node (lf 1499289) (lf 475176) (lf 1499289) (lf 1499289)) (node (lf 14161633475) (lf 8412670160794827784246) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 137999044706330) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391829) (lf 122052770775120) (lf 3391829) (lf 3391829))) (node (node (lf 990895282853200012) (lf 1117018059967332392) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 57730333745161) (lf 8412616123096857378880) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288167125515646877738) (lf 138001998348358) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506559)) (node (node (lf 1026915284114751620) (lf 8265096202707324796972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916739) (lf 8043735291414593568844) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 909801898499457032) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 139647305891898)))) (node (node (node (node (lf 1597579) (lf 1144026464867303500) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1144008871808679980) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406084) (lf 9150611993433217990732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007261) (lf 7010510426915794632724) (lf 2007261) (lf 2007261))) (node (node (lf 81605370723245044590002182) (lf 7379562404179991855128) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11585104751532957843482) (lf 139652607492186) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956933029609626) (lf 1130514566271811592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244331) (lf 101166479114282) (lf 3244331) (lf 3244331))) (node (node (lf 14563942553) (lf 1116992771199516712) (lf 14563942553) (lf 14563942553)) (node (lf 112713432342661) (lf 981890277923356730) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 1103475378200330276) (lf 7181492323) (lf 7181492323)) (lf 3490145)) (node (node (lf 1318945) (lf 139649520484396) (lf 1318945) (lf 1318945)) (node (lf 927853687049044106) (lf 9371927879724791709760) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 1103500669115629636) (lf 811091) (lf 811091)) (lf 864785695783780396))) (node (node (node (lf 11074084997) (lf 123152416636939) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 13690830906) (lf 95119232770189) (lf 95119232770189)) (node (lf 2023647) (lf 8486529211176512684116) (lf 2023647) (lf 2023647)) (node (lf 3326211) (lf 828752502127362080) (lf 3326211) (lf 3326211))) (node (node (lf 10805715085) (lf 918817893981454360) (lf 10805715085) (lf 10805715085)) (node (lf 140200686117023) (lf 900819985864540214) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843421) (lf 134702523580428) (lf 1843421) (lf 1843421)) (node (lf 3375425) (lf 972888582535184458) (lf 3375425) (lf 3375425))) (node (node (lf 50031738740763) (lf 954873077803057192) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027628456416746422278) (lf 1008918473160097850) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 134155788370116) (lf 137999715991588) (lf 134155788370116) (lf 134155788370116)) (lf 3457387)) (node (node (lf 15100813457) (lf 1144008871808286764) (lf 15100813457) (lf 15100813457)) (node (lf 120960038027460) (lf 918844282260521032) (lf 120960038027460) (lf 120960038027460)) (node (lf 1859763) (lf 16442523728) (lf 1859763) (lf 1859763)) (lf 14630871130))) (node (node (node (lf 79791760605864921497911300) (lf 1035911484024356888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388643) (lf 12885770304) (lf 12282388643) (lf 12282388643)) (node (lf 14564368585) (lf 1144034160576118874) (lf 14564368585) (lf 14564368585)) (node (lf 3162383) (lf 7010510435711887654948) (lf 3162383) (lf 3162383))) (node (node (lf 10182981044251920580612) (lf 11543085096) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953559201) (lf 9150485880549023481910) (lf 12953559201) (lf 12953559201)) (node (lf 17114587355) (lf 134702523645972) (lf 17114587355) (lf 17114587355)) (node (lf 3162443) (lf 104460584615998) (lf 3162443) (lf 3162443))) (node (node (lf 12684845197) (lf 1117009263874179112) (lf 12684845197) (lf 12684845197)) (node (lf 44535120453641) (lf 123152416636986) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 1130512369530224682) (lf 66527500755045) (lf 66527500755045)) (lf 3375485)) (node (node (lf 12013887651) (lf 900814490588217388) (lf 12013887651) (lf 12013887651)) (node (lf 1695943) (lf 9150593976835685220424) (lf 1695943) (lf 1695943)) (node (lf 17114800375) (lf 101164197216264) (lf 17114800375) (lf 17114800375)) (lf 109960491499578))) (node (node (node (lf 1400971) (lf 123155503644696) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925158) (lf 126457528238156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930329) (lf 1103463281693196296) (lf 136904298930329) (lf 136904298930329)) (node (lf 3277083) (lf 855785095410728998) (lf 3277083) (lf 3277083))) (node (node (lf 1499295) (lf 14227767336) (lf 1499295) (lf 1499295)) (node (lf 55531042021443) (lf 8265123229802647207990) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332555735073) (lf 1130493677161185312) (lf 53332555735073) (lf 53332555735073)) (lf 3539285)) (node (node (lf 2214846491) (lf 1144040757645852712) (lf 2214846491) (lf 2214846491)) (node (lf 119310502109321) (lf 8043699256020504772672) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742765) (lf 134704671424600) (lf 7315742765) (lf 7315742765)) (lf 900803497686532120)) (node (node (lf 56628540153895) (lf 9150539918246993887276) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728659) (lf 954875278302806092) (lf 1728659) (lf 1728659)) (node (lf 136905708437720) (lf 999873891047030792) (lf 136905708437720) (lf 136905708437720)) (lf 1008911878976176192))))) (node (node (node (node (node (lf 548869) (lf 918844284475113544) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 8412724198492798189612) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132995625029) (lf 8486484170782192386124) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040507) (lf 7010510422517748121612) (lf 1040507) (lf 1040507))) (node (node (lf 81000834017446539126980612) (lf 139648178307096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105565532897432) (lf 123159530176596) (lf 105565532897432) (lf 105565532897432)) (node (lf 51133398212635) (lf 1103472077786349576) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244321) (lf 972878685722574886) (lf 3244321) (lf 3244321))) (node (node (lf 48929945329673) (lf 868392) (lf 48929945329673) (lf 48929945329673)) (node (lf 97926090784102505085681668) (lf 8412724203990356328502) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212065) (lf 1130507970812559392) (lf 123710025212065) (lf 123710025212065)) (lf 3391835)) (node (node (lf 6375858207) (lf 11543199788) (lf 6375858207) (lf 6375858207)) (node (lf 118760746303624) (lf 9150503900445091135552) (lf 118760746303624) (lf 118760746303624)) (node (lf 1892559) (lf 16845832296) (lf 1892559) (lf 1892559)) (lf 109960491499560))) (node (node (node (lf 872488965) (lf 116557561544788) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 112162400469046) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564352199) (lf 1144026463994724428) (lf 14564352199) (lf 14564352199)) (node (lf 1720444884832141406) (lf 855765298430066708) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1695883) (lf 9371810764144247308312) (lf 1695883) (lf 1695883)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 1130525561388253192) (lf 6241869909) (lf 6241869909)) (node (lf 3359031) (lf 891817192172601406) (lf 3359031) (lf 3359031))) (node (node (lf 101715631349909) (lf 119852807700520) (lf 101715631349909) (lf 101715631349909)) (node (lf 117111747289221) (lf 918844280247222330) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 1103489671851704356) (lf 15504007331) (lf 15504007331)) (lf 3424613)) (node (node (lf 10625612834976808763408) (lf 8264961094718503436332) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 44535388921925) (lf 1026926275271098432) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 138001997496390) (lf 2007267) (lf 2007267)) (lf 475147))) (node (node (node (lf 11074183301) (lf 1144040758518464614) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 15435874362) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 9371981933915436531796) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 101165808025632) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 954846691000483864) (lf 1204243) (lf 1204243)) (node (lf 1144019871287656606) (lf 1116992771199549494) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825498701915) (lf 1103492968776024076) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 122058139566174) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 1117002666804314152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503794375) (lf 981901273039798330) (lf 15503794375) (lf 15503794375)) (node (lf 57731273252903) (lf 1130512369261789222) (lf 57731273252903) (lf 57731273252903)) (lf 3391859)) (node (node (lf 1335331) (lf 8265006130714777223212) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 8412670170690432434248) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 138003608305758) (lf 958549) (lf 958549)) (lf 15436177510))) (node (node (node (lf 900803498022609028) (lf 7822194189957278826520) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1396180759832092722) (lf 119860189937736) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 15101272217) (lf 9371972933313251541088) (lf 15101272217) (lf 15101272217)) (node (lf 3326223) (lf 972878685588357156) (lf 3326223) (lf 3326223))) (node (node (lf 14295441557) (lf 981879282806915112) (lf 14295441557) (lf 14295441557)) (node (lf 5033730115) (lf 8412634131997808754742) (lf 5033730115) (lf 5033730115)) (node (lf 17114587295) (lf 1130496975293464602) (lf 17114587295) (lf 17114587295)) (node (lf 3490125) (lf 891820485338775620) (lf 3490125) (lf 3490125))) (node (node (lf 12684894349) (lf 119853881704488) (lf 12684894349) (lf 12684894349)) (node (lf 44535120437257) (lf 126450951569466) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273269289) (lf 134701583761450) (lf 57731273269289) (lf 57731273269289)) (lf 3506557)) (node (node (lf 10773096719422698307588) (lf 8265060173910305767468) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12396576851988690042896) (lf 9371972920119112007752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089207) (lf 882780299124572168) (lf 2089207) (lf 2089207)) (lf 123154631229498)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144024264971190283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15436529831) (lf 1026915280154820652) (lf 15436529831) (lf 15436529831)) (node (lf 48933972254741) (lf 8412724216084984234060) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 972878683977744396) (lf 2089211) (lf 2089211))) (node (node (lf 13758472325) (lf 9371765728147973521432) (lf 13758472325) (lf 13758472325)) (node (lf 1116998273120780440) (lf 136353669906516) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 104576584825608357357895706) (lf 134702523547656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3309861) (lf 855775194034716710) (lf 3309861) (lf 3309861))) (node (node (lf 10330573015638421438472) (lf 864791188308672552) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 117111478853827) (lf 8486529194683838267446) (lf 117111478853827) (lf 117111478853827)) (node (lf 1013431976714764448) (lf 134700912476192) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162463)) (node (node (lf 14966595743) (lf 116559775957036) (lf 14966595743) (lf 14966595743)) (node (lf 58829979607107) (lf 8412670166292385923136) (lf 58829979607107) (lf 58829979607107)) (node (lf 974965) (lf 138001460625470) (lf 974965) (lf 974965)) (lf 125353654517800))) (node (node (node (lf 1409392645) (lf 1026940571136852058) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 125356540198966) (lf 1417261) (lf 1417261)) (node (lf 16577667271) (lf 8486484175180238897236) (lf 16577667271) (lf 16577667271)) (node (lf 17114587327) (lf 828755800259641370) (lf 17114587327) (lf 17114587327))) (node (node (lf 1140957193) (lf 8265042148516679974936) (lf 1140957193) (lf 1140957193)) (node (lf 69823216705591) (lf 139653278580836) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 1130488178260787212) (lf 6241820749) (lf 6241820749)) (node (lf 3359035) (lf 104465953521726) (lf 3359035) (lf 3359035))) (node (node (lf 119309428007061) (lf 136347495383080) (lf 119309428007061) (lf 119309428007061)) (node (lf 7822338331541218279556) (lf 1026930672914726970) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 1130514568150859812) (lf 57731139018789) (lf 57731139018789)) (lf 3359079)) (node (node (lf 12953329823) (lf 864785690750566444) (lf 12953329823) (lf 12953329823)) (node (lf 42336231399437) (lf 1116998268758081600) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 138002265931850) (lf 2023651) (lf 2023651)) (lf 13422362635))) (node (node (node (lf 319495) (lf 83566776352792) (lf 319495) (lf 319495)) (node (lf 1581229) (lf 109964048269376) (lf 1581229) (lf 1581229)) (node (lf 66526963769417) (lf 8412724223781565628506) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 891800692518862880) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 8486511163792654336024) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028256) (lf 8486367065097252634678) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862875) (lf 1103503963892465676) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260741) (lf 8191237178713918963774) (lf 3260741) (lf 3260741))) (node (node (lf 981871590588432522) (lf 1008918473160097832) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 1144030862041055290) (lf 1646665) (lf 1646665)) (node (lf 15504007335) (lf 1130525563401519142) (lf 15504007335) (lf 15504007335)) (lf 3424633)) (node (node (lf 11208532131) (lf 9150449846254446313516) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 9371900862525073948744) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 720650714149552136) (lf 2023543) (lf 2023543)) (lf 17046683659))) (node (node (node (lf 1138699) (lf 100065759117336) (lf 1138699) (lf 1138699)) (node (lf 105015777091751) (lf 13422641224) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493385) (lf 9150621013826612281444) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326229) (lf 7305766427282834440228) (lf 3326229) (lf 3326229))) (node (node (lf 12282175635) (lf 1116987273641295912) (lf 12282175635) (lf 12282175635)) (node (lf 14161584323) (lf 9371864823832450269238) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051153) (lf 1130511268944838682) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260753) (lf 108858631127110) (lf 3260753) (lf 3260753))) (node (node (lf 846764701211852940) (lf 1117015860944044072) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 57730333810761) (lf 7822320312737077985344) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500509225) (lf 134703329247300) (lf 66527500509225) (lf 66527500509225)) (lf 3408255)) (node (node (lf 94569074278532) (lf 9150503889449974857772) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 1117002666804592712) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 891787498379329544) (lf 2023607) (lf 2023607)) (lf 7114014731)))) (node (node (node (node (lf 1597573) (lf 112157300195339) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 9150620983040286703660) (lf 57727112224777) (lf 57727112224777)) (node (lf 117112149942421) (lf 9371954907919625748556) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711434936395595868) (lf 972854492306014220) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 647185) (lf 981868287690752024) (lf 647185) (lf 647185)) (node (lf 32439015923739) (lf 126458467762266) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 1130511267736879112) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 855785095679164458) (lf 3424553) (lf 3424553))) (node (node (lf 14563877013) (lf 1008906378532012072) (lf 14563877013) (lf 14563877013)) (node (lf 125908377182403) (lf 9372062982216054931510) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 134700912672800) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 1564831) (lf 126455380754476) (lf 1564831) (lf 1564831)) (node (lf 120410282221763) (lf 8265123235300205346880) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 138001460822078) (lf 974899) (lf 974899)) (lf 11543085067))) (node (node (node (lf 4630814725) (lf 1144034160575987723) (lf 4630814725) (lf 4630814725)) (node (lf 11611234469) (lf 139650191573046) (lf 11611234469) (lf 11611234469)) (node (lf 1827027) (lf 8486511196778003169364) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 855768596964950042) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 7822338305145354944536) (lf 5435957257) (lf 5435957257)) (node (lf 96114251522628260181950494) (lf 16643981418) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1810651) (lf 1103473177566429196) (lf 1810651) (lf 1810651)) (node (lf 3277119) (lf 107764488405060) (lf 3277119) (lf 3277119))) (node (node (lf 119309428007049) (lf 1035933474257109032) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412670172896167501956) (lf 1144024264971190330) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076771388835266596) (lf 1103503965503078436) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359083)) (node (node (lf 12953329817) (lf 1008900880973905964) (lf 12953329817) (lf 12953329817)) (node (lf 100344827939107644646129676) (lf 8043699260418551283784) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056403) (lf 138002266128458) (lf 2056403) (lf 2056403)) (lf 14227767307))) (node (node (node (lf 40134926082057) (lf 954846689523728408) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959873587) (lf 123158187999296) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210304249880) (lf 9371954915616207143002) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195149) (lf 972865487422292000) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 9150611964845915668504) (lf 1220629) (lf 1220629)) (node (lf 12953575609) (lf 8043681236124437119030) (lf 12953575609) (lf 12953575609)) (node (lf 140202833862863) (lf 1130488178797658132) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227975) (lf 909831583702794302) (lf 3227975) (lf 3227975))) (node (node (lf 14832378011) (lf 1026937269984591912) (lf 14832378011) (lf 14832378011)) (node (lf 40136939708425) (lf 1144034160575987770) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 138001058709546) (lf 15503777959) (lf 15503777959)) (lf 3539321)) (node (node (lf 11476983971) (lf 8265042159511796252716) (lf 11476983971) (lf 11476983971)) (node (lf 14966972619) (lf 9150566955237920948296) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 855785093397463048) (lf 8523800679) (lf 8523800679)) (lf 1026920777309929483))) (node (node (node (lf 614411) (lf 112160387203096) (lf 614411) (lf 614411)) (node (lf 12282388647) (lf 119860458373196) (lf 12282388647) (lf 12282388647)) (node (lf 119311307448473) (lf 9372063008604333998182) (lf 119311307448473) (lf 119311307448473)) (node (lf 3162395) (lf 882795693897973796) (lf 3162395) (lf 3162395))) (node (node (lf 12282224787) (lf 12885426216) (lf 12282224787) (lf 12282224787)) (node (lf 15235375299) (lf 8486457137089800208438) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 1130525562596212762) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424597) (lf 999917871512141912) (lf 3424597) (lf 3424597))) (node (node (lf 990895282450497676) (lf 1144039658134208552) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 119310502125765) (lf 9150485886046581620800) (lf 119310502125765) (lf 119310502125765)) (node (lf 13355992207350703931434) (lf 138002266783818) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3539327)) (node (node (lf 125355869642884) (lf 8412670155297269645356) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 972852292208951304) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 900825487919087680)))) (node (node (node (node (lf 1335443) (lf 981901276328181844) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 9372062976718496792620) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834406036) (lf 9371972922318135263308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007229) (lf 855785094202769428) (lf 2007229) (lf 2007229))) (node (node (lf 1187979) (lf 7822284261949826400280) (lf 1187979) (lf 1187979)) (node (lf 11585104749883086422042) (lf 125359358771296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224362949183415074970) (lf 134699301863432) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326251) (lf 909820590197129258) (lf 3326251) (lf 3326251))) (node (node (lf 12416393353) (lf 1144014369366392872) (lf 12416393353) (lf 12416393353)) (node (lf 125908377215173) (lf 1026926274868150330) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 1130496975964553252) (lf 15504023779) (lf 15504023779)) (lf 3514795)) (node (node (lf 35736342749209) (lf 819749694074175532) (lf 35736342749209) (lf 35736342749209)) (node (lf 981897982156300426) (lf 8412724209487914467392) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 1130525565414785092) (lf 811059) (lf 811059)) (lf 918828891312324652))) (node (node (node (lf 13221568645) (lf 123154631311456) (lf 13221568645) (lf 13221568645)) (node (lf 12684992677) (lf 14227767354) (lf 12684992677) (lf 12684992677)) (node (lf 1108007568621060294) (lf 1026937270387376212) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3350935) (lf 828753601639006240) (lf 3350935) (lf 3350935))) (node (node (lf 1187981) (lf 9150503878454858579992) (lf 1187981) (lf 1187981)) (node (lf 140200551833759) (lf 981884780365168694) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 138001058463756) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 111063023288394) (lf 3408193) (lf 3408193))) (node (node (lf 50031738707987) (lf 981894675969933352) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217785703672605851654) (lf 1026932871938015290) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155788370084) (lf 1130496976098770982) (lf 134155788370084) (lf 134155788370084)) (lf 3506539)) (node (node (lf 15101075617) (lf 7379562415175108132908) (lf 15101075617) (lf 15101075617)) (node (lf 112713499443340) (lf 9150503904843137646664) (lf 112713499443340) (lf 112713499443340)) (node (lf 1728691) (lf 16845176912) (lf 1728691) (lf 1728691)) (lf 15033524320))) (node (node (node (lf 79791760605869320014209030) (lf 83569997578264) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 9372063002007264231514) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 7453250307880231714852) (lf 3211535) (lf 3211535))) (node (node (lf 10268876947) (lf 819749693805658152) (lf 10268876947) (lf 10268876947)) (node (lf 12953526433) (lf 9371846809433940754486) (lf 12953526433) (lf 12953526433)) (node (lf 14967070879) (lf 1130491477735243802) (lf 14967070879) (lf 14967070879)) (node (lf 3195211) (lf 8191327250706466537534) (lf 3195211) (lf 3195211))) (node (node (lf 14832328845) (lf 1144030862041055272) (lf 14832328845) (lf 14832328845)) (node (lf 48933166964745) (lf 1117015860944044090) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498697) (lf 1130514568553513002) (lf 57731273498697) (lf 57731273498697)) (lf 3391869)) (node (node (lf 15235113123) (lf 9150485875051465343020) (lf 15235113123) (lf 15235113123)) (node (lf 1827023) (lf 9371954905720602493000) (lf 1827023) (lf 1827023)) (node (lf 16712130791) (lf 972878683709308936) (lf 16712130791) (lf 16712130791)) (lf 112159514787898))) (node (node (node (lf 1663115) (lf 125354526933016) (lf 1663115) (lf 1663115)) (node (lf 106115288719513) (lf 13691076684) (lf 106115288719513) (lf 106115288719513)) (node (lf 136903761928345) (lf 1130484879457419272) (lf 136903761928345) (lf 136903761928345)) (node (lf 3293467) (lf 882806693175001126) (lf 3293467) (lf 3293467))) (node (node (lf 100066162573458) (lf 14630469672) (lf 100066162573458) (lf 100066162573458)) (node (lf 46734412161093) (lf 8412697182392592056374) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 1130494776672829472) (lf 53332287299617) (lf 53332287299617)) (lf 3178841)) (node (node (lf 4228128799) (lf 136347495776296) (lf 4228128799) (lf 4228128799)) (node (lf 118760746303684) (lf 8265060184905422045248) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315693645) (lf 138003206307928) (lf 7315693645) (lf 7315693645)) (lf 1143997876691730443)) (node (node (lf 88858040197222780681601030) (lf 9371900847131911159852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698569923) (lf 9150539935839179931724) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437688) (lf 6272586616372495335436) (lf 136905708437688) (lf 136905708437688)) (lf 1035933476740448320))))))
set_option maxRecDepth 524288 in
private def p32647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2e308860f15962e741578b1ca0e30a5415a5011814a071c0e69010a0df155c2c64fed8c223fb2836c0b520d702dc688506989ee0faa833c09104893f667ec8d64960b18443078b0505562afa832cd0d1e92342a831d0531ad1418610a8d969e8f0f441e683d31e8e3632829c1d120a51ae60c180730d711b363a486cca0bf1aec36d505d80f208ec11446b9856a050433fc6b90e2e19fa7f2cfe5013908f6021823d03a207ba7ddc295013a3eec0a0505b85be0a42795c09d07d63cac32e505980fa40ba82bd02d05a5415605f8254a0a701f411b822aa0a33fc40d3504f824e0a42826c04d015e020c02d904b8c9a1962824c2950445411e03a8222a08b07dc66b50438556292280dc5c32035410630d861904aa028405f8f659f2203340bc46979eca1a5a815c2ab059940662da85a50a7d1ac63b086b099af406466b902b207f00ec061903d82260192815d02b190140ee36b833ea057241c8158f6d04e633aa81cc6f1206f1aec32d5035804e00ac657903399c640c605f824104a9406680c8ceb0236186c30c80d702e5406680c8ceaa05b1d3c3605019a0323db43078a4915722974155827119d940ae672821519f140667b6890719d60a0455b902b203233e2815d02d20563202817c1d7045940ae8158f4aa05b33ac441810305be337a815c0d70c3618640218176a05317dc813c6170e9a1d843af50258b5a16dc08e843e9edb28cc5248f6d0c1e0abc55c5023836e0b82810cf4f0a053db67b68a48a03f06e428a501d8c1e0b5c1614f6d9eda28ca80dc5d10bed1c1e3b087069edb3db480e860520361aa280ec2570bb2099a80dc7610d62402a80cc5a50b6a15ac29f8aaa9edb183c55c46af9eda1aba3a7c7510e9d405e0fb8ceca02b07dc67546f58ec21bd2809c3a31b1940461168d58a01f15745b14f73859a3dcc357500d8aba3c420fbc19103ed402e12b82af05351dae3b6876b1f0119ae335875b0c954026060811900c93c9e7938c80a00f0f7c274500585d2003a7f6c3d307a23fb2801c60f032e09c41645001819a3eca7ffc1cf03dd3ff614182c29ff7065c13880fe9ff302ec0324ff78c22357c7a48d5c9feb1d243484ff3823e01927f8c6870c9b1d243264fef8c2232747a48c9a9fdb35247a48d469fd71db43574fe981520b227a3c6111e92369a789c03b1e8d195e3ad86568c8f168430b8f130e8918ae323862a9fcf369c21d8dba9fcb19743ac86549fc701140494fe18c3618647e580670232044c0b94fcb8c36186401c803b02ed18fe36d809d0c7e199a31cc661013918d604e865d0cc218d431c86490dae3f2c02e4fdf813a0cfc3308fdd8e921b5a7edc04f00a2351a7ecc1c704593f5e0e682009fab0ba41a14fd3803e08b20fbc07b03ed3f467a48da89f9f33c47a48cf29f9b00ec0324fcb800e0cfa7e4c07300ea339a33ec7410cf93f1e30782d704de0b0a7dec4891f793f163ad86789f8704040d34fc18eb21b4a7dfc09d0cc218e436b833c9f7b050c04e8fbb8cf21d6c32f4fb9831a183c7dbc2db05893ed605082549f67064c7c84fb1819603fa342c6851f5f1d6c3354fab80fa08a279fc07f1e7d1ce601c80648d271dbc332c7610e7118ee349809d0c7619920fbc6111f5507c60f8801503ed3eb603d8faa83ff07340ff4fab81a6053a7d4c12b02e53e9e05082c89f4b073c1044fa3839e082a7d0c03f00d13e7e2e886291f3b3c142fa4f9b802e3e6601181ee9f2f175c7cac6290c8f1dac323875d8eba185a7c9c6190b6e169418f841c9f2318447c7c07b029d3c1e2e88f069f1b183c2c68f8b81520b12356c5cd063212fc20e46458c8a1ab27c4c5cd08be18020ecc1d903b617027a9c2a309863d4a7c3c08b07893e1617d83c49f07174c2b185f49f0317447b34f5d9eba1aba320c74f0c823dfe36082cc9efb09740124f7b8bc6172414086009ef317bc2fe4f778b920a0c3004f7583aa00927b9c6470d793dc62ec862a9edf06941674f6d8c8e1af416746a78eda1a9a7b5c5010dea1d8438c4f698b9a0fc423084c101ce107a7b3c6070c553d9632086c09ec713043114f6186920be22fcc5c30bf11bde25a86228ce71d4437b46438c8619ca7afc6f30e0b1db43824f5d8eda1d2a7adc0c504a917f62e485fc9eb306fc28a4f578c821aac1334f5584a602aa7a9c1bb011605d278dc5b50b4e3c6a7a8c2a30c453d3e3a787510e3514f62e5853c9e9b004c010832e9e97030c0324f2985e63ca27a4c07f07aa0bcc1d14f47818204940334f45814e00927a1c6170e4e1d443b141d583a607542e04f4180fe329c79fc3d707453cf62f085fc9e770f7c0554f3989760f0279bc3c907d13cd6060813306fa019a799c12909011c3e3ac870e9e6312ec1e246038b92180a797c0c300d13cb63698f2b8eb21ba2794c07f07aa0e6a793cc9d0912329a792c617059a1d7c3b086be9e47175422985f89e43130c78fc2a50c453c762db85a91e370a8c78cc4c30c453c5e254860b071a15ec78ac48b0c2e1c14789c76d0eb93c462e185f70a663c3e3a687258ec21c92786c2330c2e1a8c3a187649e1712ec3114f098c1612a41c684909e0f17dc3148f058e963c0e3b6876a9e0316ec2d882090ab53bfe2e1856f089e17ea77ec5c30baa17e277dc3f507ee009277cc60d04ae0aa414c421983fa08622fac5c30be9) (ReplayFast.packedGroup 6 0xf7c026906d05d242461a185450b19423630783df0b6a16b42c6843b0ab540166c78fc79f8e35ea796c0b5016e363c7dc8d109b3f0b5c6ba4cd1804e021a09fc2df1aed04f6308813f027a01fc7a483d9073e0e8c6d483a505c60bb46cf83571b760f2c05b860f0b1a15141f38f2d210904f609f8dbb027a40146b28cd1030605f46c98fb91a293346307858d0a8a04fc6d983c9016e01cc31a804d1fae364c1648cd1205e36a48358d4f1b8e091c0e69087842a0802817c3c9009a0ba48174fd78c1e16342a283c9016e01cc0268249013a197c330875b0e9219e434d86d70d220e3c8428da920d6353c7eb8dc6a10b0134817c35d067d401631a8fe380fa08a47a3c251015504f609f8db31b7604f48024cd19b660f2405b8073009a1b5c3a48661013a091c13c8d4e827b04fc1ee8da906ba028c05383c9016e04f4039804d03063d1c6b28249013a197432f87590eb61ba434d83e7074a0e341d383a9044a367c668822f1fc53d1e026902f045a353c0e8824b1e8e34e231bc7590dd20f9a09fc6350c32184431b813f00fe421209fc60f0c6e04f409f84890c6a18646c68daf058a3ee47aa85111a1a41f627b87e68c6f04fc24483d9212104fe09e86350c32184409f8249210e12240c28073009a183c6d780b7079a027433087490dae1a4431b858d0a8a34bc6d1906b1a9236dc7ebc2151fad34be1e6804d06ba0d0231bc073091236bc05b8185009a0f3404e86610e921b5c32f875b0cf20f746d1835d0282002c19e413f89120614039813f211e41f47fb413f9b5e357c1e6807d205e08b483681c703a234ba09ec13f027a423431b90059b26400c6c1463780e60a546b2807d205e423c1168d4f1b66071c0e8824b1a7208440158dbb009a183c05b83c9040202742a2865f0b1a1d6c1ee8637200a36a2846d08d0912424403f861107b20e7c30c83a305da0f1431a9093811602aa848cd8d200635da846c489027a01cc14a908d202601f4817822d038e0744697908f80fa08b4011861107b20e8a697c04d0c1e368c6d78d491a5e0f7405b83cd049608442c685450401423614a813d20fb41f41e9848900e618d430c861120da01fc1ec839f07460bb41e2908b817a02aa836c04d1abe36bc03e902f016e41b2844c55b0b1941f61e9848900e618d430c861120fa421e03f83d9210b0e7c1d182ed078a420e05f80aaa0fb01346868d5f1b5e02d403e902f20db08b41ae8d4903a2092c6978f47813a084401586610c9a01725abd06b1b4d18d60c5906d031606645ab863520fa07dc82c8fc902f602a40268f470de2065c35d907f0ccf199c04e507fa0fe0924840d06b1b1541fe82c906b1ab941f6054907ba0d636a41e68da69e8f18d45ab80a920d636a46858dad1e8e369a83bc6111b16364c7a484891b19404e7fb84891ac90ad6107825504c60b2c15a46358c6a0f4c1e581991b7518d6054860f0b1a15145ab81f720b23f240bd80a5009a184480986351ad236fc124835d013a41d433083e70e920e9436b839f067e0ba46db4635a02602a4307858d0a8a07dc5ab9059009a0d8431a83411f9205ec36b87490cc20274124818b1a0118d602680a902f62d5c82c81f71f92183c2c6854520260d8431a90770dae1d24330809d049206646b25077809a0d0231ac04d014a02a40bd8b5720b207dc7e4860f0b1a1514809836120ea41a46b082490c6a085c6998d7b04e63e9283ac6110dda1bc43a486bb0dae199c19f809d05c60ba412483a31abd41ce7e48ce719ea0924795c4f71e55404e80981971b2d404e80990730316341a839cb571f8e06346825013a02613140cd8fcea0272d5c8098d931f8e360a809c3610152183c2c68545009a065c05480a50c22363c27b83eb0dda1d2436b833f05c60ba4809506f8c9a1bb2835c60f20dd0e3e1248295001600340a3838f044d18d602686349fdb18fc1a04fd9801205027e7c1991b253ef632e809c96af062c5ab8cff016a07dc672807320ea05ec02681991a9e3fb404e865d0eb21ba46a98d4b1e8f13dc1b983ea96af41d4054860f0b1a15140c5819903ee01347a38cf71a2a01cc05a8b571f7a02a4307858d0c2216d42d6855b1b763d241e48db296af3d1c0cc8b569f7b05ec04e86610e921a4405282011fae3f627a3d0750152183c2c68545031607dc0bd80a5009a18447a38fbd19be02d47e79065045a008c0e383a3040201dc67950659f92339c0e682009f9f18441e883d31f9d3ef67a390750152183c2c68545031605ec026861100e63ef4839906b04020f441e99064a0e702940e381cd20e53ef60398f4720ea02a4307858d0a8a05ec052804d0c2216d42d680b50ab60ce47a49077038e00240e6822d1fee0f447de50798cbe1d6c33c8142a0ef08041e6901187a236ba7a3cf47031606640fb8211042a34648088cf8a0c30d741f550118152183c2c686190c2216d42d6855b1a7a14446df8f4920a613dc6db8d6909120a545a84f47a0ea02a4307858d0a8a062c0cb819902f6013480b8d072022364c03980b51e8e418410050758316065c0fb861b0c3241d412582471fa2356283ac18b032e07dc30d86191a8a092469f8fd1a0ba05d231dcfd11b65080631d8200a0e708b468047478ec21d1c2d04b9d855624325abc2151b8d2c760e68295045e088a582c6110c1e2c1415482ad16ad)) (q (ReplayFast.packedGroup 6 0x3caa113c00d0c0a183c2c6854520b204f40398635009a18441d180c5015601fc3f18839044e0ac404e43a3898a0d7419c813d00e6013402986190c22144467f83431a02027414a8227061b1f8c595839f07460c341c14cff8c2213dc834882d20e918163028cbf801a18d430790b28c0b003482c813d00e601341ef83dd0f1a18146c58d5d028b0a54124809d0cbe1d6c33c81448f1b060c0c28d928c0b01cc026878d013a181465f82491ad932fe00690590c0a355a110c619033a13dc28882208f1b18141ec835d1e5a35b2302c00d0b0e09cc10743439a0e092468042218c22183c5a88c5718a608841588d58844f19843a486d70cbe1d6c33c902f210a089c6c6400d8c6a0d0c00683c70c0a422421d8d528c0b0f1c1e590b10c7500361a18cbf001a0d0c31a860f058a3ee409e86190c2242c4288860519fe353c27b882d1ea9181631a860f058a0b5c153813d0b4a18442d686051eaa17fc41c878d106a08542e18f06997f18d430790a88db718d430782c505ae3ee4682400d8c6a183c1a182c505ae35ec1a18fb907be1b6c1ee86350c1e0b1416b800d1ae91b6e0c2817d1a2900361a186350c1e0b1416b8d4307be0d0c31a860f058a0b5c0068d8283ff091c0ff400d86860f6405386350c1e0b1416b8073001a091c65f8d7705d21b6c8174cbf8a8e093c1148d688db718d430782c505ae04f403986d50eb61b7c1c883a91aae417465f400d86ba18d430782c904c6013404e865d0cc21d643a486e90dae1a4436d9085001a081236dcfb90a8e41a468c43438db6363c36d8343211a354e1e3861121123d248088dba9a9704240d44343830601cc36d83430c6a3f8c6a58d6104960734843434383061b6c039804d07b20f746d78d4b1b4e0ba4125809d0cc21d2436b83431a8f151c6df46dba11a1b6a69ec07d0155331603f839e963b0a543f146db80e6184436d8b1d0c7633146c98d451b1606147a486350c1e16347f185451b2e35641b98247000918ee30883cd079218ea662cb1d1989335606280aa998b04f431a86110c1e42242c68f490a8a3f8c6628cd51aa634fc1b98295068e2caa66ac183027a01cc31a804d0c22092c04e865f0eb61b7c00283731b6e35a41c883a9052a33543f19082800b013404e865d0eb21ba41f38005042a08446db8dc71b0e34f41d4906919aa346416f9030800b013404e865d0eb2192402e8005040133160c18073009a002c6628d3f1a8e092404e4d47827a01cc83c4cc5801a060c039804d04960274100865f042a08443ad8db71a7a19e434d838f20c52c7636d8b1d07ba362a58ec6db009a04f458e4cb9852a051258ec183078e029c03983d907ba368c6a3824b013a197432f87590eb6195433c869b0dbe2c741c88007071e357482e8229198a08bc0434b1d8496028c0538073074a0e9c1d48d99198a41740228d5d163a024a36dc33921121b6c6c98d45030a0f2c09e8073009a0f646c682e9197240bc2a38d9699731b5436b875b0e921b7c3308391013a0ea41238cc120ba356236dc3d90306029c1ae83cb00e60134796809d0492092c8368d3f05d24174114833d197208bc36d83a9206e3342802c3a918053cb6026865f0cc21d6c3a486790dae089c19e4d9f830601cc0638142844f060c09e807300160ba40a3829520d904f61138f2d1b3e4014308813d0c1e18d484f84e9044e42bc30c90a51b4d42de055807902e9429621585149b3f089c84f9005214a18d4307906b1b16367c16250b18c22183c27486191f7210b428a50a5827a089c84f86110c1e18d4274861921123d24215909d0b1a145403c83471f7233041e08d971b1a0ea41b98806a00b089c85290b1200942d6307817d1a0e42ce13c82c8a16318d4308813d0c1e427c27484eb009a0d741a0c3cb0c1e16342a28340a15f3ee46c750ad8c2242ae03f83a286830d0436987590dd20faa854c2c505ae35ea850c02705d20ea404286590e921b5c8504227844e02bc05b8ccb00f202b431a909f0155429e665905d1ac142262da85ad0c1e422284fc3df0279089e308813d0c1e18d411383d7212f4244274509586ce0f92848c07f0c220e8c176839f015602fc7984227827a089c84b9091027a089c84b83c90876369a830c5b50b5a183c2c6909d0ab5089e8309095049201cc0c1804d013a19743ac86e9027a0f7c7f38227212310ec6d14fe78c22183c31a84e909d636b65ab906b07d60dcc6d642278c2204f4307863507be13a42759095049201cc0c1804d013a197c3ad869b0cba1d643748295098a427c0e68227071a3cdc7f35087809a183c2c68545210e36fa830d095049201cc0c1804d013a19743ac86e9027a18d4308860f21220f7c2748daf09d64182852c339027a428e2da85ad0c1e0f7c8445091a12a09240398183009a027433087490dae197c3ad869b0cf204f41c7804d0c1e0f7c84850a1809a428284ac13d212a428c847838b1fee0f2c6b050a3a11e1844307863507ae13a4275807f07460bb4171839f074a0e2c7fb8d5b21460d5c36987590dd20f946b050a3809a3584850c35d0679427e21d8d46a13b1864308860f07b613a4055842b018a145284ac13d030601cc31a86110c1e0f7c27484eb211a41648358d5d213642546b486d306c21d6437483eb1ac1426e84b8da321330f246d35097879e0f2c6d750958c1e) (ReplayFast.packedGroup 6 0x1f8c5a880ab0862030c65284f31941068e159814f1f920f1c1ef83dd001a207444b81a31a2a02e430248979b5e02e468641a3852a1a447ed86190a2218442d685b709121b6c5a8875b087e1b5409088970346342c68882e907c70f8c19e481d9b1e02e468346db8cf2122465c4691800a321405c8ca08c7f3f2c804430da07a05ca159c005191a030c30782b302320c34844858d0156004431ac34700cd0c366af8d61079234fc0278005191a053c7e483df07ba0c3404e80b319760e7e01c8ff8861b357c6ae82e919ce359424483c9000a32347e4865f0eb61b7c1c883a70752356c65d803f1ff10ace6b08005191a030c6738d5f029e18643088d010172003484680ab0a223594244830c829f053c12482471a89053e40e8d58801b0f747ed83df078e3f2404e865d0cbe198433187590eb61d243a086e90cf21a4435b800d029e0e7c13182b319ae33b46798cf519be33dc0a284f7071a0fa2159c3c707ba3f6c04e865f0eb61a6c33c865d0eb21ba41ef80a304aa08bc15982951b1e341c6c98d8b1b2e0e8e1ad9068873f0f1c1ee8fdb013a19843a48691073e339467881cd0c7e08121cfc3c707ba3f6c04e86610e921a4432f875b0d3619e41ee8fdb07be028c12a822f05660a546a28d8b1b2e07342a382048567088c00481cd028e35242448d4e829f0f7c1ee80a3000a186c170814f04c60acc1cf8c808567028c00282b319260e7e08f80650683004c07f42b38b5a16dc1598123087d0ace051800501fe004c6cf80651e4d053e30d82e105960f747ed83df078e028c00282b320e232046728cf519ee053c67842b387ba3f6c1ef83c7014600146498d451b1e364c6c5814f823e00140e682050a8e34648348cab069e01b2006c6630e821c541e38d5f19ce35846b28d01091213dc2644005800a003431a860f058a0b5c80a4055878e0f3c8404005873e003431a861b0c32184402a82b300aa00140068635044e053c1d190890682427431d43a3801a18d483580ab1eaa33c4062825120810d0630780550b1a15146a3800d0c6a0134844909d1fc618dc0fb8ce519f2092c10a9064829f351c19c83cb06ba42241a0814e844f1864308807b00f201fc65783c1074633ca0a7c00d0c6e41646a38635009a02ac7aa80c504a2410467b907319bd0156006814f00aa354a0a7c00d07ba33fa02ac00d07b22c140fb807700aa41641ae800d07be18dc1e380a3014e351c0268ce70492089c04e83a5074e0ea432e8cef195e1d6402280930c92093c67c90352066085c02e4055801a0f64582800d07be18dc1e380a70c6a184402a814f003e08b436d8249103b092c69f46db85d201dc1ae8d47009a3efa02ac00d07be18dc1e38d4719ca092c02a863f8a8e33e2002c005073f003480b40059a8e003431a861b0c32184466a800505670acc67a40059a8e335400686350c361864308839f000a41ac67882b380f6053c05580cd197d00163078d4719aa16342a286db049208740069045009a186430890891e92001403d807919ca33cc67c83c107920e3410a87df103a0acc83240058c22351c66a90891e920e7c307858d0a8a1b6c1248075001a18d40269061015618dc31d80c5013a19743ac86e90c7e35246db8373000918fe6a3800d208a0e3479b83e706e6371c27b8d18873f183c6a38cd50b1a151436d824900ea0034026861107960d741a08637013a18fc32e86610eb21d2437486d71a5e0f9c67b8db3074a01ec1cf4d47801a02d405780b71a22332c0a98cf499ab00341ef863707ba0f641e386db0492351c66a8d5383ee33d26a3c00d19ff07dc6784cd5801a18fc582c1f719e51b6e36d9059160932fe05f80c502f12c1600681f719cd2b2e7e086488db7335400686350c22183c36d90890b1a0ce47a485451fc63fdc6b08ce71a7e35a403b83c900f6092c1b9909d0c6e001236dccd5001a029c1ec83df07ba2c1436d8acb0c6e092c65f4cd5815e02dc8534cbf80ee0f1c026809d0cc21d2436b863f1a8e3f5236dc00d0c6a184467886db1ab92c1600686350c22339436d8d3e9597003431a861119e6357c36dcfd3029d18fe0069045071a089a31bc18703ee33da113c07706ba013409ec09d0c6e197202ac04d00ee18fc817400d80aa003405a86da80ab003405b80af015a04f431a86111b1e332c853829500f202ac1ef83dd124e003405b80b51a2204f43088055204a225a0a2cb051595003631a800d028a0f1c1138b57044e0f1c1e783d30c22183c6dd90971b5d089e1e386110c1e0f2c1e4863b09d241ac8488da2828b003431a8227028a060c85790b4828b089c0068fc7028918161ef8dba828b089c0069059027a01340398d8f028a3582113c00d00e618d43028227030642d47dc80c50f1a02ac21d807900fe362c66090a11b190c3627b882c844f32fc302800d00e60134113907f013a19743ac86e9061a41ac7f38da8861b01cc0268605001a089c83f809d0cba1d643748605001a416409e86350c2241ac6d68d8b1aba13dc14a8d0b0fc63352113c605044e0d7419c800d20b20d041868d9286830d7431a804d0c22183c27484eb06810c3609e80530c2235947eb8295061a36ca41cc29509ee3402113c35d0c0a003482c813d00e618d402686190c22089c1588d07018a02ac03c807f19820f046c683a38752204a158c4c50442))) (q (q (ReplayFast.packedGroup 6 0x144174835b067e1b4c3ac86e907d60f9c27f83a71b22053c6c44145801a183c00483df0b1a151411190591f92060c0a28d5f1b5e225c6d18db7049201441e5835b1fd905160c1800d0c1e00241ef858d0a8a088c82c8fc9028a030c110814704aa08bc0e38249052a089410082271a22342c68c80b305d20d6c659833f20621b5467e875b03961a6c8244227849208bc11182210186183c2c68545017202c41138b57045200e417481cb00d241241a7869f20be0cfa100c22f040108a66998241199508961ef8779033202aa100c295049208840c1809d0cbe1d6c33c869b1fb241220e3c22120b234046b08d691aba02e41ad805105d20cfc36987590dd20fac1f384ff074e358c6ad814f807e0df40344147801a088c11090591f92183c00483df0b1a15140c181450c3616942da82cb05c2093c0e3853f028e0a54100814f044a089c68880b31965089e05c80b119950896061861b0c323ea439c4221879e42620a7c249030602740a786611a22342c68c874905d20d6c81d420180a21e143f4879b03ca34aa0a7c2490186060c04e865d0cc61d643a086830d6e41c41318209002a3f0c03241478186088c82c8d011ac2426c6b48d5d01720d6c02882e9067e1b4c3ac86e907d60f9c27f83a91ac632ec09b8738828b001464686911942326c655824907920144174835b1fbd002600690591f921e340048d8d1b2612246c983d11a0e41641118d8f103a362c11084f700a200c604e86630e821c542644009801a00240028c9d018616b42db8223087e04840a740098f1a003482c8fc90062030c111822705620acc1008255045e05146bd800901723412004c09d0cbe1d6c34d86790cba1d643748d83091200246808d5d074635a20a2c0c304aa08bc82c82b3044e1e34114809d0cba197c3ac875b0dd219e434d81451b7635842448009852a41240048146828b1e3482c81451aca371c6d4829520920d6c112800907ce0e340a34145891209cc0a24201a0b20acc1588223044e186c170822904010ace12483431aca3584244822085630f1c1e7907a8453030c2d685b705623444058822919950ac606185ad0b6e02e40598cb304531ce409b843e844f186428880511aba36a46d38d0b052a13dc3f2422387ba41aa100c61b05c2071c061878d20b23f242d286110b6a027432f875b0d36093c29f82011b7635846998489052a072c5a9892703ca088a100c5b50b4a14fc04e86630e821adc33087490dae197c3ad869b0cf219743ac86e90c32144482c8611040208a42448227124e20e44b04229a0b235946e38295071e0ad42a285571b520d6c19f42278c22122411382950396088c0f28b52844f18446808d6909ee41a42b68c4e8403184468f8d3919fa0a5424482b2838f00f47a5827f1f4900c60028c8d052a0c32006c00d006233b4672824b009e33cc03b817b01520294307858d19f233d42a283c9044e414c82e822d19c632bc0e382130401089e6798cf5079202a4307858d0a8a33e46728005190205ec11480b3017232bc1138cde8453092c0278005190241941098ceb19c600f408f8f4a840302cc1004227807206b47a54031844e36346c783c9001a365c018833900e6186c30c818b03323f3c683881d20ee3f446a2804f000a324c0bd80a105620d3c1b28fa11b11089e0188073001a089c6a48db7009e092c6d7833902f6062c0cc8d0d112e36cc31d809d0cba1d64374906906de10c46d84227801a186c30c818b1fa200340cc818b00620ce4114822707c60a5418680a101e61ce21f1c6190a2218443078d611a02404c6b284f715fa315c1578b50844f066430c818b0152183c2c6833901420f041138295061a03cc1a3806c861b186428880050c223c9c6538ca1190a0ace27b8b50845303f400642278c3214443088d611a0232ec8098d6509ee4012018c00d01524222006c00d00fa08b40028fe301460f7c1ee803105663202018c00d1fc60f741ef80a300fa08b400280310566324a018c073044e003403e8229045e08b482e90531fb64224851909b01460acc002803119390ace00f85b90b5a16dc159827d01fe048421f42b3802a3fca018c005191632846448c7b049600c41d480b31fca021a006c00d044f089c676908d0c6d089e846878c834704c40a7cfcb00c904fe30d86191f960c32006c2b3000a183c00680c5027e42242c680ab087600440d1814f1901068e06281190c69053e00286111e4e2c74649413f801a031400285b90b5a16dc1ef83dd027e320408c843f03460b7c13e83e301fd04fe1ee83df001a031400285ad0b6e04fc0a78ca7087e068c16f8d82827f031400285ad0b6e327421f813f034704640e284631fc1053e1ee8fdb078e0034159814f1f92068c3ad865f0daa1c4404e863f044d0f8e0099008844f12241ee8fdb078e00146508c9b05d20f8c26441a389120f741e386df0346046436d8d8f1b160ba41c883a9073e33020d1c6790912001465c8c92801b053c00286190346335c6798c8119ea337c06180b9001a4224055843b00f2089c2888cf707820e3427b881483470acc00281a3211210ec3028ca7018602ac0088005194e3fcc6c146058c3210ec2888339000a181479390770912030c14a8daf1a1a41f405546058c3210ec28880050c22181414a8c931b1e341c06184f7105a02aa302c0050c22) (ReplayFast.packedGroup 6 0x15d2177c5bb0a7e14f402582ef065d36261f8841e9b070c942a04d7b898a126a6bbc1bf05c135d618f853c9ad3148c0124d6587e2358e260841c891f131c2474d618ba217e26afc31b078935760d285049ab703ac2114d598a4614840124d57888a3e142084d5387f2126a680c4a71a01353e2c48d450a21352681682ce9a8f116c2874d45837a06c40554d3f833a144269cc0e7083d34ce2f386309a5f1b9433c4d2ba04e17d268fc6db0e15346623a85fc9a2b01dc03a8d049a23171433c4d0da04e17e2685c7091a0f1d3c2fc4d058a3615d2680c3ef092133fe03c908a99fb004c0f74cf989863d4c15190b6856f0a5415b4cf7998a42ac1768f3099eb011c0f94cf18cae1b52677c5cb03e533b625e817895972b2c02d44db89b633ae1fc849899cb11ec2894ce3822a03fa66fc3f90962132c24c4087816600cc1d9808699af059c31145538a9a154c2e04cd58a521702668c2430c45332e1cf816e9983134c2864cbf80ea09247dd4cbb89760ef265cc749065d0b7616e8622996703b42608174995f0fc420e4cab818a0b6c12a4ca787de122a652c37b00cd32861e686dc993b065c0554c9b8bce134c3184c97804e0d9c1d9805b1927412c0424c9186e2016c32986bb07d532360cc80fe9917030c3bc4c89832e0b5c13882c08ef300ec3bc4c85894a18f2640c4bf0c4531fe14a8183028131ee0cd8f3a96af117458ec3f10d592c1627f83e495fb0b9419e4961854a091213dc27b04ea170244bc3b3010920e61be806a903b008c0f947e989fe06a23f2c2eb065d1e6e01183308f1b001c19e4785881e03723bcc12b00c91db614b86468d3b0f74175834c83ff07fc34e476985ca0cfa3b3c1971f611d9636286168ec70c6c29e47619e8614da3afc31b1e3614f23adc17d00520ac23acc2eb06651d4630b86c5059d1d2617882ef0b811d1606081251f991d0e34f87030a011d06373869e8107195c04141ff9fea07fa39ec5ef04f918ae303862a8e7302dc84a4737879a41a239ac07120991cce3038f068e5f172479e472980e23342393c60d20151c7e02381ee8e3b181c7cf47178c0e3dc238ac6111e810176026805c80b3013402c405b809a016a02fc04d00bd15de30485768aeb18242ba45738c1215ca2b8c6090ae1123e305848e8917182c24545358b8a14d229bc5c50a6d05060398140810f01c4043414380e6050a19fc051067d020e0388082867b014419e4203809e080a102c04f04090e4603b8390810b01c4042408980e2022220ac5c70829104e2e384128bef170c2fb46278c0e189a14cc60d053112463058490891b182c246429f8c1a0a7a14ec60d05390a6e306829a8bf7170c2fd44118b8e1042314c6070c5118b6303862c8a73171429c45318b8a14c2299c5c50a6508962e482248e231d4439946ab8ea21aaa338c7510ce11c363a887268d371d8434d46e18ec21b82350c7610d411c063a487008cdb1d2433646dd8eb23ef2319c7590c651b1e3ac86dc8d8b1b1c36246a58d8e1a9234cc6c70d3119d636386748e071c7c38e46fb8e3e1c32378c71f0df51b9e38f86e68dcb1d0c39e46df8e861cd236dc7430dc91b5e3a187288b431db42d046d38eda1cda368c76d0e5d1aee35d86f08d971aec368468f8e2e1a3a35bc7410e051a263a086888d471d6c365468d8eb61a3230bc7690c2d1a7e3b386168d371d7c30b46798eca185a31ec7630c2d16863a285a0801f18f400746338c66003a158c0b5009a0ac20ffc04f03fd19de2f08f88873701fc1cd409380f2024a29fc5cb0a7d0e7603f839c874301fc1d0422b80fa08aa318c60f0c61107e2e6841e8937184424d449d8c22127224fc611093d126630884988a87172c2a145418b961502212c5cd084910862e68420883b173420e44238b9a108a2ffc5c90bfd18062e4860089431844250413f871604fa116c07d0459198e0028fee8cc3177c2fe465f807a3cba32ec03f1e6918fe0028ca48c7700146504637800a326a31ac005192d18160028c8c8b4b00146454557800a32221f1c00519090e8e0028c7e871f001463d4343800a3202186c00519250ad60028caa8567062c08d80fe8563414402c4229831604447d842278e861a8a0b8c18b023203fa0b7c1710c4205ba112c4691e79088e27483f9093d04fe0fb809d018600247dc813e840300f47a541a3807640f204ec09d001905163ac8676813b400c004405580420cd2006c005192100260fb800919e6003482c822319e20ba41e78ced19ce09240028c811f9233d467c835b00aa080466f405580a2183c0bf80b9013a197433087590e921ba436b833f0a8a16341ef906919ed002602a8d6d00aa00240028c930182068a02ac009001a001402a820119390156006800900aa08040a2422180724022100c0c520120054008820b0b0e071e0c580aa829f008c19a4145852a088c1108005193605141748223000a326c6508cab06b6014414a8249018a41647e485a50c2216d4307814704aa40c41178c890a7e072c824869d0e921b5c19f85450b1a0f7c79389270ac22d4a0a3c00505be32420a2c0051942031430c861118f60f041d487df16763c9c0c78f3a80ab00340049059000a32347e5800520b2323406280650262355a004c009001a001430783df044616342a281451926363468380551b1e20746c58d970186)) (q (ReplayFast.packedGroup 6 0x14c288fc4c302f144762608422a237129c1f78410a223129c1f79110a233189c78285f89ee33dc4282511784d2170288ac1ef0a81444e26183c2a2231bd4208510f81ae05ba886c7030d85442e34381a8a21306040d450fd9b460cba773c4c121f93b8e771836706da3bba771cee306e63b9a883c4c1065d441625a83c0a20700bc0588084a20313046c450ff8b76108a87ec3f1084537be1b28deea1f717ac2ad4de786b6379a776c4c308453bae3a985fa8ccf199c35d83e89dcb087c77c43759dd63b941ba8ee69dd70dac776435786ae0d841af8eeaa1f31dac80d50f787e23c9a87ac5dd0bf943ce25390029ddb0d9c77650f1897e32ba877c5e108ca17f26f3c3551bcd43b628d85790a6543ae28f853ea1d314642984ee986ae3ba2759c3571d65439e24a83b902dd33462e5862287770eec66850e58ba2189a871c091078943861558f80a1bf3ac46ed50dd8956140a86dc3a5066941762c0905c9d630d741b38eb0a1b319247e0833c99e333c404250d78bc60a042ff50d5859a1dde36287769e6b0a9479a50d3896e188a868c5dd0bfd433e28f855a99df187c67750cd8c9e1b641ae833d000e016a865c4b702f10d4e1728353067943266b180eca18f00e405d8066907300fc41c50c587ba0d32861c3b921830bb41cd50bf8192050a85ec1d9041142ee1fd82f70b8142e624a8f28840b091c10250b7896a0e5426d50b5817601a2859c1a5216335242fd50af88c61432854c0cd1f1d429e269845b0a1942966a2908aa14719e43728570a14304ec14d509f8e9a1c94298509d8ba617d284dc3f1213317bc2e050858afe421284bc03b00d5425623a86aca1230c0c846c51b0a61422e25e8510a10f17a415d8630a10b0c042b48530a10717442fa44098b3a102429b508182ea05cc0208092a0ff147c29e4daf8a7e14f40258daea0fb17bc21f507b894a131c245507986220c8c01240558026015283bc58103ca08d283ac2ad059d41ce6ea8e7f06ae3a02838c1fd1d1541b628f906b868e156a834c5df0bfd419630487f0a0c712ac2e3906184ae0abc0ef505d83ca14e27fbc57b1fed41462f085fea09b14642e28646a09712dc24e5049896e1d92823cf710a05411625d9016a0831bc4208503d80f20064008807b01da05da81dc4c3078120662c18818a02712c48095037854e326a81ac57b0f4540ce03c801100fa006c0f98244a01711bc20e4d97854601e403d900a908712e46cb479190861e3c2ae8790908715942b58842a04b1e0c0f287c2a02f01fc03c83c0a02b146c299501380fe01ec267849ca023116c28a500b897a06fc0ba48198afa2062802c38d0915400e1f784129fe701fc03d84b31fe53fe6256863c9cbf0e3472f4ff78a36087c1c68574996701e400c801100f632cc0b74ff387e6127a7f7c07900fa09127f6c0111fcf006c0f74cef99de091235ac6e50d693f9633c86d70a613f8e37285729fc3147c2e04fdf848a3d5e008801b03e534be69785729d2f01fc03d83f909ba128267cc7990afa1f220efc60d03bd209e2ea8826907f3d5c3b8482784ce17e4322c6450ead1ee6269850e8ecb01fc03d83f9093d0ec6013805b20961ca2159c7a90032029407f8fdf0eca0acc1d882b30032029407f8f690f52029c03c807b05820a8c0db8cf91efe05bc0ba80d7094612dc2e187b90f6a1efc3de83ef088a104c37887c90c1a15ec34f4801902a111440847d5904e111441f43b187621f4e151902287630ec47b488011efe3f8474b87d3088a1f527f0c7fb088a1ff27bfc07900f612f40dc817490030ec47b4862110023a5c3fd8445203e1ff274bc5d504ae0aa413386ab1efd20063108f690fa6111480f87d4876301f403d8e331d360a5475642b38032029407f87651fbe1ea415982a505460b041d8476580f201ec08d811502dd0ec603e86030fb620043d282a91d2e087c42442b38032029407f8fdf1ed21ea4306807f00f201ec7f0819d036e08a415982c102ee128c261860310361f6c41488010b8e0aa47068ea9059e0ec43b24fe18032029407f8fdf00f201ec0b781150c061f327efc07900f6045c08e816e9fb736a42084fd98b8617d43a687250d3616642994fd78bc211b430041d783ae082a7eac36d042e14bc4a14fd3808a024a7cbc6070afa3e5a0efc57d043e1d747f5829883bb07740ef85c08c67013c0e486329fa3031416f82549f9f0e748558fcb896a354a7e4c5d70c513f1e0628fc3831a02aa7dfc0c5031e02aa7dece11005e388a3b5c76b0e953eee78785f69f53146c29b4f9f8b86409c77e4acb85d20f3c1af8acb06793e2601383a901090e4624483909f0b011c0764f718e061a7a3c2c0350f09037633680dc99af05a466b466b86d6103c02d866b01b9020e041864a9e83012c0124f3d839608c48234db387aa36ca79bc2af1dfa3c147b34f35898602440bc4f2f8a3214ca3bac7030ee93cb625c86229e4f12e420e4f078bc617fa6e3c53d05f610426dfc3f30d5936ee1f9841c9b6f17243114db385e60d3219bc70d0e750cb61968017066d36c602283b91b5f0bb41974dad8bfa16bc29f4da98de21a7a6d3c4c7094a140a6d1c4b307e6107a68ac5791a29367e37a87250a6216742084d99895e0c141db4d9787e2116c20f4d9387e6108a6c8c2ab0539363e18f8d8d87e210826c5c6790dca) (q (ReplayFast.packedGroup 6 0xc9493ac2ed073949ce939857b0afa27c2939ca1d0b06309a612cc250af615f44f74c259436160c61252718982039c23b8424a4df280c2c18c08a1ab435431444858ac6406c8bd874b1e06121490b526d83aa07ba62ec6070c163172935c60b242949a628f8540a4cf427c50a526585da0e82931c5d31a5549862bf869ea4bf12b42528c08a4bb160484f4c05895a1294602525b88be198262acc550952129460a4c5598aa12b4605525996062e6c1568c5ea4af17b429385c0a4ab29e42548a92a4a7015c0874c57897e023c19383c4981b315c25284ad181949462e18d0c98af305c2548c56a49f0f842804b7d96fa2dfc2548b9696fb12942568b7c926715a44994d2b8b8634aa926c2fb245d492e78785f4922315ac488524983ca23ea923c2ed00920cc28abc56322ae306a922c5d10ba6308a921c5eb226d27262bc89c889f70ab492184fb09da0b3c3bb8716a4870ab477e91bd0e9613c47818716a48317b489b523f98ce12b460f523d8096011c2114c2f985e12a45fd469398361a4c7e4523b986612a460052398af615e45fc523787b2331291ac9f3094a27d2919c57d0d3548c632085f6a45f15e47dd908ca45b160434d522b860648a6820908ca44f0c0c8489041a0821caa7c3c4c31f0d48967a1908ca447129c2578a76a4432ac42b28906a43f15fc1828fdaa43b110c1818410a437129c2578c0ca43312f428652178bae189a90ac3ef1fb5484e1828d9ea4230794788520f894e12ac5494c03894e12bc2558c02a41b129c2558c56a417111458349c98afa2722904c4bb0a19481e2578609076d481622090f4a01b14642e9900ca40715e42be8994a403174c51851ff888a2a826b4c5430a7e0ca46b451fd83ca23f28fdc6c505a547e6236872ea3ef293c2b788f6a3eb0fe483e4fe18bde3f827edc5c71fb547ce0ce82d2a3e317ac1a3843ea3df15a484851ed8ada24128f5c5db0b8a157481446e7a22a1b9a8eec5dd22d711e42fe4de78ba64772373d1e707390ede182857b0b8e1a7c31e916b0dce1c341db82311bcd47a633c86e5183547962bc91e4a22b008c00b9114a3cf028c12a4c1b8a3a15c2507c57d0af626324f6ca0f0b0215fc4f64a0f941e160c60d51e58afa15ec4f4511585ee0bb488a509d8aba42728f1c57b0af22e028f0c57b0af2303a8bbcd9f22ed477e17b8528a3bb15742fb4da98afe427a6c5c57b1b1510566d48414a33f467c55c51db8ad6241a1eac2f307aa0e728ecc37f007e0e1a8ebc3d90b1946ae1f791aaa3ab182428d857923a73d0c29951d18c12146c2bc90a2a39f147c8e6c5eb0b81471630791c4a39715bc2b18972a393038c01251c7889e114c4584f4f8a063d3c2fa51c58bce17028e1c0212155356e25f83271ab547062e185c5155946fe0a8850ea30f0aa48c351bd855a461a8ddc0a901fd443688682d29aaf11146ab85faa3730c6c7d45057a0ae17e2682c5791a0946de2b58980a36b0a4469051b38bb20ab431451b1835a02aa8d7c2f72155355e261874d0dea355a8d6c5eb087d46ae304851d0ba61d1c8ce51a98de21caa8d2c3d92349469e17b82ed0a79469611680232155342e2e884451a16465a8c1d1830ee1468e2dd85af087d468618d907ea33f0ab4519517b8c0e45ea8cec74d0bed455e2e891570e75466e1ec9199a17642aa6c5c51d1b15465e1f7907aa32b0ff42e04f5f87de34047af8410a327012c0f95191802e07ca8c7c5a30c4546361a39146a3171dac2fc45778a3a15da683c04b07890c7618e83c48d83341c36051898dca1dcc31451879a923bf28c2c31b0705460e3a7901aa303170c2e38a8ea2ff0624055517d86520f128bdc69b0e9a406a6c5c6091b1545e6303869b22ef1d348415175888611145f251738ba23c428b8c74d0be945be2e2916aa2db1774318516b8c1215e428d8d8aa2d3181c2e88d0ca2cf409c2fd51658ba2175451b51638c1a18245245161851235f28afc443088a29c28aec6072287182455c513b888a111c44250b388a642ca79bc5d91e6d32fe0c18cbea26302dc89d509f8aba427a866c0b7219941c62b290709a9702d46a542b784920ada6f3c57922850dd61b08de686af0d5c1ba50918af2424284dc5cd2135225e0598896891f12942474c978166325a3adc1030eb51cde05c87368e6b009c39a47338b861cca805c4b92015438e0ca91309f53130c8714cf38af23ea2394c2ad0e2d1c560578728800b001438a4ce780e601dc6798075211e339a791c5c31e4540d62c19034a0cb183483250b5807242d27ebc2851fad32be22e8caea2b7181c33c515988de14328abc74f0bed45560df908aa2a711bc1f98f26a2a315840f285811e5d1a563928694a29f007c00981f2a29b073c106514b8b7a156a8a4c2df225908161ef819b0c5e13a20e6c1cd0409451e2f383f909ba10fa8a2c4dd1aa5104e37a8412a2870c147d451418972107a89fc0c50a2544f61ae8ee2a267009c899513b86e213fc1f5513987e6126a89bc5c10e9244d629380249f3b17447ce8626a26702bc0418058861300dc1b2852f061144c61eb849509d144be0698ffaa25b03140e28255225712f478f5129802e0bb48644ce3819609b4671512785460b82892c2e50796021c32c8fdd0679448e2bf8530a13f174c28c909f0bed448628c855d0bee1d3439287470c26) (ReplayFast.packedGroup 6 0x3a8c77082951c75441e2e89118964b2c949b88bb297bb16542084bb18a4614fa5d1c0450122441a568cb23055e2b425c4c4c526e922d65ee88b525c230e2592cbb3164a2e245d18bb10b861834256857b1a194e262bd8b7ea70f0cbc290853ea70b12ac2568c00a55715ec9555383829606b40b95107854a172c29f85b50a42441c311538185123b12949c5ef07fa097c2e04abf8c522afc3134c7789823bec01280e3083d2bb65fa8aed1741316e4828b9b8ac623e25c3cb8713062fcc2b38c76970f4a6c5c3911b12d2159462d4b878de21d545a2caa714e63bfc4854b3597362e1c9494ac1966a2d3255fd1b305562b042638abe966b2d1417f8b34a6ff024481d52919bbe44cc7074f5f8bde16fc13e4bdf81ea120257cd29115f12dde5ef8b771726110c5d04bdf9ebe11242228b7297372fcc626844318d92e1e224844517bd2bb65768b8691370aa444d4b03809203b2563c2ad05562b1a576cb9b098e2e82068cb0315da2be456e92d31615033e06780d10b814df605180a90389357e2618d5e836b01a40da806aa36306d48d8537b831a0b129bcc175025205da9bbcf8f02dd4dd625b849887f73aec6f08ec31c220d7439a42f987f60be25c3cb8717362e4c9698b76a6e7295c5278a5514a2294c26392d2a6e3174c5d6536f897a188a9b6c40109354dae2fb901b251d48ee51182af1471460e8c190e4a437486c91d536987fe0e721c9c3931e7127561e0839399ee0e4c79f486593aa1124226886493ab275422a8866918f231c224844d1165231e5e58455118d4d8618192249b7f36fc9b04c8d991a10fa9b3c38723b201929b2ca4f26c7146c8425357a5062a649ab8a7ea6c312f418c86ad084a0fd41e283bd02c23cfc289535f950612a454e421d843a0e2c2ba535d8a3615c29adc3d926352b8e25384af15c54d660dc9304a6af12a4686535588c64c829a9c2ad0599427e17d909ea6a3190477e534f88f61452978c4a725e14d3614385fea6970044076927aa60b118c28a516b8bc645aa11ad30504694d2632b8088a68f1ddc3144c318bbe45aa605cc0b094e12a45ff4c0b986212bc6055345898a14429a0c30326814d0e18093418ada417299fc30506062eda6a7c4bd1a9d4cf6260841ea677131c28153398a3a15ca7b0c3131ec11ae606486b8a66f12a46094f098c1212a478453358bd6170489ac52522694cce18c83bc90b3113442c53318baa4842997c56b12e14cb635d868aa657220c994cf691519484628d85792421462e2e8918aa02b15e480a532788823622992c45d1b1148462b59210a64715ac4785321868e0dfa350c6a10d7d47361fd85252399286e2c08579143546a68d4911a8d8f1b1c32a4eeb8dae3baa98fc56b12253c3e78785fa92db15742b5896c93f716042bc89faa02b17d4787cf0f20290ede30483b6a41b483461d531d811e447a98dc07f01554c6614390d0a62f12ac2528c32a62b04ec0b9531388be3622988c5df261f0a0c2ff530d8bc2117c2fe43b7871a0eda985c4690c014c262559234a3134624983c51b0ae548963049224a60b1a9439653038956129461653018956129454252ff83ca213233ac6750e414bf606081789fc719e428d8fe2a5f707f42a552f9822a046c0b952f7802a007c07652f59ed2220a979c38d07694bc6181926aa5df0c0c53152ed818201b2915c44324554bae23f85fc93db47944f651d58b8a4752974c17302ea4b9e02080eca5cb14f402581eea5c717e47828628a5c311445e652df889629a296ec5c322d14b6e0d291fb0c2d4b661eb8cc4a2af0fec2e04485890a455a96bc38b05f60ef27d7cfaf0da94b560d29046a5a70bfc1f0844325a33dac88d47098e1219cc88d52cf854e45b2966c04502ed4b2e25b8db6a5930bfc7ed52c7a0f214f2962c04b1f333e6419752c3898636da960c1e304694afe25684ab14e94af634d876f0c4d4aee303860918f14ae634d876f0c594ade1fc85c0a56b0f5c1ce52b38c121a6a958c4ad22f541ae2f5906aa55f0d1c1c352ad898a18c2601c1a505a52fd66018bf4a5570fbc1c692a988860bfc1f08411076a1b6c37c52a7a54e160c2bd89aaa54f2bac2be89a4a4ff49fc2c1857b13f549fe5fe857d13c5283e507927f133149be17f8bec97eb49bc25684a517e949be5fb84a918554446888926ea54b16547ed4fe18b963f82951c38d1a1531763048c5ca4df49bc2bd857d13c94a86950857b0afa279a950cc130b06282294dd29b0ac6159449e529f898e27125eecbdd11694a762228449089a22ba94dcbc90ade256294cc5d50ba62bda94bc52303dd4a567a4843ea2fb130c047917c97bb111c2258bdca52730ec2278bce919730ec22988caa5232c2c2218adc9ebf3d7c5c6528f8ba62ad2946ca711566159c484528b8aca29b28afd15f14e22a942218a8ea2bf4a2c8af844f14c94a2e5348449150d3d7e2278b6e972f2bcc2248ad89193129c5cb48b591a222d422188c89de7129c7af4e579de6395c27b8ef6a51317442ea85d316294a1e2278874a50b115453452838c16182454c52818b86459a93fc58314fd49f625684a514ed3b7e04f80a5038a32ca726cedf1db613fc7264edf89ea13cc7244e4b9c963b6427b8edea4f701ec03c8176a37746ec662527982e605dc05e81c49603182c3048b009e131d743828f08a4ef))))) (q (q (q (ReplayFast.packedGroup 6 0x23c62e189f111e2283425691668b9f163c0ab93170e3e2aec1928b2524e60cac18b85cb0d7a18447f983f31876127c0a680250a4614fc0ea85cf0bf219042f793bc8d7b170c62e8c0d251e34322c7d31702ae172c35e907f21d60c941958c5f03a607bc00d858f16b718441f992428b1f181c5ad8c250b1e297a5adc6071ac217443ab86c516b62d7481585c3168634345cb8b5109522cf25a1c5830afa2d0a5cbc4a5095a2cea5aecd610e963c0c4c382ab1f02264c263899096b735843a685c30c0e2df44c492770d351af698b871f000a1af4470c32507891af60ab88e114be292c155902b0d7a3c0c7e48ab291c34c5c0ab88e116ba0f6463f48e19ac21d5c36288e116b6170c5be92a891c3238494f91068b1f315452582ab20561afc35e869b1e06163c3144b5da5f24e6a5adcb5b20564e842e1892d1256248c493857d09092d6e6b087570d8a3e7481585c3172e4a845ae8b5116b612145964b979872131c59d48e191c22e5c958c2ab25c14aa68b492778b0615f45c24c3b87b249da61cc5c30b064ac260bcc17187212b45ff4c17895612bc60a474187c212ac95483b50b361d025f9d385187612bc60b4a1780fe2fca478c8f10ade2782470ca1727562382972c61125c94f0615682ab133d4efe155829a972f2e5c4db53bd94c24db69b68a4ca777027c12a531b8a4236ba98bc15723ce1c7c00285cb262e4ee483f90eb062a0ca462f81d303de006c98d83c0a773055c0b2538b84fa03d4148536d855228da98dd0ab215a0fe4921531782ae2d540b252f9898a441a972d3711f6542660a6936c9f670fe484c4f658c463d940ba42238446127263fd11507392d5683f92c521d506d601f81b4958330945a68ac124d62d5263cd29b088a11245ed85651281225e6b0929b0e9a1d2c37a8f03223646cc56b856f12291c7e0ab84c309821c7c0b292c520fd1c7e0ab90eb02cb4e3c12a4157800a055c25e81bf049e05920abc00502ae093c2e582a30982188c0b281bb035e3ee49ad8008871f00cc44b41658b960a8c31185b5185205942a04157854600142e5838f02ae188c1278165036e06bc240871e924318140e8c1d104551c7e30885ad0b6e094c7dc80091e924c6c1eb843e82cb0a8c0ba81791f661c7a0abc24f18f206dc1c7815702ca06bc26184b709460b7c16d8c5d12420b2c63f4921a71622d494e92f9124131fe62f9053090203fc1318c7e83a716f40e992e498ff38cc74d8e2118fe3ab263cc24f18f14be62e181e3118e49fc10f8f0c924324845a450018322034c07f4cfd83263e3a63cc4c3071e317c63c8f8501ca07bc0118523065e14f263cc4b7071e00140b78c5f03223e3a62fc01f19f91a46025853c871f0a8c00285cb049e1a4431185b50a8230a40db81bb090201b431f838f0aae4e2c1188fab0c0930a60ba817900f63ecc0669001009200245f9c2ed00491a4634881af036e130c16f90eb0a7e150c2de85231e9a0b6c1058b6d8e7a03fa585c921165a11245a44921888a4c5a44cc5c322f108f6626823d18d91a4600290eb098612dc29f85430a423d34197858d015201249bb467f84220ac216cc899088a225211ecc7917e630a49558c5e800b19fc0028b6d0b960a8c26086230b6a15040228d83049e2c2a002cb6d0b960a8c33f84c10c4642d400682d70b960a8c2608623047a181403a8611061a0024124838b246e198c31d83a501220c9402883cb222a0b6431a800502c20d440c38691027919fe5b6867f1242130c2a18045270d2e5e4da84c723051d6e108875a92430a8c85a85cb0c4616d400685411b620b5c004467f96da0a8c85a85cb0cfe05b40ac8623001a24840658f8492430a8c97c467f96da42d416c84c3049e2e5a1d1c6f512422a4453982ff15050b6611e80430546172c311800d0c0a0b6412781ee85b30e8c15182cb039e16941238fb302e60d0c0db82d9051a0c34131867e9f67008c00f86111f1e3ecc05493b3a15a002292cc2f507352e5e0218b0b817e024a576c53d0b7614848e4842295ab2e5c2278ad481a32bb45fa9259055a2c2c26380d098ff092433f46b98996144233fc2950d710ade0648c7f0cfe0ada9d8c3db069905260a48ba3831605ca5b6d3b100864ecc5d181ef0a4614f258bcb6d05522c5a94fd29f138d4ede15582ce957f174480d8f05157d4ed69d780249be30d546f853b384824ec65d18542a75f12dc200814d1e8a4ad424f4f45896e4dd424d839d029a3d129d6c5210a792b760a5849a95ab2b5456c844515b9238650b88e0a75715944ed4bdf97be41f29d4cc5d045e49cc606869aa74f17ac921855b04ee0982568c5ed26e21702563cac715a14e961558abca74717442fc91070e961314781938d157d4e862b7856516614e7e014805aa73b0a445cec0f505112486548911b1539243e4908b9d121d4e6e1f99374a62f113c594520da62e48329cbd11b12d14156525821f156d2e8e5d19054942f285c2b79396a7330d6c1b98ddaa4630aac91851958bde46529cbc56311d9285e50b856711dd46ae2e191aaa72b170c9448d0ca6e309749b84f7d81f63df484d539384da17029c8c433085217029c7c0a30b194e361fc9374a717219445a4ba384822e8a9b8c25f0049248615682af12413e367c68008a5c74b8c455845317894b8e2268445115d4b862e892e2a233) (ReplayFast.packedGroup 6 0x87c2ba513384ae09920d3c0b5034e3fc402d512989823d42810c44f20423e0a890c25705520992889c1010519444687f8540a1f70c7c83f50cd83ba08b2853c3cb219942660489112a11b15e49ae504f8af24c1a7e2c4bf26653e763078cd09ecf15e484646e789621b9a7b2c4b7213136ee2598dba8c03178c141860085eb0bd48944f318b8a448275ec367005a016a75ac03d1ee9383e2e2922c8eeb14043ba8f66882b171c20a424d849a02aa6fdc4d30a2137c6254863c9bd312e48534d499e9a2c0a686c03b00cd33b623387b88c0311f43004c5580920cba61dc4d90a2130e66a485f6982f16240554c0d872a1262605c2bd01551dae3b590829767131c38b4b9d807e01aa5adc045009205ba5a2c07900fe0f0a59ac07b00fe127a1abc3571bd237c46fd4b25a6e2465258bd27d24a92c2e29083170a792be625384af102506d625b81b495db4e1c2a14ad5894e49aa4eac2ab147524ee7dc800891c33f143254897896e30ea2aac5550b81222615181bf19d91c7e155888887f71d34888927e847b066c16241b5a6ea127c26d81950155055e2f6855a81a32b5457c4005800a034426088e101a213040da82a502ae00142e5823d0e3e07b444b83fb26de3034035800c912f130414880e702f204d421243fb836a0014152823d0e3e07ac0ab80d1074607b42608aec847b034426081b5054a00142e58317047a4dbc3088c291f720e84004423d82ae06d415280d107460014260831705de0cac01280e304790e8e260927b01ce3b7a177c52303d614fa068c0d120fe0bbc18a84c321d606d41528157000a172c32f903b07460a441fd800d127602a489643a3a1d607ac0f6807f18150bbe0da80d121d607ac0f6851f20fe055c2e582ef074601ac148800d1e9a0cbc175801d274d0e8e06881b521d60a940ab85cb0746197c5ce88968747034428f907f036a43ac0f6832f05d600741778f4d0b96186487d8fa504ee4902068c1b5054a055c00285cb01a20a441d184c3166a07b41fd806b001a4dbc9be893b83d607b426185cb225a063c9bf8fa9142e0c5484c90aa8747055c0688291036a0a9400285cb07462cd40f6806b112f0034311418983123e3a1fdc17902ea03347c243a382ae034414881b5000a128c25b84bd090227540f6806b112e3e8c1fd893b116a0e8c2e8937318f248c4585493b9d7a3a1c7078ddf1d8a3ad41d7821506da24ea1fdc3a1198a00847c283fa912f3d34581858d07f702a49be9376847b034c0bb40d181a200140ab81b513aa197c44b822f26fe36cc1fd40d1912e06d4152822f02ae00142e58b17164a150c0f681eb0cbe3e8c606853d0a42040407a8c3b182e034411e4b25912e04040da822f02ae001425184b7097a2c9432f8fa3047a03d40684b258a862c5e44b81b5045e055c0028b4503da197c19782eb07f704045ce928d07f5034614482c301a22c9255fcb17176527561528b34912f2afc2618005078a00140ab81b5157e2d142e582a513aa07ac0f68315112d2756261846713a9225e17d865f09860404152822f173a4dfc03f8db307f631e45ad937901ea225c5c3c14d0049225e63c91f7112e2e1a606c1b926de33b40ba8f650c22037c67e80a9198a002255fcabf036a0a9400285cb181a06e4233850f09aa3d92606c00502ae06d455f82a5166a07ac0f68101045e303429e85210cbe3e8c5ce80f505862c9461c8c3b8eca4ed261ccbf507462d749b94c0d82ae00140da82a5166a07ac0f68101045e172c7a6853b065e36bc175865f013a2e741fd8c7916b603d413084331971302e078802496b7197c7d18ec51bbe4a4410a8e86957f055c25e84b709460e8c9b98b5b01ea4e8c63c8abe96bb0ab41558a20964b2c947574b5b896e4c6c1d04b45836a0a940028b3597621a4a592ce0d1cfa375c10a913287472cd41d1874d0bf217ec92285d3170e49bc94d471f848a1504291822c8e1317bc8ab46bd9cf237ec1088e948d2708b412244858e12465a0dad3b920fe4c5c875804b090a1c7c0ab80050b96317c0f781d300361af422081b50d2527569b7861113aa1432560c5150a1a26e60de81b11e7523c610f82328dcf132c6a945cf9cd638441188e9c8b1f488c54284a914e906d62db8c29083e06d4827800c890b1c7c0ab80050b1e12148228f3923ce351435c8cf6890b1214875907f0096172c2c7871f000a4b1462f81ef03a6006c2e786bd8c361a4e1f892428b9f4dbc2c38d45185112162e5858f0e3e055c00284851e623ce418a91e719ee42b49b784cb0a2205547e744858b1e12148a1927302ae1b9c55d8cdf0b86242c539935f0ade459a242c1570b1e1b9c2428c2519be297c52582ab15362acc5408ab7071a1a4a242c1570b1e1b9c2e7848519be1af495885c3168645a451e84a914811af62e1927722d229542548a50890b441c262939b0d7a4ac42e189bb136a26cc4dc848513611af62e189bf139627144e689c1090b15ec24245cf8b1e055c2e786e719bd185e9118a528b9f055c2e79181181630943038a5f0c2e2b04362902a8b9f163c0ab86e719be17442e18a0f22d24d5c9118c2f150a1214532458fa62e173c83f858f21d60cac19285cb18be074c0f7801b16b62aec8a1927311e2170c9d4874d1689173e2c793170e3e00142e783c5157649cc35e83f3084614f42a180eb252d)) (q (ReplayFast.packedGroup 6 0x3e0625f832521fe360a798d24b1ecd3716307862298a7497c99b8c5291130aac9a393b69047172c411440d8c3a119c28a4405860a3d9a0d3cca9034e36f21c0c36d06e60d846cd93d51b490a4e2318cc0849b0f740e341a786ba36aa09cc43b0701018e09c82930236018c6c2413988824f7414980f508820a4c06b84050566172409c8289081a069c44485cd22be37149c38191068a09326e2c4410b9217348af8405070d22262e585c91112111446bcaad121207944cd48898b9620764808a9f03ca264a0d3c29300c6172c07a888908820a4c06b840502721034080840f0b920a2406b861d0b96187c2e681791e6a02340d38029192a321c40e8334834f069c1208d26834f0b2c2e585cd066a0cb4011834f03e60b5c0d3488983e234ea411c24103e1069e6438cfb034e3492206c293081a1734272c0f51451103622080630526035c2028139081a235c41185a30b9217342d4826305120acc54780f3087e175426285f70e963c0c2728a911f020abc51f44e58b9a172c54488fd09ca093444485cb07be09340f88d3109fe33ea46bc40d00c6173421d8a871a2e13d46e2440d8882187428784eb08761014149810100c6345c6548dab005202d41af930b00b510161498063023e3612149c29300c610342268453020e041406b8405104522260f2898e90471734543440d820e04142e485cd081a235c547440d81ae10162e493db037e22241cf8c8285270a4c2e488848527018c22085cb0b92173443c913b10fe21f42078405081a11249eb8875110e4f642e884c5099621ec4118881203643e4798874d0e0e21c4149848ca7bb187428a53db852236129ecc61d0a19409e8138de6a7af187466053d580963112364cfc10d914f4e1dc833499e302cc91683a919e14f4628c8fe4a5f702dc75e52258af2489261cc5d5187149ee5ec9175178d46c62d185a91e7602ac1ee843e937326e428a4c458b9617343ac4c3d81523cea46bc5c9088e2a92462cc3708a62312429c445089a233a3c5c3dd070d018e22085cb0f16018c61e8449088a113446b885310b61574411885c91af187480f80d70c3a187c93d85cb128225ac46b896c987b018c2e4890891af035c30e85a30c3e16a41a3843f01e630f2031c44100c615842b5856d11ae3114411c5a3068e16a421f83df03324bec4114c458b922aca46bc5c914e1018e220878b0c3a172c2e480630896112422188d7203e3192031c5cb0b92018c5564c3d87be208c61e91b102f130f605d838680c711043c584450aca1134031843b088218742e585c90b9a30f41a3850d253530f630e85cb11622f64414c1b90a1d018e220861d0b96018c458901f17b1018e2d485a30882018c21f482381ae187430f927b0155018e0cc861d0b960e1c8ec90090a2a233441d80631e751e2e2e585a30b9217342d4878b1052208c62085650ade2f1c61e93d09053168c2e485cd0b5215842b5856d188a20a49e98bcc8f17172c2d185c90b9a16a44ab878b12ba15a42ae893d12b24f4e1a393d1887e06641ef80ab25f7030c1c34c3d8b9617345e383471879176e2ed92faa34f0f648d3839ca79f0aa416653cd8c1a3c927b1c5cd054a3d8a9e5c1e521d9367e6cf91708f3700543cd53a7a74e36229e4c4bf064a1072592cb2500494f1e1ef8fbea267179c27386308c8b0abc2ea85652266191480d517785fe12bc2bf856922ed44ce0fe9132a78b0cd42378330a787265c523821f156106ae27b81aaa77b073c67a53b98b9a18442598622a76b131c8725245898249129d5d3b305da00229d4d1ef0892492a9d3c04908394e8e157825705314e862e38878a70f187c30e8172975b3a9c2a38e7c96432eb459082af159d4e16057805ca243176c0fe91209ee73be41548f72a6f3302c31850758602448a3bbc77720e94dce23885fca6bf0794556535d945e07944c25357807a49b2999c02b00b54c6e1518174a62f0f5c24a90c0a617193c35b8456a60f0ba41e7833ea5f3009c02d52cf87161262956c01325594ac612b829a96ab012c012831716a937fe03a80731bfd4ab60108330a5530ecc881830924f31b2c32d4e4d8182062c0e247e981721fa2725ce4d1c952e8e5d19278a53f00ec076529b98c230f42228c6e960b0d64582529585da4ad2948c4b1099e126a946c4b3228927be4f788e2a4fb0f241f34b55809607d24f7cb5513de15942b5856f13d627a44e98fff868e17ac28f907f1ffe43aa5aac8e3261a08945aa4fff86463ffc2ad4b5593a6159c2b689eb16aa27a2937c5e12615456625c9158a4d7131424c45258a4a0d242ad4fd98b8a3f642c9859123a547ee2e9862685ef16ec24d849f05ee4ad2505c61125951bf68fd86fc93fb0f5c1cd4869a4d621a4222886690d727f4505844710d549ae229844d13e949565ac82af160d491677d841c8ee71b7c3b952439e7e4a52847c4dd27193f8e87a84410d36411c35f84c5259e0b3a7dbc5c51fc520fe2ec883f0e2d1bde0c68fb68473423c8d282390b52187424d423987b246941168fab004608e437b839ca483076410648e18052032405a814311c2016a918c3d306a548b61e782e90679488e064817d028547de27a81811a9519ae014866aa32f103c1835139896644e20d3c17f034d465615392aca143095c8505169895a1a6a69cc4c11a71455e153918aa287) (ReplayFast.packedGroup 6 0x1cdc89883e71a6e34d41d2842b029e34a48178d3b0a8a151c1058d1a810f093c11782fb005a326404382411a620d9c470805b0c9a194c376839b1b3a34b21cdc24f0482238469880ef0d761cdc69b83d707363ea4662439b890612541cd8ce091c3172469e439b82fa173402d88e10c9e336c344804101da1fa408b8d34810f08bc1278c99005a0bec077861d0c3e0f140438cc9196a0d9c11b8cef0ff6016c32986bb0e6e333c1ef8d9d198e0e6c24a81749b3b0e9c93e408781de093c11781a7005a17246858d31010e1964326805b1a7b04048da4d0b8e6a33be2e6810102063e1463e4c99805a172467d8d0f20620d9c65880870cb2193402d8c9182020a44681414f8b96173400a814e9283172c30f82511e8e34f403c8fde829324f4222894081df032c00c861d0c3e09440778149015503be64880ef049e172407882910b96453c6908d79016e008400985cd19320ccc6b78fd51b093246077824f0b9203c41488c7d192235f46bc80b7009a031c00c861d0c3e09440818d0301a6071c0c58ce9078e4df42848d4f02ee08ec6aa82c5193f32fc6b54c9981de00ac1e380530042004c2e585cd069e0f7402d86530d760f9c1d28335070532562e491609923093c03180f118fb17241488cdc988b02dc64847fd80c63372077c24f04a2004c3fe801901de0f7407980aa81df093c12880130ffa03bc622801308d601a2622c251002603bc03485cb0b9a0dfc02a80130346402479a40ef849e094400987fd01de20ea093c135024e328c0318c7c907717241448c8e900f1a2488447fd80ca20821c0c1991e750da681c83e6834f09441a781a710760da46de8d9b1b4a0d847d08c9e848b075c7d1824486d331141b4883b034e0d3c30f8c9f1b360e043fe88070489311641d834f0c3e368462287fd002a012c349483b834e20ec1b68dbc9077069c1b48c9e904317241488c8e8fff17241448d848ff7008c00b8cee86d3069c1a7825100d200fc6cd834f034e36f41b48db90f1e35e20d3c34f034e0d941b183671b8232a43c78d84834f0d3c3fd90b5034e1ff46d0837319291ff60228c44834f069c1ad837319311fee1a7861d0b96187c2e687fd065a1fec1e0824505da1ffc1994807988a1ffe00a822c8ffb0d3c6d0837306de32546ce878f1add1fee30e85cb0b9a0cb402583c105da0cca3fcc7f71cd63a2c1088de08fef1fdc10a82131ba11fde72d82171ba91c7e38f888a8feb160c34d47f183a607c23f6c4e9044602aa3f3c2ad27491f8657d8b4f05522e523eed15111f11ec62f1930e8f53069488685028f3b0d741a88dec8f1f030c09b806c8f13030c0364787802a008c199447f813e1e2423f822f04a911fe3c1847f0f1e1ea43c388210ade1e743f887dd0fda20ec83f85850fbe0c7c3fa838d0fc2342c40487e68f3b11fc2b787a90f3a1f242bd87b527aa1ec23cec7c90f3a16143c387c68f3b1f443c7882108fe15bc403860b0b861d7438287890f0e1ea43fb83ef0ff61e743fc838d054a3dfc83d87fc8ff711fc3c788210ade201c2e187fa8fef170c3fb87fb85564f323fbc7ff0fee43ec3fd47938af63c223c4c24f0f521e1c008801b03de43ac3e3478788fe15943d487931042158c3c393d50f120e342bd851d0f1e201c30585c32145202625e9358900f120c03f807900f6129c252880710123f140738813037205ba404c80910213a662bc85810f4533e6008801b03e61eb241dc7dd23421fb23fcc7f90ffe46843fb4821a0921ef23d4c47f10761f0a3c7c78f00f201ec0b793d9104211fc2f885c300fe0064008807d0f7a452c65980ed0c161e6415187a90f9233e410f86790dca3d743e1882d0f6a0e341488e989ebb1f2423f807f0ad23fdc3d88fc50f693be677e8f5d1df120ee2b5878290434f6c405c7bd1016129482287be901341144104807895212944039045101120be822882d10761294417503780f201ec260931a95f311bc28a482d897e0c945a2481f897a37123f1c7e30fbe0e343f848158c1618343f1478fa092067423f85c3014a027c3c781c50546207c40a881320ca0acc3df877b0f7a114c82384c5098e421c3e848158032130c57c934a902720b440a84a5102520b625484ad10592be62e6807f1276188a40fc0a5013e1e3c0e2824f00fe01e481d881e90171ef425487b48f5b01e403e89608f2311bc8a0478f8f5a11fc3c8880b0ade15a43c7480b88fe202c2b587868f231eb40088791013e01941a3925e8f231e4423f47ad814e004400d87ad049e0acc57c81ef21d6163257cc5cb0c1e421c28382dc8f5b2be40ce93dd0d7e1eb481b82cea7bb411425e85cb15f23714152881f02c64194824847f0b861a6c421881095f3172c05280a7003a0b149d9912c903f206481a89ee90232be440f84a910211dde3bb8728a7b701e403d816f27b33fcc00c801101d94f5e18f8caea7ab01fc03c831b077d088e30880a7014a01fc03d8222a78b087c7db51d18b8a4742985c4bd05253b8e1b08ee288ff0acc98585cb014a027c03f87cd21ae178c23f85ff04aa0274141912d22970a946594f778b66452a23fc5e3013e0044034806508fe3dda9c3c13700c94d1e053858ca66f106c199530b8f9a01e4008807d00360acc86b81f312c24eea92fc01d002241141c393c50705492e011802104c143fe26082a31f39))) (q (q (ReplayFast.packedGroup 6 0x3c462e190288e8f183412b87469e131c442ed4ebd87960f9a6d0c033060e49e404244f185564b746b0918b0eae13c46d04da588a635826d0c6c5276d36762f38ce89b370a248fc82869af712b49274d778b7a097c12e92c69adf15e49b04d3d981634c68998c169a5b0c6c2a14d0fa78e0b82685ca631a130c145324cef97ba17e237fc3c5096a42ac1df409b84fe408a04bc4570dfe1c047e08687067a026c04b81a88bcb17943184ce9858218c25bcc2a9055e2de21d6c3a7075a1d0a1b5c36b23ee3fc44604685820a1fa4342878487230f441c84ce182ea01040b94cdd8c7a166429846b58ae61ad414c4cd985424ee25f3c56b17cd334e2228d2a8a6700f40354235846a14ca667c4bf1b6d33362bf8579181133262bc8fb6998f2a5447f899122a22a5a661c305224532f61938eec996f16647884cb5854a05ca418c8310ba22a72658ceaf1d3a0a5471a48318b0a20c2628c3c50782231617690aa9063174c62885d309a620c46a7485390a62312656c2a31aed32961f985d11b46108c22082fb1e61328600284b70bce451426e8631029603d41604c9f87e24f2264cc4611b1132462d78d749907087c9d147278e4e0abc09d8d7b231531f617d8fa8986b2c1c2b5891696434cbc6334b1f8626447256ec5bd0b5e09f2563cf5104a9010e05f80430126130c7a89030958b0df463b423b8772499211bc23704760ab41578890957f00ec6524869817232823fec3bf1e9212d41e2468f808a285a328c1cf10d107a610881c900561ff40f4868f0ca1287e01f80648ed30f2c1a887688ab3048c07f842908664e4a2a8c5510ab217022aac54f0aa927460c0888e935f3f744d0c6ed0e6d23861f283a51e52132624184c8918302d4084805a916b0d4457e489b818a071a1a9c3cb0dda3f741a9488f879a3caa435c0c3015518e603a82490c7121a63a48f409077063489647fd816e01723fdc3791f411cd645a92e3253a115422788c08e3f16042bf89f08e2b11342298c348def2c845b482a916291a365898ba905522d9226fc4df159a0abc58f44df855a0aac561442f96420ab41558ac4876310bc21385c0849b09344d089af055e2742126d3c1135a0aa44de423b846e226c45342378e3e223a0f3cac7157d076e50f8a0d088a27fa0e5c4df01dd069e2358290829f3c847da413189e600a41e68c44824f21a4435412589860f12077c4b715b9021e26183bc80c7008c0ed853f0669000e1278003023a018c4108c83024e000c647806381de04742e4824f024a0a44098808719b2018c6894125823a18742e5824f1a060494690814f1afa04cc32e839f0dee1a046c28d79078a14bc1d98a7a829f03bc3fe412582320802077c11d01de17341288779253e049468141378ffa35f208ec11d049e000c41080f510750476128824f034604740a7811f19ba093c12881a3023a053c08f8136829f17241488c7d026f018c6be411d833a187430f8121073e05e2043c5c9026e0a42041c3cb09fe0d641f54003849e17249ce808304760944127800302c2021c63e8d5500f201340e3818b078e054c60b8d7919d20b1405b80c9193d021e041800302c23374031811d1af9000e001861d0a2a000c30e8059885a1442001c083000603bc2e485cd049e340c05a805925ce31f408180631afa12041a78d792666194c35d8737085a360202cc003010e040468180b50006020c11d8d55039600ac11780590c961a340f34083849e020c65e86f70246053c65680631999053e08a86f68107069c39a83b1016e069c001802b0b92093c11781010522020c37b4087842e3612041cd85042e020c9c24003834e238405b8087029e08dc3fd85cb1eae000c127824d0dee040438a8c9119863af432986bb07ce0f1c1e68fbf199d3246043814f0b96012c30e85cd046e1fec19a83c11eae000c128894187b2071a38ac5cb0b9a0e9438a804b06691c561d28cc3074e331c1ec839c849b2384043814f046e1fec2e58f5700060944127822f12821c541d9824d0d0317243404715816e1c524a0c0b70b9617340258335074a1c5638a865b0d760f9c1e381c691c3069c47043b19992069c1d84735845e1cd2470c0870762332237bc5c9052232f21d8c24f045e0ec2340c2911add0ec62e4873502020a446bc414f810e093c1178cb5034e053a126c1010e6908162e491b4810f021c001825100f20932043c2411a5209440018087040a0f2c11d8d1d00f201340a9816119c2336c0648cbf1a4a063460b86f6873704041484205848234c2043c241016e34c2001c24f000602d40578cfb206232c2001c1a7010e03bc2e585cd049e08bc0018d311b36343c8188237009633bc66487fb21b60ec2001c08701de093c1178003040a0e6c6848d0b19850e6e11b87fb0b9617242e6824f045e012c19a83a5073632c464883b08737172c02581f3039e08dc077824f19de172c2e687fb066a0e9430e861f045e05d439a8cb707361bb4326805f042a334a1cdc73707ce333c1e381951281081665a814f91c21cd2001c0870b9617341208d27008a000c17693d28007021c1208d27047634741278cfb11c20134077861d0b9617342d48d2d0792053c02d80030052336c58181590122338424f8cbf065a05f4692934f07361a040a1848904090e6e35d8737040b081469b414f879219243298fc10d76) (ReplayFast.packedGroup 6 0x162408e86c3156e170c0e08aa3226616143188ab1098a13742e99283153212948108a6f1e9e11145468b5720521f247a38a0e8dfb158c52e90430ac629743618ab70c4a1bf408e90b08dfb1b0c55b811d0ac629740e08aa308a6220c07a8a33233e30e208ec11d15721b0c55b89070dfa158c52e8a4905561c7237ec6fd15561b0c677411d8dfa2aac3618ab723b604740e08aa31a322a3425586c3156e458c66985850ba62ac208ec60f0dfa2aac2bf858114fe266408e8f209a33158c52e81c11546069497a4ca18e4a170c25690850afe166434d46fd9a321c1c37a89070ac629740e08aa3034a220c361927d1ed22a3478f8ab10dfa1d5c36290030bce36745378ca115320fbc88d82fb05fe29fc88a84c50c620a9c1665115891642561c580869b3b400c2c4890703822a8c2b18a5d034a220c7b48a8d1a321bd43e4846b1b3a139c26e8a9922360bec43583889b3b03d40798d9ca007241c78f8ab10dfa1d2c78181c11546158c52e81a511063da4546927d1a321bd43588ab9261e371c07a8a33233e2ecc54c84b72005371e1f685bb1b8d3c7e0e08aa30ac629740d288831ed22a3493e8d190dea241c361858520fe17ac987800505f60d1c235841107da10fa68cc9070d862adc3a686fd24bd241e2b18a5d03822a8c0d288830d864a7c55b46fd8d862adc2e985f88cef117c08a86768d87070455186c314fe1bf41f0822514dd1bf6397930d151a070455186c314fe12b48a785c90ac6297448386fd15320fbc2348a6f05fe104437a871908da458428249078d8629fc9868a8d22c6171c0e08aa3095a158c8bb8a5c8dfb12dc3088f1f141d1b0e361930d15191b0e1128a6f0d862aac261914f0b92070455183030dfa16044cc82a501223c84505860f15322ae4242838b07811bf63618aab044a29bc18181c1154612ac8b185c5229e19e47ed86d70b3a14c42b689068b6342542d88d188d8729242e481c11546158c52e87c923f2220c0d286ab151a1bf42f085ff22ce2ae415582cf0d861c0c86e84c5098e2a648be861107f24dd47b28f21222a00940ea8d68a2cf1f243558a8d0986453c8a28a9922fa446c17d84c30a7a0f146ac808b01f2305a8a2c4dd228a44bc8b646ab864a2c2c29e85bb0a4644746ad91c884cb1aac132514f83822a8c1128a6f08a2110c9955003893642845244f8384163e8c5d84cefa3b62ada2b1c563054649e40e08aa320063e0c55b8cef1572131c54c8611096e453c1278998a29f33445558ab90b8616048ed91789f07158c26282a30f9217847c1858904a64de27c1c1c115462ae4263929c8ac7158c55b8fd71106493c677c7c90d5b16241298d3c8ac7400c127916313320a8c93c85c30d5a29bc2b18aab0b02383c2b4874d22f23e0c98a8ab88ac729bc2f89163000a4ccc2c2856324c62ac2356d003049e1ab454685c322c6266493c8cef14fe1d7c55589070b0215ac8b34cef83822a8c2e189990b06453c33c869b0e9e19cc11387190a0233bc17d830507662aac96085428d5b070455185c322c61f241f884c11ed21174356841d1b124f5c4418a7f141e0c3c19080e31556453c63b874f1e4642745198ab1040e0d1c89a8156a0070704551900314de08949098ab6a6672664507858109863e74555532f898232ba801c1c11546113c2289003156d4ca62ef90cf1f4a43aa2b1c563262b1614558530f898a4422971c2a3277144c61528db681370a8c04d5109a262220c8fc8ab722120704551929f888a4ca293ec1c1154612ac9945131a262493e55c81c11546493c55b8453220d49e615181c1154612ac2528a8d27722a62927d0d7146629241578257107d44c60e08aa314ba069455c924f0e5e117c54690dd22621c82927ca5d03822a8c55c8ab708a6410c8c55213888a114c99550dd834a111c86e50039fae220a0f0c20703c13d6625e8f58891b0fbc801848d01ae4c528dac4af242545ee1a385eb07e210fa86dc5c322f5434e0dc908aa10714642ed4829a16229720e0d0d303821f246a741c1838229fc8da8a6f1572420c44190ef156e20a4220847321b62a32414d0ef156e49e4841888321a620a2841ca492106493c52e4f438b8a157c28c857f1e8641d2841d1b5210649f294eca0b1531420e55c82ab14de115497041c1a53a2adc84190d3221a1f240de81b18362305a0d9d10d0366070460b529da1a61194904527da1de2ada841cab921a644340ce9209088246d453785f1249e29740028aab0ad2420c3ab91318d8a44c293cd1b514de12e425d84b1151a29fc54c844905fe446c37887551f06497e55885851ac22ae2927d0d322a946d623190d3243145de220846d1ee245860d28882a29f3fe45514f2d8b9a3cb28a0d02d276d44c69db8a48a21b12ec28850dba2ee001455550d3a1de2adc26290db21a611042699108a1b70f7c25184bb09624a0c86d5109a20e2ae286dd0ef156e170c26287c909a6135455c90e50ede3d1c507869aa1a71f244dc507b889245da1e1c4b5072e0c541e150498af216044e6476b830205fc3b5502f8b8a171c5e350238a4e08b27f8c4bf08393f7e02493369fab03140e24f7f819632327aec61121a53d5e25e85149e8305ac1e24d0f8a32330a671cd0f0c6104561f88d89083a0124198802105e20bb4175843f033204547fd80ff19c6002484d4f2b8baa)) (q (ReplayFast.packedGroup 6 0x2eee1fc84dd1d2e16240778f54976b15fc2bc8bbc9653003c59483f90bce137484780ef07aa2cce5ef8ce89653003c593d013099e353a4a2c2a30c1e4b2a49fcfdb0b2a4942402c4af060a122c2c985952082448a401cf1f22e11f7615192c2801f003c53241b1a08a13647a3400f83621724007902f0c1e3c845358a67094e17944c585850b0229b431e870d0fb91a962c28bda836306c4532452d8bca16144ed93c517d106c6533852d036240bc8af86a48edb45d45ec46a594d619b453884a70bca18f43a7909d0b0a29b214bc57d17c506c6007902f0a5a29ac53384bb052e19b42f284a707de41147ed82fb010e3e1c1c58f15098a06c4845466d8b0215e44ee452d85fa003a1d6c4c51a7d0bf630780031e410a5e2208cc084b3096487640db8cf619b406d425b8e8e14b488d400f94c6003c53242598d4a1cb2007c00f205e096412d876d04b62f5418284af127e1584912425b860a15fc90242598b0a2f442578be117c614741c6857b0bca428a007d02f075a2ed45db8b270b0a2efc1f784a71772201440185e5177614642ae85d3177a15e48ea92250d3e1d748268297006e0bf437d86d104b6096400784910a92417c91647938ad615744a243ada05e0eb45e88bc317ae4cfc2578bd5244a15743b6c58517a50eb6594902f09521db42bf83ad179a1e4c5e443ad8b0a40bc59983ad17de0e3425491d0875b15fc2f285f307592cce182857f09522cac2f293d117d12cae1c692208f271794813476d89522ca481785e5178e2f941f78be30af60e343c9858517c2174c28e876d1b152ca65978b2b165212bc599838d23a1191e1c6830521ea110488d86f90dca423214bc51b0bca191c14b8cc88be7146c1c683ef060a12bc7ed92250f2645bc2f9876ca40b481456a52798ba63c42931c4dd22d91f4e15d87d2a4bf022c81d52598bba03bc67445e58c1a182459942998bca0a9c14c859f0ae506260c481789e2b182c78a525786263fc241dc2db10753bd6048825109863cd40bb8ef526fe0e54349801f0311494e17283069cd315fc6f84e3d9c7a39a427b8e64891b12ac263848c9b2712cc6c9513d87960cf2777c11d1dd315ec7884df18c1637c2245c57f091531be20d8b0295f312e457c4beb80924b324a3c9471dd231bc2b68bea9dd3159c2b08be4928f251c4ba855f12f51e763ce8df91dd23bba85ec5d30baa24626f9c5bd0b6616e42df90bd0ab51e7689e879d1be5363e2b0821888ef11dc6c740cf8b9a033c20b8998a49f148c0e7853ea4570afc8995229888a263a910cf67066f0cdc846517f98c6087c5ac4ef580f645fa352c6a511e1396672c84ff1de93bee87583329c0301c403b8e008927124c1eb92588e133bec21144018e122c921ffc6110b8210041ff8024a43b4d2437552139f4a03d410051db80fa3cea640c5cd19013c1677e8f05236547268e48e5509e6395a8e5d35f125d472627a8e56a36b242c8cfc1e51339465601f8334a313181c7a15179832e062c1708fb4a0534f1c3184f9182de432c6774917922e2474222891298e740a41779078846b16040f28234943706541eb8f91004242b2508ca1b142215f46395177847e43aa83ac55f0a3241d28b3c4c7154545868b3916125be2a1a8b3c87510fa110c43c516188a2111c532514f8b8a4892801c45f193d31463108c508d5f0aa43579002a283114492951258fce2cda884c5d3152d437e22290f297372e6c536856f120942c62e18569244942162e985650bed3dbe15582ce8a071c6435f81a51ede46542814bc98b0a2f226c4c4411b121cd2462c3d911892e6e2b28b9aa087179c26986310f7240b60c68ce89293257c4c1844912910b3e167902d203540a6814853c926724cc2b5856f16e924ce4998934a05335640f68542a0430bbc963500385524ac259ed1f926992ce659c844516790e160328384916722c42bc88b29f67188417b8540925b24a42bc892c9f5b45046b04f75899648227a7cb610f922e92346c4dd251a179c318819319d1137e12582491cf503a626f868c81c303840748024920f05f44834f1f8afe46d23e4c1a50f910dae016836a810702e40414e4d895648723cec35b0f3923c62be88f09563007c5584dbf88de36fa45ac3cb116920c62758830957f04b455f4dff815e4be26cfc1191c9914962f585249b3b11746c74d1980e237fa677c1911f591d062e3874098730d4489241b587f206d2614c57923110ede25383b6957312ac9154ab78af248a2558c013275d0ade0c182b69557186c6144aa389564b4a54cc6111f652a3625d930494ff12dc9c14a6f89d64c2252ec4a72555292612e9256946715a48e54999808e3dd2483c0b10351220e120804283eb011c0128f8503ea0c5c9224829808a0bb41dc833085ab0b54311471d892a3cfa37ed0df1d711b0e07580e32269158e18d83bc891712b418284451b3d0eb62ae8be883831a7c56a86fb075a122a08ec11d0dfa1b0c55b8585244104760e08aa30ac629743618ab71572047438e91bd146629243e480f511051f269db902d1b491c760e08aa3157244242638a9907f21b0c55b930f0dfa1104227844514de2a348f884b315624f5c2ae8aaa8dfb1b0c55b81c115461c7454684450dfa0a9c08e856310511c7637e82a70d862adc0e08aa30ac629747b490b311051bf637e8ab90bce) (q (ReplayFast.packedGroup 6 0x6fc57c49778aca255a4a4c94912ed26e62318bc492d7070c9a748a98c1a22a24a1c94312d5216e42d856511a925f62ae856b120925de4bb856518e1254e60c856512a1253e2ae856b12da12b44a949498aba15ac4be49438aca318249cc96d153d1e4e0d782a3096e052c67080932635072e1fc81ca8e2b214c2b2855d0e2a216a336ca330f2628cc3368942911f11fc7aa406180c2094c23f858717a91fde15190ca8b5312ac257894e8a9f03ec012442188ba45ea20fc5cd0b82186420f42778b9a18441f985c0830f0c841c4803b0841018607a80608293257c2b58c4280c3161c0a4806108fe03f421680ab01864aba02ac01300aa0e12030c58700c209dc0c34207a646284a0c3c061040e05242a785f105220d1c1a785a90852061a2aac39f12c1061e103822d0b0a11fc07e82c5015602b444d886b001a15546b58d811ae635e46aa8d03030e014403a8249111d16a61a3847f23e216a42db91d9080101860a4834701f616147bb8157234611042f882910bda11fc0ab827d226a0a9c64e92e100c20e0c02587f7121524ce49c856b175108f611e8bb517c5231e26085bb0d86107a0a4c58502922cbc49992e105562dc22a6c4a709562d4221fc0031f690d26901811c847b2ed42bd8bb8829317c446381490692161407a85cd087e0a4411e443f8a9e03f413b8a99200d08f611e8be08693231c0a483f10b9a11042f6847f0b0a03f421f834b0692153416293b315a213049d341498be22f1c93d856b0291231e220847f118e12e44dc8bd8918f03d45e385e50b0a25242208bc50b8611fc2c388c717b2131426a90e501561dbc9e3851504a2128c8f2869a97c317b413e843b1eed2f662c3847f227e2f5607e80aa92932f1c2f88be712912f1e2b785690892255a5e2c47f176748249e3850c96f316ec21c815696eb26642114b71947615a45224b63897a351428a4b2f94e615a45574b29861e009258cc3df210d2b7e3068e0e8fa709fc3e94ad781c62662569c4cb23e911ee23d8f58899b13348aa4a63840e055a384c0e30e11268e25684ab17f124f63038f949167181c3048c74915b2abc6d2887e915318245b1472787ee29c238bc2fb0d5f116c87b425b87de096a286c4bb0a290fde28682a30d5e1c9c38b844114d222a40738d3907ee16dc64048a988a621d238bc2a3159235843a58f03115228ec1578a6917661c5c53348a99ac21d342f28adb15b222a43088cd91902268c56984ad1c1d22a656c8d610e963c0c9da8ad68e4f1abc8af86af144a2b246b0874b1e0628ec1578a691766299c25b8d610e963c0c1578a691766299c3a686b107f21c9a413c4411eb11db625e81bf20211abe2868a25159228ec0df84bd11663cdc26291548a1b28943578ac9147614343b68b731ed222742298da51e6e1d2c263871716e11db67b488750f9229a2286ca251476003c3f386af1592293c12b84c10eda1104456850c8edb3cdc7d684c5033a351a357ca250baa003c3f38ac9147622a43b686af16ee2dcc79b85f9098a131c3a68b710d6212dc8508d528d5f298c5e288270d5e43e42b5893c8d5f131427a84c70d5e2f0c09d84b71aa5298e413844514d11db65e3876d104d22a651d800f0fce28945648a6b1152293a459c4410a2922a653284bd04ae22a40dc88270882143c456c4c5107d209e12b88269153095c2e185e515be110422688b314c6129c25788ad1eea22a256fc2570baa179477e8f371f5a1d34262819d0d6244349df8bb502761b9c59492509593003c5394717855e3c0c7f58717098a4ac409d913894c7176434d86a904cd1f9e3f38ac90fce2de458c47e7a24a0aa43f38ade93bf0774115452d8b8a3f92007c52d261a003a4ecc58125b5275e2e691288a5b14b400789bf8b9a183c89444d78c1e3d8a0d8c4d7036114b65f7852d10e919b62b28be08a5b2f54296866d001d26c610f904e8cdb19b4131868d1a7919b651d860f1ec6262c2f38a4f14d234f45128a63034a13749468c81023a3eac3188155043e09c47214487890e3412296cbd50202003c3078f630a5a19b44d88f1f0b02277c22989d6936327642c089bf13be275c35289b093b32dd45f28bd9165e1a960d291868cdb14b4080866d1e3e29c422986a48cdb47042f2869b0e9a3bf4538452d8c1e003c7b1852d052f19b414b89d88a5b14b4538845314d114b600791c11b16179434d874d14e242743078f630a5a28ea6c5c5e516ea2b6c5ec85e91b153f7e39186d3209d3c7e5f291c717b1368e25c83f31b464a4426791be9e1f087c6824d8f85b640a2605c2bb0566302a67eccfd1f1e2fae26c8630831306240bb43f78982368c20f842507ee0fd41988beb008a06226c6c2fb1b19362e34d850297d72fac1984d3fa3e63cd269eca69094a299a531ca69095a298a664cf0f02392fbe7b4800e97d30a948334bdb8186019a5ebc1d523252e8e8008ba297ab37a40074bd3898211cc80f4bd189b2094c60b4bcd8b1234f25e4c1e522a21cb434c8d8e8d4b17948f586a4976f11946604b33860a22a2594c4a7095e2eda4a2c4cf25224da424e400f9652003c4a28b29001e0fe426e916d24b209c48684b2996662ca400784b505463c7459a8589211e34f42c283971b6606ec0458f87228e3f7c0bc4b33801e2c9c1fc85e709ba423c07785851b662cca594cb29001e) (ReplayFast.packedGroup 6 0x81a5d3c47f0b0e2e460798f54962311ac1c14a6f94de23f2500d15d00862eac5de8d5313523edc6a349c99e0a26a496e48a59392270a126cefd0eae1b143a6915d26a60b345008e0f049922464528863190622424d4cb11135215e44d54b118afa160458849c99636320c5c84931a09227245d3491f808603a45b2856b126624c4154891e9aa7354c4864d558b8617445b28f949aa72eac10f8ce496cb010c487856b01d124c6498856b16c9353e62380430be22eac6728bbd0afa351c928856b122d2b0e474856b140d24b62ea80430bf24b843a582af1e0624b42b59255276a2d4a486c043121a15ac5614d4796262c1c22292dc9223010c4888ae69a7b27ec4fb857d187d33f62f5906c99cb010c4d4856b11bd32e602192dd24a2175463a4c798ad628ba63ac91f0ad62c4a630c44118b70d1c9b34c478c0e18248db88b2977b010c98f8af49757010c588856b12352d9e306860916cd2e6e2c1857b14292d066108b4115d10e0e1c18b9a970737a40024b4193d62e0c4f78b40923325e448c88ed125627bc49b49dd9f3a00124e5cbab0afa272a4e9cbbd13a615ec4ee4bbd8afa160c5de43f78be20fda608c4bf07810dd677183751bde37925ecd3991bba0d8475c4b3f96b212b459f4ba98ba218a20a5ccfd0296133c6744af195e212a45704b25823a15f44c744118b36104249fd273127d2b6e1fc933487070e0c2f8858500092a6610f8fdb0b3a34ba537c11d11ba242c47a9063120128065d48c7514262d944f7c21f1df1273656d844915e9230e22a844911850e0e02185f107ee15bc2b48902825304a409782e086af183430489ba80c329bc91a84a71401010e03080430c1e17a41ab83f10b9611fc585838303aa27342e5832b0a762c924e6c0610b96010c307835707062c2c1f885e908fe03ec672438381f631821abc3570086018423f922b0b1235dc05580c307060c8c69e438380860d5c23f922b0b1202ac06183828c5f49dc4f7857b13990d5e02185e90c1e01842e5847f245616240558357182209d4317853b00962a6465c919924bd18be23f806100860d5c5ec85890be214f42dd8521069a2f943178bde98230d5c5ec80610a8614fc291820b01ea09c45ce87f918b50d5e0218bd90bd2183c03085cb193618c463c8c4706ae304421b81d486af010c2f486310b12018429e852101ea0d34299842d06ae4a2c47c4c4780862f642c4922b00c217c429f8c4701ea223c1484d4589824f5a69ec5cb08fe03ec6ac91c5087210a41c34383871210c41c14ceba0f241fa672c9992239304602185892456012c49a81ee97cb134c6a74bd98b0a010a5bcc4dd19d52dd625e8f5095a7337c1ea8ad295af306c26292ce930318244c0485984d61492021c06116f211fc021834581f631ca0e1c463255d010e0308b7900860954672938e80872164030804316f233942c680a903860d12288c2dd0a21252e009832b18c22c2c2e5847f0a7a16ec2da85af16e9090e2e5894b23ae093c79c8f8d04863c2a4a5c24f0b9641fc875858722ee0c547858be527651946071911c8483290c1558a5680872de403085cb08fe2164021831f1aea2c2c2dd85b50b5e2b5c88e404380c22de412080430b5203d442b847f01f631cc8ae8d3924e64a3c92845a98b522f6425584ad0aca252a2d4c6510b5212bc2b28c1092e331a42b289709a73283c96e485980c22de407d8858868b11fc1a280fb18e6479a1a2c0a3068a4d9c2f7824f18be3e6c10083d9013a10a42e5847f03aa3ad483c838290b311fc2a18bb120f1215e429856510b21944229885690b3111442c4c478a4630de1058adc92ab04742bd8a748ca330dc2b289548573311c2b2895e808703d40308b7920fe17b487587fd08fe35dc2f8865120fe0c442c390eb21f6172c151888f057206bc9d9824f0086317c7c28f908ca30a44006865099cb41fc19190eb0bda07bc927906c8ffb0de490990ce86ff15ec08e424184820c6c696847f19ca0e241bf839f0ff933963b185210b5e16d42dd85cb01f610c475a918499c31d8c2d785b50b7634b48d085cb049e16349ab83dd230909063b185af0b6a16ec18d8d2d0b9611ac1c4837f26ae09043fe4cd981521632630c47f0a8614fc1958d5883a716f40e94c199bbe38840818e4497f714cc5ce854297f30c5429e4bef8a860c546b441d383a614fa070c52301c12fae2308c9e97cf17c40024b798be2001403046518a3e17b42e5847f1fc24a4c3288b7897cb186485682c5078209047da4be38bd20afc5f54be18af60e348f44bd9895612b45fd4bd58afe15e46104bc790fe1f245224bb9861e31da5d2c57f22d125ce2588622926b11fc7a3485d8cda174442e89350aca2e945b082ab11124b840ce84411ead24d62e88929126a256615590d490bb17442ae856b1256217449b82ab25c22224226819d15f225624b6c93512e606942e9905680c325b448180610aca2aa24b6c06112f9250e4b6885b12862ee42b28f4e977324a43e489348d83250c2e885f1177215945d28b6125361b048154bb98ba224a449a895720561114360496d8aba15ac4b6892b10ba1f2449b4bb5976a15742b5896d08a621725dac85b08a6250a4bbc44512ee4a6a5b8c55d0ad625b422289589347253c4d1894296a32e942b289348387070c44783df19c92cbe00980929467)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2489582b920620b447558ea91c1a0ea4059921d07cd0ae602180a9058e14ac2a184fd05f6010c94485f90e9a1bd438a842f05721f842b293968e2b0d3c7568eab1cfa398c1be81e91bad1bde1c1805508fe093463985cb0a26010c12786f70c1e44ac49a84fd22660a9c38a85650f52175451847a98bf21d5c36282cd14b51c5685e85f90eae1b1416688f685a310bc15c85651215093628985f1008601541278289070624dc12680a90b120b1c944894905a2202442e42d18086243449c85f90eae1b1416882ad18f223ca168c2d11d55093602a851300060a9437b860f2256188c486824c8def144c2c646c192fa1b02168c2d109ee462a289c04300aa0e0c289862f85de16a61048cfc8a2701541c1847f0b0e09447a3851301e63182289c0550b0a093c48f92e1174e4d444994503832e18c227ec0f110ad093625b88df0086170c5fa811d049a15745ea8a7d15162a5c2f98a46849b29ec2bd824c885f010c15c8565121d0ae621786f6829316ac6f94055857217340a4860f00aa0e0c02185f11bd2194446f8891127223b449b850313da3da42f3845d07e22ed414789df1d36354c7608f9f09fa461a281c3191f0e095215cc1490706144c15c88ed02920e0c02a80430e2a028405f8d5f0b52245c42b85e719d2131426e92830086140c2b285d324a218bc95087a910aa15ec42f45038b8624447cf869b16122b3c281888c8e2b23b412a42b982920e0c2898055122e23b40a485890e2a24b402185f10516015449c820f10b60ae40f887f912d924b602a897c92572e7c2558b8e9253072c26e8ce8849b0934928491791da05241c1846b0b12179c02182b91f6a0e1c21d8ce891db052423f86ac8a2711fc269858908c6326c89f8fc30a2509362ca85d50ba64a641268ae891bf1834304900f16cd0f762ea9200857311fc7da886a849b487c587414980aa237c1c181490ca20f74126927317e6457402a804305724e52328c47f098235d418f894b0b7619446ac43dd80aa0f7446fc58d07be45540b248ad8afa30821eec3dd00aa215c12680550b5234e21eec3dd11be015445648df849a01542d488de87bb01541c1804316220f72456c8ad1236159453748ad808617c448c8565122d0f760db82a30b1a02a41ee82c9070e047c170424d82920e0c0bccd2d22fa4a5c3b1414980aa2524126838308fe05248ac93c715f1052612680550ad60e0c126814908822c744f6805508fe0e140bc88ed115a2a7c22984ad117122b64568a9e91db15744768aa108a612b445d48ed8c0e170c34d874d15423694440456b9ed2250a0a4c24d00aa0e0c496814913da24e444882af04ae15ac4a984ad25b915ae2e1855d0ad6253c47681df12f10526021928913da181c0a49250849b0154126894889df0fbc802424d849a13bc494805510b924a6277824d008645547ac84c5088217c41469157195913be126805509de250a448c8911252157449548918ad615945b044ef80aa24e438a89a312fa163485b9303112109361c188090c0e010c02a9289121a268c4bb8b65058613bc12649a393462b0a4bbc1b708fe010c1c18809070a015448684c31e3a163405483df07b20b2424c800911222b1c23589c892e3010c589855d162922b62e189ed0c0e1a6c3a688ac926f2d442ae856b126d24b68eb8fc4923747fc54549199612111457b491197362d0246fc05500864b743178f0511be15945cd8ae891bf170c48c890f12363e5c46f42b992e2111415c490d96e217c44bb893891230e0c02a8ce11402252449692dc80ab010c1c18055111f13047b482078bd60d1c22e83f11efe4c920bcc2a3098249c407381b71fa605e20a4c043122212b461a40558b0a081c1c1847f00aa46842c3888f16c611040a48a91095e2a0a447c055070641fc18891a1040e11fc5fa8ab1121a41e227cc5cb1ea106f695f8a87095e29e202ac20709460e0c02a844109f2202428a81bd18c113e61c18055040e010c2f881f109f2223c14482c3123e398c95f881c89f307c41a38441008617c444882890586247c7558e6309f22072448c47f1e3a0e141c091ac9117224444541498b0e441c26290a480ab0e0c0a482070946010c0f889b910124c1423181bd00a924fe49f8ae5095e2bca49fc4ad09562b820a4c207029224fc48f92e082932c84255814889df010c2f881f105123aac731881d095613bc8c58148911f11fc1c2820717ea1e4c2c3888e927f11fc2c38f550546010c2f8893e939307c46dc8d351a2613f440e493fa2f203cc14642078b0a081c1c1847f139246842c3907f05f62d8c8ae8441127d272610384bd070620244e484410a2a06f42208c5b07052e9e0218c749393081c62389c913720e0a586cb0d088a2bea49fcd39127e2a42561d15d139327b465c4207870616147ff8206921b493c67e43858142028c7aa4207840e27b48ae8383008632e42209321255e465401182090a4901561a385eb00aa32342dd8f010ab600540318384849b49444e48930840f010c2c282070706468448f890d158624cc1268b209587010c2c28207070646848ae8d55126234f44e48445158615f42c08c62921b170c5d58ce5121a077c2cb8d4e849b0524222824c840f11fc1c185871eaa06bc129858523420a8c8ae80430be228042ea8ba7051a318417085f9054e1d349708aaf1c1e) (ReplayFast.packedGroup 6 0x1a062f8828b0baa1a042e684d722560b0c11b8d6c8d031304450844f113a4f5c997924d114518be031844d14a6018c22984550be21304317846309820a9432189dc8c5f018c22a85f10e4e18bc321cdbf0b9a135c89591590586184496c80088c5f018c2298a5688c74f5c5b942d38e2e48ba09ec34f0279018e08e806310de018c169445b8afa2612169c055144617ec3ab86c514420b4c166902b034a0a9c51b8c9b14590fde15284c3237227720f4c74d0e4a1c5c7b341d180da431c84b92fc80c70fdc2f8828f00aa018c0e880051936065c16041d188c63b12031c0550baa17d43a686b107ee17c4147862f0d0207a462f875b111a190c7c28063090214cc60c818b01fd018e0e880551d3a116c83f91a119fa018c2d446438b9617c41478643000a183c26083f10bce075491e81ee8c87074402a90fb1d3a116e8a69071278507a61fb85f1051e190c0f485f1051e015422d41e9a1d6172c02a853f1b0e150c69685bb0b5e148c29083232482225c0f4857d10ad1a9607580e31ab1190e1fb824d0be213044ee861b000a43ac34085cb00aa0a3c1f885e72482190c3ad46818c5e01542f8828f0d02074451c8989043e3a72340c62f07ee17c414790eb0d4a1c242408e6711ee1a041078e868e1314fc2a18d2d0a46148419189c9112e215a352c62f07ee1a947c08d8301d6038c4168d588d4b015430489c9250226e45be462f80aa17542fa87570d8a0fdc2f8828f054a3b7c34687470e12116c3ad862f229a41c452388810d4a2a823adc8f5109a1a944804709854a172c87593cf0e1200144ee84810c1e399c5d88693041a0e7c0b68cd71d0e377c60c8211109d1d1e2f883f7054a3b7c3468055051e1d1c22d83f70be20a3c317914d11ee41c452d4747854a172c8758709000a2774240860f1cce2ec4349820d073e05b466b815f1d0e377c7108e450eb638ca384d0eb045e07a4177820c8d1b0a9426089dd049a31cc18f82ef03da1c22340c2110f12377a0f4c52b069e3b142a18e6b1d1620e46f081e91d85190e762854310721fe222dc4811d89101e7d48a1726fd0fde1fb8a6f00aa17542fa874d0d62101c4bc887f0be20a3c22d8a9f1572118c3218fa91072000c006912a8c8729ac5448a7b065a0bfc6b886812255116e0d291871489101e1fb8a6f00aa17542fa874d0d6217c41478979054a135c22d8aaf178e2a7a1fbc0550baa17d43a687251ece43b428d857914de1d2c78186090b86190c346928112fa47bc20383f70e8e268c47a91b3233d1a36537864300aa17542fa874d0cca254c3ab86c5279e28fc4018a3c8c8701542ea85f50e9a1c947b382fb14de19941f886af265e447434680d712a6135c5558ab10c8621dc9b188748c871d5432181a5228246f45394ab194d24d8c53c4aab91f64d8c47c4a6f80aa17c41478a590baa17d43a6872514de19942bc851b21da3d9c0f182fb043a2ac455c846315552ae664a8d7f22552ac67b382fb0baa2aac9978a5714a2122c5294aaba6ca2942537ca5921da280647b81e51311277e2558a2c88b73cb422d8d7e939315f42bd89c0937325240e580fe919334ac47688c893473bf43a686b100aa175479888030a3618242e1885f11da34ac26184070d821d1c521498184ae28e2120c241154d0f1e33286b113860f1c58d821f15be3414251848707162de24bec0550baa17d43a686b1131e3b9451f468d80aa17542fa874d0d621a344bcc9951dca2912346c0550baa17d43a686b10e4a18242bc8f671e560bec44686af0d1a264c7728a428d1b01540d290b3094a13ec8c3936d0d1a290242fc85f131925de1c5908e92a715e44a9496d801e2f3a4a9d0150a363cc44a7c1e305f608724a5c4ad1e5520162228804928f0a9477a466d8cda251a309c5910c25018e0e78062916f02e445b41ab817206aa448c0a3112125260108ab09287186455549398a422fe249bc0731c0124d61fa8b1e9267186c349492d8026186c30c8611007200ec0c4491f894a445248bc4ab1aad24463048d2e921f171466e42f580420bd233bc5e10ced23b62558cd291bf00fc562474185fe1d02309c613196d21a60c0886880c70054031482f9fe620ba45bc3cb160906ae0c081aa8cd7041c33548a58af22ae2355c82d0d5522460538c3c911b2184772887090bf3b9451e421d97d2087484c485da7521654913485b90b61134224889c90b7227c22a8b6e90af01549418bf5250121561818301116d1f8640992808f53015478845a18b86146c91784070b411e4e308876515b51c5662184ab18cd1bde57a84ab160d121e12b8ee5043e0a7c2438b8a8d83118c8214651a05a18c22fcc4631eb115ae23790f68a2702843c944fd954212ac545442f98962d3c5ca8ee513fd0f9e53e84af15150f1e4528b948707240422288fc85a328b42228a28857312cc9eb40898c0e260202ac08900aa135c1c180890ca2144c2e68055008617c44a4824f05120b0c48f8d6d225615aa126c31f0a8502261268055070646e404482fd1292010c12782c3123e17c41448d6d1ad644ac3604089849a0e0c02a91b901220e94021824f0b0a0b0c48f822f069e17c41448eab1c1a02cc044865b0d760f9c1e583471d4d093602a822f07060d3c02185f108fe093c1448513049a172c63982ef0042083455883a10dee02a41e38589058e)) (q (ReplayFast.packedGroup 6 0x1824030864308c60a2c2bd806100aa3c4486d85d3161a161448c446380aa018430492810af6289a154cf69127d0a2e570844515c9099e9058af484b715e42bd8ae6840f17dc3a6874f0e4a243a0f7c6f504b5018608e848700c6118c1458beb0baa081c02a85f70e961a9c3a686b10c1217c420581ef09f600142d082a900c23c442be8267136d01860308ee50a990aa62ea85f70e961a9c30488ed0afa261c133c2a904cd13ee243806308c60a2c5f5840b0baa081c02a85f70e9a1ac442786090be207bc00285a109f62c9478844fb80c212947728b46890f118c217828a84cf175412b8266885f17c41fb42d3a16a3752145c7090692018c23182070e12102c7b485d500aa17dc3a686b10c123cac21788ed05162d647728a068517175402a82d3051510be031846308163da410387090baa01542fb874d0cca1ac442784fb094a10bc2d08b4713e6121c616470988c6081c02a85d50e120bf42ea85f70e963c0c3a347098af217dc3a686650e4a0f1e28d922f129e43b2103c06308c60f1c5f582070be207bc205800516ee16142d089810c12175402a8709119201542be89cb23562712384c60913862e345c5857d094a3caa2d0c5e712510f1e103893108c618242ea806300aa3da420585f713023c443a6874b125616841e342078be2081c1fb84628d03130c0f789dc840f118c03180550baa3da420586810bee1d343848b9f17322e3c1f782068e131c9463e8f668d030a9481981cb216e3d1a205c4670815118e340846300c6119c30485d500aa17c40dc84bd1ed22024676850f000a131426589ed0eca17dc3a58f030e521c223b2cf690ec9204e28e85da88c7207c40980550d02018c32185d50bee1d2c781874d0e4a1d3c23381b9097a2024660850f098a132c394885108c6307c8f78bc090a3170c61992391be23002409c813103f0a9434085f1097a2774340880900c5204e340864300aa018c8f187658c1212f40dc84670a1e132c30b8f2a8e2f0f548d646818e2e1a042ea806300aa3da43b285f70e9a1ac440f884f08c6204c4f3484f93ea3b945a4481f8baa17dc3a686b1088a207c4f188139dca2ce238bc0631ed21a0402a8813109e1c5c2318a788e2f175402a85f70e9e17c42e18bf70af637c438b8c2a909f015403186811ed2111453a881f8c1215ec4a548138c12204c8f0884e9027182422288508ecb1a040318f690baa015430485f70eca1d342229389103d1a060318f6910261a0477e874d0d62015442f86090af6213a42dc96303fa3162409c0630d02015442d82a51dfa1d2c35386090baa17c440989dd000a128c2c28d2b0af623ec53e91211479216e0318f6900aa216c23188630af229ea431c609109d118e304846290b71824428d239109f06f4795468180c63da434089c90baa015430485f50eca1d3440fc5c30d3623b42578b7e902711ac9c047658c122e345bd857b0eb712b478846818baa015434086090be21c5c5be8d2b0af6294238bc949054a12dc3b286c198e62772340c0550c8618242ea868112563ba45c046818baa15e430481bd1a55190e7b4806285a718242bc82d3245d18be7f9881288c715ec2578f2a881706e428642d9931e12ac4c941ef8ec634b4291917d07ee07ba169c40b1e210a2e2ea80550bee1d34332874b0c1206f44a981b304ae27bc2d0898e836728fc2558a42836306c40d942078122245a093c57b11d9018e08e812710de018c2268207024e28a2103c063024e1154260820727ae2892103c06309820154093845508a6081c35782fb1bd228bc11bd22f0ba228da103cb0715b215e41038caf213e2c22093c46305a60a2c2ea806300aa18bc2fb874d0e961d5c3588f030d8a049c16c84490c863b9444984bd0d8208dc166464390ca4c2c8d9886c85b3219c7728894824f175402a85f70e9a1ac42f881271dca0b62317c46305a6018c42d862f2616229c145805520361d34358888a88c70b4c231806300aa1a042268a3e88c7018c2268a5305a7118c169828b0baa018c22080550be2170c26087170bee1d3c5c1831f1b7e36ec43d8a0f1be221da231c2d30516118c2ea80550bee1d34358888c88c70b4c145886311464cc442842d38516018c02a85f108aa114c16984630d02190c25c93d71705190e02a86090882327c9508b2d27ae128c795446385a6018c22984550516175423184b927ae293a231c60900aa271c231857d09463c42169c5d500aa190c2fb874b1e061d3439282d30d5e37a417d8f670e8f46cc55742d380c60154169464380c6114c02a8a570baa17dc3a687250d5e0bec7b38a588c5f227c22288a085a7114c304862f094612fc8f08f2a85171754031844100aa0a2c2fb874b1e06190c169868d097a33048d988868d1b21e4222887c85a7175402a85f109821c5c3bd82d30d1a21fa169c05505a51c5e2ea85f70e9a1c94220887d089e0fc443a841d063e0bec7b3887e8c8701541458063089a190c3408a3e8e13486c79546818baa17dc3a586a704ae0aa4133464380c611542ea80550bee1d2c35382a50b9a13043218681103e35143f3826704ae28ea340c45308aa4f5c53446438982018c22a80550be218bc32187268c5f114c2ea85f70e9a1c9422083f1083a0bec7b38a9e851717c4145806300aa18bc340889f10b61114450930b058608dc6b58d6d2255) (ReplayFast.packedGroup 6 0x247650384ad1239122e2458305103a14e216ac2d5046e1db44858917a0361d34392891711fa23ec202811c922f25444ab84af122d0b5616a89250be225a48cf896b051a348c4eb496b97a60b524b4c925046e2aba16ac4bd046e24942f88aaf233e25a41468cad1a42348c16a4969924a08dc55784bd12d625a482e8a91060a2a0a4b5c9ad13e227fc2ea8803089225ac4f049698dae1d4c4add1650bed24a6182830112d924963b6823720361d343928925125241742fc895b25de29d24add3431a1124a653d858321b629ec2578a88924b249442b8928929f41ec4c54929a1b6263c257898c924b27dc4f484af123b27b486d4913929e2402475d2110239238e47588e3070523ae797891a91c720740f29228913f4cb439b48578b0215fc4c647e19a7635441088ca88f5b238c4754411a49642ea205c2a31eb90b4615282d087f712bc22482ff082108de875823707f61eb463980fb12490fee2a18925046e256c29f832327760a4e07d8d58846f2f9c11b860f1ec62ec41528693011a2bb211bc92517ce17a414980550be20fec494823725061f842a086a50c5e1e7c489840a8fc30fec4ad8be7124a183c07d891c88171e7c3f0423792923fcc11b8d59113e09dc18b937087f70a4c02a89690816150c2f8873505f60fea205c5f1052625a4240840b17cd0fee2fd83fb10ad259e8b19280852725cc25e829312cd25ce4b38de912ce2f940088aec92cf12f42f880050b1a0f7c85749139e22174c48944118b8610443a685f50b224a92208c6f50821256e875895b1a8a259a352c5bb0d4a44724b3c24f12d20a8c4ad896705b632cc15182530a862ec47e9907901963e424b3c969124a0a8c129854312ce3f4c16f8f9101f62c0a4b4c0f51249259e29f8bb1186d258e195831704b5256e2f882a31252093c4928be70fa60a8c8758bb104a6256c2a182df1fa635247c8495f8982004c075818892b70aec1058add0a7d1f867f990650fc1078612e81e092a70aec2f48ce2929f45a447d494b9ed24a1c43e493f851a0032492c5f1124a01841518928926312b486d492580c2093c49885cb00c20a8c7ae8b0121d6249449f8055254e219a498c061049e018449882a30be224a2498c9250baa01545078930928b184427c4931a2c606f47884925924a0a8c030492f898215043529110925715ec4334929898209344ee4927823a182443349258b9640649b749158c123ba2489ca6d089e2a82208c4110d350e66222839891cf24544b3896911ce320c49348e59226257c47289251906256a48ec32b062e4eec12d49198892446a471c57f0b02238a48bc5d10c0e406c788874d11d6383c2bf88e291d723ac2c18950921f19144d248ef8b123d1a429c853250123b65048579140d0ffe6ac83fe90a749e442943fd8bd20ff47af48d58036007429448d3857e02aa464c5e9085a18c2119c2330d420b32458cfdf21d922ae7a980aa914f075466a46a98d361aa48904867a502219c78848a383ca1ee235ecc8b0d7922863a285148ec317143b0489f9f66150403d8d58913b18343048b6a912f1e6c3a48528912b063431843fd87fa10dc7fd86309127138c077488d8492091c74848638ba6235238fc71f10c5222e61784a7095e301a436c5930f71219e2e985d5123121962558b5890c7307c2c18a1290bf17149e8485191562ccc45842679e56099a427ce151dba0ecc76844098cf210547ed86d7081109962ec862904ca1dc240fc6072579206640f884f18811e7e40c90350f3d213e17f83031839207e180830317fd1fce3d2821f0fe51f6630889728f7317148e9479d8212391a1ccc44d11a506d60e58399036919d630c861100124eac33a4765923a25744b7892f11de418c4c147479e92323401092428e5346ec01083a08e2f0ef46d9837487330e6405546fd8dfa3752384cec31d6e0ecc70846fd9d020d74742468180920cca118ce5b1c0a08c473d4675878a331219bc33721d90dd61ba879c8c8718ec31a83510c6d16865ec85a088c71bf42318eb31bb916866f08ec306ba3aea2a6c21f122113ee0f28258890f12c44a244639d620d446ec445b8b8a35ba087c675021d10be2e386790dae0c0c298859d1fb5102e8478db3228d0b4630884b719a1096e6ac8f7c846f0cac0758d9283631c943328f6725ae4232074c6151836485c1c58b8881a317a4318406180c20472031c4cb19be0fe438b406181a2018c03085f108ce06e425e88090f720012030c061145e018c068840b00aa018c03080d101d206c423381b9046e2b8c57842378946132c28741b19bd21abc17d823681d30154031806101a203a4205825b0c12170c25e81b121b63c4433c85930dae4c2c57d8aef19862c4a0d8c25b0c12170c86d8f11250219e42c98441139a1b5c6608afb19862bba074c06100aa034421782d10af226a403184730a1a067403087d9159a01540d88b1301d20b3a168d0db05a110be12d85c325661d3480d82d19bd228da068c0d100c2018c7b482a993be28a2145c94f1ecd034615486430516018430480550be20b4421789a70afa4a0478880d10ba6468448c42d18c860aa414580610c1201542f882d108b64a0478880d1088a468494c445b80c2116a168c2a505520a2c2f886808553190c03082d100c2182402a85c30bf61d3434d8579145d0a2e03080630552))) (q (q (ReplayFast.packedGroup 6 0x405c1f88d5b0a5609240f08147088217342e08ad104be0c4c49a8407078a05ac7858dc50bf61d34392811d069243b442a86c9094a20724aec2b51b0e030c9c348cb919623e20f0c02303c2161c85541e1a6fe3eac0f881e08eb712a43ad495b868e17ac7bf443d80aa17da21bc437087a075239cc3c9074e1ce24a9c3511d7906360c6818f22d9254602680511bb50f4e74083d31d111cce02187328fe71fcc424454d8afa15324a7c0fb20f1252e18f86a58d4a14f223ac4751ef5153e290854e927f0bbc01281ed17dd24c62638f6b21e511de2e4860f1e4107d62e5824d07e2367422e8f9318be07540fa40e19aea11dc58580e092530c6c18f81bc924f0fbc56a8f1505f64252492c2a312a524762e38a64923329640d2887e880314f429f804b08010ca618a832926e1245e2e38a8891e301a43fc48ed964623c45d748e98b8a2e92473cc49095631aa471c96f09562572242cfa926fe0bec1c5848491bf181c30689bc919707944c547bd854a282a2cecfdb0b3a14b2150c2a112a51de6295881d095647f416c46c991fe07944c844098b8a0c0c204468da5fe21822fad0bb0741166e27190868b331174170832181d60c8488e453798da12ac626442588e23dea1fac30314e90c9e1fa8c77064e03ac212450d954a12ac54744e1972612ac5d04409881216642cd90410a6d12363df84a50f790f764a5845325090e6655384ab15210e16364925282af408c82c8156870348ac477408d811a257a18ed1d502390b865dc92448493021c03041ef8986023c68341db8986023c18e41b7a41e4c04543417b8732232a043c055010d051e1fa8c76827b0fcc2708c0c8253470c7c74087810e237c1518129036e06ec6408f1d1ab604f418c8067028d04f62618eed02c20f12094c08711be17c45ab8f69054604a481b83851902019c49f412981d64c72077c4c31b89021e04388df09860a8c07781b7207a14346c740ef810e03bc1298589181503be04388df09860a8c0778079011614341c0863081df0a8c46f85f1010e0b8414684c3223e4c6c06f850d0c6206547c78495078103964898998810f093c46f80e51e36021a072c3dd036e19fc0d782b31eaa161c46f811d09864a242fa81b10e99021e1ee88df1e3a123404382a7033603bc3998a37241a17540ed40878546237c261850d07ba12347d5817b015217c41d2812903de039429581f103961a342ad820900464ecc8558623010e345c6ca8dbd1ace36d46d58efb017201d412483c900a204f2346c1f109863d2400480870c461d641bb8d171b7a34ec6e084ff103914362d6918e891b04a415985871ea907be151828d05c2065c164412991be0f7415984c3054617c429588e30d1a07bc2058d8508160a8c08081f105660e1416582d7041e12340bd8a7f0ef204a4286468d8a561a342c088ed088a27ea246c2b311ce3d520f7d2890bea1d3439288e503de1232473cf1d09860e54448849891cb43b408e41ef8a5620749ae81ef2602249a246c7070dea1ac48ae890b11ce2394253848d1c1e23a2471c38505460a341708fe919391a3629592891f76238a072c0e5263919fe346844d08a62a1a286cd351a9a344c651802b0cfd0f760df88df0a1a11041ee85f50e9a130c0d8811c9227008c8c848eb8f364ab434748df8a56228e127889983e20b520f7c5d50b8a16042fa898f130e26440f7874c9107160445141db8bee1d342f885c518ba3c4470789ff03b626b44de81ef140921b6181891887bb0f742c2916490c707f455442078b86081c2c985911fc9215644c91b51fb11ee630687b890a32a9c5488805150520ee42a8850904f14ac49441b5803a06d2411d0451765200e7dc883a83c3149c0f043f587ea495a3e1c5c7153117ce30585f28eb718245f0471f89663292289c0b913a1133626291c889170c3c46f43379046220a16ac24f046e0b5402a871f1632161415d809b09163eac2898cc5099a0cdc9158f54866f1e6408e9025066d1336941823713da133460292811e22114c43145138546144c25b8f551fe640f238fc2d50c270acc356426784ce4a02266c81d140e303c6278c6322fe397a245c2d51b2e2f448aa433791620cdc10f8a3d071a290223dc4411b190b56127823705aa133423d871f0086242c541919f09162a9c256861310da3c42245c47b05aa13343b6804312162a444ce8a83060a201482e8aa70e561bc441384af060a2f74401447b88f60b5426688eb09161604021901b0e9a181c2e1875b12251eb6021901b0f5a1d32245c4cd05aa11ec475804320361d3439287c3091623ea3e1c1bf0086406c3a68725122e2be43e188f8922f23ac3adc0430eb523ae021901b0e9e181c2e1898d0afe23ac7fc899291d72634021901b0e9a1c94519898b0f874d8c08e447b899a0b5411b847a8f5b181c707447b88f6010c48b875ba0361d34392848ba796047223dc04320361d3439285d1131a263c2bf8803129e122c226847b10c1133611b8aaf05aa08dc4f680430eb629ec3e187ad09522a5428984cd1ea91eb602190da8eb729ec4988a9e85ab015416a82370b861d6c3d6890b0c0e406c489874c8eb708dc16a891d0eb62674553895b0e9a2a0c2568adf14991d6e11b82d5123a1744475898d046e0b5448e88570ba2181c3ad8992923b2abc53d85d10c0e24742c1875b153d) (ReplayFast.packedGroup 6 0x47418a874d0cca0b6218ac3830bf50b660e581b3043e185416c4299839618540d982990e9a199408e821f05b3161499c84fc853317c40db90850bf60b6427e414d862a03be0de865b036e0a8c0e5822f01de010c27c8f5d03e234ec0e5822f0ef20e5440e40ef8cb6021c07781b70c220a8c0a686f70cea1c520a6c5cb1e3103be31981b70396196c251861501de162c02a814d0566021c2dd86f70caa175412b821f233a162c358866505320a7c271813b11550536151859b0fa6421c81e80ab03763d4c045814d092a1fdc58183be8ceb072c2dd82af0cb62ea43b786550d62320a319c1b70cb6128c78e8b3500aa19d431983988ceb3c740db865b20361d343a586651e0604741e184fc89f306dc30884a309f1196e28681bd036e18443ee465598c612ac61f46338b12224c7aa45bb90ca2d2a2dbca9f072b12ac54441cb839606f216cc44101ea463439a41cb85b2024406f82a5094640cc0db83c1072a072c7a345a1a0360aac3204497988212ac63243ff969a12ac5af41eda34200120e2c1eb03da0ffa0c6c18d0389123628d86151852165c35a43f78c2236da1e1c4a30c2a2b5c8fd43298bc61724308907f0a3e0ca495b431594a612ac52b42bd857a44ca121d3710e79037e2e5809101be3c842da89430a7906b626182a51b6e0fda06fc09109860a9412181ad22fa40ec80b80df02ee251c0f583d90785037e1218fa9062a130c80b80df127d090e12784c3054a172c1fb8db71b8a282c7dc8939001242ac121937c878704a41e18b8688f70fbc45243dd855608ca1d7c11d2122232a1cdc49513f90e4617383af07221b1c042433f896a4512186c5c5122d07e622a867f16ae2b22010c017061207e404e80170042008c1c58a170cc618d41aa82b483f3005c184800d002e0c2401182090b4a0c340fc833e861b005c1848023073608242d286110b6a16b4307901d045a027409f830d0c0a3d2433187e7052a156c2a3824f1eda087c4ed41f983f214921cdc01706120ad219fcabd124607f459843098c1e42d403480a31f4e19d2172c5f105c903be15185cb01dd0b961ee915e8427366c8684203897a2eda0f7c2811249076e15786b48393015486d41ab80aa45ca092c5c514d503664ea8a4e816307b40f580248143372410a8e40807734cc26e92d8806f040401b803f1e9500de01b8309016200ec0808c8b040209cc23d81db024a036405041259d9a041471240d98086084c297854312e900de080820101b20dec080883901620c241cf80371cea39c47018e6f1cda322c1d98e19220609cc32c8e5d1fba151c3b440d98f1e02c201bc101107202c4184803b06f600dc76e8ecb1da6010c29782731d1e084c2a3897524d225ea01bc37b069e040441c80b106120e7c05c803700860494058803b073500de7688ed51c2a213c01b82e5191601c4714910304e6368432a8e9301b218ca092c1ab020220e41cf81248357040441c803b073e06ac4278a8083570b2c1bd810110720c2413180b10076150c19f81ef1d9210b41398ecf1d1a06ac0e482130a8e1a1c7fa8202867f0c24058803b02020e7c709852f12ea084c1398e06861302c401d911283df14bc1d98c1c816304041cf8e0d016207bc41c8eab1d4a0ecc1848e1f2206196c35d878906f6254c75343099d560e7c70688391d4a0ecc84b834f06f63abc75383cb05ca254c3768fdd0d9a0cfc1848545175a3e8c73141ef9d5a041481f8e1e8077030c0f78101073e38342468e6300da019401f803b1d4a387c0828ead06f63aac7578ea705ca4aa2246c1ef020249bc299447b9d22041470e41ef83de1e3c23481ef9ef207ba1a0ca0114b107be080839f19160674080900102dd076e73981051c31028677081051c5101ae234806d00d602841a04015802e130c04783c123ce42b40ed8c57078a07bc855803f0a561a041c580151eb64c745ad90e7092e422c246806108f5123630f803f0a56005c17d8015091a1614068869d0bd2003c29491170b41123608e85c50af2423439d86e50e1a33cc3bc915b236911ee7da91e70a560824160847b22da1634245c5df0cc217fc091828688f71c9c144847b0b42161434e447b85121fe43b2897e882f01540b1c2490bda3da4046414780960114349408d882e093c20b81630be20a440a382a50b9a44ac3ec85b7001a02343c8806a828f058c20b847b09160bec26b8147091a18447b18416891b17ec3a687251ece1d543818b17040e15fc6668b85182622f461381a52675122e0b18ee688f7130499344178a56051c4f68163082e122c295811d0c1211ec25684a9103a1b2438f8b27236911ee103847b2501122e924898c882f17c40a3852b03e20b541488e6a82c7039c24682a50546058c20b85f1052214ac0f88e6b1c8e280434681a50d5e207220bc0e70be2123415182910a560a940f881630c3609242e68417083629242458e6b1d8a37843ce868c891b039c2f8852b028e228c14885cd0982361c311448b81ce03ac032806b013e122a0f0c2ab130d051e2e681470c220fcc9718ff31ab601840f08ad1072e3d820f0c1471fe64b8c03083f31ab603ec89a4147828e16ec28b8f1b03c2231c3618eed05f6101e2208eeb04bf3d9c08e41e1898241145a283a305f60a9474c9283091a14b20a3c3f11ab613042959017049207840a3895d0982)) (q (ReplayFast.packedGroup 6 0x3a0c05e922d1c0a1b640b081590d1238fc716817d01cb1fa47424069809200040344033804601243ac82eb065e130c06f80011a82350c563402381ca3a1c742829901ca3a1c74280331d02008c201801f08763a2427988af08ae044438089a11c7d00ce01180e51d0e3a14201801f1a820d6407384ff1c7e3c4c0b0811104523754702877d0066009c73f81b50445039e0728e871d0a0d640118403003e22bc22b81130d6e429c6ea4033916a00cc1d983848047039c072860316ae4cbc18f8e8b1d0e3a1400f8023070e4abc11983d51d060ea470281611c7e13fc46688cf0aba2342011c023265d08ce45c88bf0aba22ea072c45d01c9062e7e68dd481cb3a140c5846101c9062e2308e85083639fc0c58403003e00046868dd5005a4bec32586a324a602ea0c5c00106a20d9c7408abf1ba9039620d8e7f003e0ecc70290c71baa0d9c43a40c78ca637fc0b08e04817b0d7c17483cf21b237fa00fc01f1d09014e2168e88803f007c0298e3f02ce05a46a08d430c4500c6740922d04763a0a011c001143d007e0298e3f0316039473f81010002008c07f8fb10026386c00f84311d0e041c6ea837900cd007e70280531c7e062c08080231f62386c01780ff003202f400980b300023a04028801f1d0633c41a780670df9007e0298e3f031604048008e2d01fe031c00f82331cfa32fc0184233831603fc00c83d91f8d008e0298e3f020235044018e8b08fe38140728e7f0046386c01780531c7e08cc175843104863a1c01f81071ba908ce745847f00023a041ad8cf112823a0a118cdd5004e0bb41758e831d021bf4678402381ca39fc02480fb1c0a014c71f81011a823a2c23f80430446008c17682eb1d063a040b68b0307520d6c30182e106262efa111c0491006090a0dac2f505d63a0c6788e80836710c437e416d819631ba0a6c0b306d20212072c101000203941a7836700da3752072ce0507660bec0298e3f020235040a6880301c905360298e3f017a0ecc0598369071d039673e807b00fa01fc7168e7b077e0a543ef40bd879a4f1c744409987663682029ce8b0202014c6ea80bd01323a1205ec0531baa000474381050346386a04cc431107210b47408e7f1d120d544d788b480bb0e7c702405382123a1c21881091d0e10b40d9805d032e3a240c080b500a639f471683d3009a35046a184290866433405e405d80a606740848e87085a0f4c74080990206386c06580b5020200046a08d43029a17bc214939102da381403c80411ab24b9c637845d1cfe41cc0168afd20be194c02e80e511e105b61e9816c83670424743842d07a6040c70d810102b238140b6ce81019631bc1118e7f15fa0ccc36a409982123a1c21681031c36032c08080011a82350c2df85b302da38140d9827504ba31bc73f822308623a041e980991c5a01ec67781b5045a26647428231187102667448181016a04ec04c4223819631bc029843120e506ce0b68e0500a60424743842d1d1206040818e1b019602d40808767200210c474083d30366026604c8e2d1cfa009c744804d07222bf47418fdd0c7208e473d416d8206386c6a08d4302da05ac31140bd9d0239ec65f863900163f7437e833c806308b473d4001800200c205dc4311d0102b6460864f0d12352a000c09f014600040568fbf1c7d02b605d8dd5004e02f4743800104663a1427f88c10212192c32786570d12241c71683531cfe02b41d283a904450d4e05d8dd5017a3a1c01382331182192c199c657071e3a1205dc0bb1d0210ec00040bb8176381405e8e8700023a141998e7f06a60e941d492951d050d4e74283cb018238fc05e8e87046622dc37686eb1fba195c3c680bb1c0a02b605680848667030471f80bb1c0a3a141d98353116d0aa67168223a62e3a0a05ec42d00033a14744800109ee088a000ce8900023a0405f8e05017a088e0628e3e817b0aa40c08e85079a08cc05680a3017a1bb438983e5074a0ea41d98e831cfe132486040bd804e08cc7428fdd0c9a37fc460810102063a1c70d80cb116a02666378e7e800300c474480010552031405e8e8301323a141e68233015a088c32486530e1e1aec47042239c7e009c1198222817b3a141e68233017a1bb432680bf018a030c7028e3f1baa009c111c8c1062902f61198e85015a0f941d48031817e3812000ce851d120f340188e05017602f41118dd51c7e3a1411980ad0002042418ac4311d0d000602686ed0dd21934434800100b5088e1198e85015a0faa018c0a3013e00c444d8e3e80633a240c080711d0a0f3411980ad062a1b7401886e909060f941d283a904450c5602682a981863752119ce8504663a1c14cc36f1d1508ce21881ca84473ca474141cb9d0a3a041ad8e8a837b0db474541b788763a020d9cc6f20e5053671f8dd502063ec470d40efa49e082200ac015036605340e5811d043e3dca00ac2a9053206dc2518223046606f40e5822f01de0054194816485b31afc81540158b6e03bc11981cb045e06f412a808b002a3e1c8828397044a0cca119c1bd039608bc18a80430a6e0b641ff839511c608cc10f88e6862b0c541cc439582f2001218ac50d20361d2c0d9814d1e060aac5d442d981de0ffc15584e0846703bc0e5861509c2125c0f2823285330a640db804305b2143214cc2990a1a06dc16ccf070506128c8a242998532) (q (ReplayFast.packedGroup 6 0xba40298e7f00a23a1c89e86d90d121fa2029c02f1d060ba40188e8509ee02e41e883a707ca1bb47ee913c80a30d3c0188e8509ee02e40c0801f06fa017c885403f82423a1a01cc029015900c60178e8300620f2474240319d1200040188e7d0072014401f84df0332476a028ce8900a206da01fc0311cfa014c743817f005e3a0c03b86dd0d06007c072403981723a12018c0011d12002c702807918f500be017842d006238fc74280b9003e3a240c084f7035200e434140319d0a021473f802f003e00e432492fb1baa04cc0184039810a39fc0178fc1116a02ea018c00b00b900be003800b1c0a00fc01c803100d239fc1dc8379005d01a601f80691c5a02547448185000e386c064800b1c0a3a1c7428685013100c604a8e891d0e3a040038e1b00d238b4064800b1c0a007c05e80311cfd00fe04a803f1d1102560058e05012a024404b4099844238fa04bc0071c363a1c0058e05012a0ee473f840f006a3a141b183a500d238b4064801f0f0a19bc365830b0a5607c4003800b1c0a02541dc8e7f1c3601a471680c9074a3a1400f8e870f0a00d41b1840f0cde1b2c1858e5b0a5e3a2a04ac0851cfe124c1eb80071c3601a471680c900163814743801f1a82350c3c28669028a025c71f8169198a252417b8483028602540c1866b1cfa375413d8170812f001c70d8e8700d238b4064817d0d0a3a12042c00b00623812034c00b1c0a01a474481531c7e12541eb90c31cfe3a147438085074a1c741b180071c36103c01a82e305e60c1c74086cd0dda22da042c00b1c0a3a1c74280691d12054c71f84ff092a0f5c8618e7f06c6001c70d840f003e27f485c82e3012e3a02034ce8500163814743801f09e6054c71f8181017206a434586bb010a39fc0348736810b02e4279801f030206a434586bb06c61cda041c0010ff500fe6ea8e871d0a001c70d801f026100be17690fd1e51002e74280b3000e386c017801f010a3a1c01f8e7f06c6103c1c780990cb2002c06e403f810a3a1c74280071c3600bc01f8e8307520f2414c814c807f020c17580851d0e3a140038e1b005e007c03480c71d1213cc1e6814d188a0e946ea8f29007e0de487e40c78876020e0428e871d0a001c70d802f1d020d641e5814d074a0ea474182ed010638fc95a8e851d020f2c743801f00023a242798c45019a3752041c3cb000e386c0178359029a0ea474183a50166007c27f80830dde1a240d48907030238b41cd8e88810b3a140038e1b005e02142188e81018e039c73f40c787960ecc1a8814c810b3a140038e1b005e007c6ea8c971cfe06cc01183a9010a3a0a018c3b9018e0f5401840c7800e4404000804507720bb419a807f1fa6031c11d8f650162356429f40c787724a52018c00107723f4c15280311b6223ac22f841913b900c602283b900023f4c17680071c36007c1a7837d08ba37547428335005202dc177805b0d1e19247e08031085a3d92042c07f000202141a7837d1baa3a141ec842d1d12031c0e38e3e810b10c474280851baa04442308838810b02cc0768e81000e386c017801f214e016c33e864b0cae10b474481131c5a061485f808509060e9493240c789ee031a089c19100fe00041ec80aa822336c470282ed1d02001c70d8001007e019c19783a502423a1c08c8e3f220640e445b40ed9d020d6437e8e8701cf048441c4069869e00047d08068819b046450f40bda4623ebc3c240418cbe14fa019c3a507520cbc0228e04805b0dec099806c804f4bec8378738800f350c6a08007004e38140008041005a009c702800702d635046a18f0a805b44ac0494027800e13ac0168e7f006637540138e3f017a38b40668e85018e0dc4743846718dd031e057801f1bfe039c32788071d1102f60138e3f0066375400384eb003e241c343864d1bfe12f428a908b08561bf2013c0331baa009c0168e7f000e007c0a886e71d0a08c40348023074a0ea41d08e8280d33a146ea8371062a1bf2019c001034500b6000802d003e325c742402d83463752011cdff015e324a003c0231d0a00cc743802d1cfe012400384ff00d238fa003c02d1cfe008c003804900d3032c05e40078002068c6ea8e851c7e01a4744802d1cfe001c1a780e7018e3812073c0b9003e009c6ff864b0c9e195c34480851f12241c1d282a8818f37540348e8900663a1c742801f02b238b40be87e90d1210ec8538e8080d300cc7438e85000e00040d18dd5018e01a471f40c78046032c0168e7f009202f608880ec80d30d3c44f91f6805b00cc743800100d23a240168e3f03460dac6ea402d805a3a12034c2fb0066001c00081a3027100ce003846b0065017e6ea801f1a8619346ff805f1c0a0cdc3fc40339d0a0004019818b003e05b473f92fb0c9e1a2471f80b9192e38140ac8e2d02fa06a427b805280673a14016816d1cfd00b601687451ba900b600f81610059001e8288006805b325c70240078066008c240812d1baa3ccc71f80071cfe06f401680b5003e016c32986bb1d0a10b439b8e888067008c301915f1d0d001e00381170046032c581400780663a0400f8e8700d237541af80bd074a3a141e580e7016e38fc003905f018d001e1d280331d02008c00f922d067a3a0c0038db100b6324c70240e787960d7c45b86ed1fba193419e8007118102f60198e8106be008c00f8c5505da) (ReplayFast.packedGroup 6 0x31e82d85cb100614fc0df90eb0b5e16d42e58f83225a2b740c7865119b102f625886b8817717bc9c540b98b96473a05bd35d11e502ce8da8aae815f045c0b640ad91ae348204cc68d10fd025e46b8e6a812b15b423d4093823a015491740858eb60472036c08500aa2214032887d00da024a032c06510ea11e45e2406d80aa221431085790c121714036863d23a219cc1c58225261a21d443c8e4d07da16541f7881f24d621ea049c05d110d021630f861b1e422184438821f0d1a22c2036c61f0c3612b443b82a31e4221cc4308871043e0aac2464069869e01742a2938f00da336408e887f0106221c03487310e9a204c80d886f110a172486b8717056a4d6c0b283bb0781020e25f84b5097621e443d847b10f901a639281b1212212fc43c405f83fa000202ec05f00d20174442405f80be0184442931900bf1dec356405d8b0a22042e98043023a14742fb874d0cca017c12788610afa01742b9405f823a017c30784c3036221fc0d686ab10c215f402240698c1e172486b814f00be435c439811d0ef6162487a90d10b0a22042e4860f182e45247a380bf10c215f403486bf059a0a9c06892c31f0e40ec0228c510836439a034c57d0a3a19942b8838b2075017e3bd84bb17c6162405580c51bf50116439804510e1016e02a85f70e9a199408e851b0af2218402d857500bb087c438405b823a015491785f70e9a21843048e0f09460bec1c583ab077a21da029c06110e61614028c887007221c2022c87d274221e400a860d0d361c64022805310ee014402d4045808a458202dc875008b005443c887d0c1a4e8434d874d044a0112029c01510f221f430693a10d361d34022822522c24e8443e80150c1a1a6c38c887900a63dc482384c500b621ec6d38fe3110d016e11288750c2212d47e58db702aa017c02e4053802a21e443e860d27421a6c3a6804500a61cba022d13b0089014e0d293a108820054306869b0e9a014c2348045910a011477e804310dd014e3068015034a4e8434f870310f211040ce848110ea014443b805d00be1d0c029887b15aa0c0c02d887e80a718340ce81a50d3e1c0c028887700be1d0c26282cb00a62464032c56d1099017e3068365082a035c79a811d0f86218202ec60d0d3e1c0c43a805110ee17843bd82cb085e21fc2ff805b124e21ec85b805309ba1634194828680b7130c16584c500a621ec56a82fb0a8640c41e2405381be21843bd860d1eca04745f7821f03c63c32028c2ff25921d046bd8ad507da0e2c262937510f501169408884808341fc875851f0b5a02743fe8040807f41fc875932900961f9201ec51f03d64a4c2008859016100e61558732806b435c2e586610a3e43ac99487f1076100be2be821f04ae076a011c2250046010c4848023005e00041128cfd00862acc2a38035000e003400585cb042a376c01c894f08620e2201cc5ef08720752011c00b20a603f407a802f000e3784006800b006a000402780fb0bde172c1a78e9d00ea091c6bb8c7316da07d44018f85066e391c7118ec31c223ef4081851300463b1c3848437129d00d603f847f1d7e01e470893d51d860ea43da402f8016001c1a781cf005e15141a385a912a200d403d807d00f201fc23f8e111bc23a7475f8ebb1c6a02bc98383cf1fba09e475781830c7100d62e5802f0a3e002c0e785a9000e00349498cea805f3e8c005c03521d64d1c29f800b0a860c8c149400b805e14fc2918543064643ac0038225041a1fe4159800b1ab100d629f854306220c8c6968237044a16241ce8035052601f403c847f1092206c74b883512c20e343f98e9e806b00bc00390eb0a7e148c10587f90c26366a018c2b3179900be1128d2d046e2422013c4d32431001e01385430a7e0c8c80480071ab203c406580d31995001e0138d2d046e089403e801900f211fc4b080070f4a047c2e74027844a484c01e8cfd004e027c05393d500ca16347f38e97049e03d423f807f0512018475f883510920e3440d4027804e484c67e803d005e094c03280f5023e2f3466c82c9006100ce2668e591cad00c60b89126805f030c013803d1ab2408412a402d80c20a2400fcab303ce007a013c0f10401007e5d68eae801703c414640078a8614fc1918a1f013e3562000ce851d16001c70d80011baa00a4005802f1d06007c1e480b706e6016c32986bb087610c41f58e8909e63a1a000c00b010600047438e85005e3a0c0038e1b003e39fc01a82e706c60e9c20783070d9e1adc745805508b1000600580271c7e0004016400b8396009c71f800b1c0a3a1401980b7006100ce0178e831d0248b482f8653004e38fc0058e05000e386c00f939f006308846ea4027803e00c40c08e85017213dc0d48687007e00c4742800b1c0a009c73f800100a20e940228093007213140ce802f1d06001c175803309824e6c6778cb480a300c474284f7017200bc74183d10302007c1f4932d035100fe01c800b1c0a3a1474080510dfa0d6401f90c680a300bc74182e91fba44f474240278072002c70280311d0a13dc0178e83003e009c169403980623a1427b80b9005e3a0c1e880071c36007c1a780511d0200e473f803505ce0e9c01383e51baa1bb41bd86cd232e3a1a01cc0511d020d3c0188e8509ee06040038e1b06ee0de474380391ba901461a780311d0a06040178e83003e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f62b2890080db295c0368241154e175c86a406d806a02f423b806d042602f2036c11d14f202f401a87bf120201b48d387b10b1200f40638a6917f6015c6fa838d05a22a4a063cc7301ee3d1a036c11d14f202f454f806d150e191c54987bd006902f655285c30ba601b400a85f70e9a02f453c811d0c1215ec34d40bd85fa00d2036c4d7006901a69868014806b04740368aa1148600d44c9821f00d22a942ef85ff0afa0a0452b80bd153e43ac2c281e307ba2a9a05ec993120201a455284fb0ada021201ac06d154201a45528035012b496c5434035945a04740368aa11202264c521821f00d22a942ef85ff0cc208942368d9b14d202545538c830d661c349a08a9f20fe43ac01a8839124102560368585154102161128a6880db01a4552811d1326290c10f930d023a14744c9857d002a2a1c2e3891080d3264c03680691542174c4c9811d00aa14742fb8a430e9a087c332857280bb01a402e408392960012036c57d023901a60348a9f0492010c0348a9f132620745218259023901a62c2907f132617c40348929000901a608e857d03922a9a02ecaa100ba01962bc811c80bb4034127852b1039016e86891f9067d014e1f8859880a323a43a6403d808a0174022803d10fe014444280bd00a621f402d886f10ee21cc08e860911d21afc9e78870807b00f403280450b0a220444285d3008221f443b84ad122a0472032c111007b0104986803c808b221c022806d010a0254032808310fd01960288885010a21d401e8051110a14ac032846500d101b6022888710ee01b404180c701ce2202041c041007901b6443808501290116443806d10ee0214022406d81da16c4801887510fe020c036811c81db1dec442809500a20c64352887e812b2214002805110fd020e020887f00a22214238806500d319844408069109901161d2804510fa010425c887f00a219dc4424045874a21d444380ed10fe4c34002403d90f2047443e85c9012a221c112808310ea00f443b857b14ba011443d409590f2047443e805d10ee15ec04a887b14ba045a04ac5c9008b102c0224083844a047443e809510fe020c08c4095823a025443d822522c221d400a8879274214f428b811310ee0bfc09382d110c1049e2bd86090f8621c2089c611096a21c466882a50a9a218204ac87d044a21d443c84c7154621dc036887f20fe24e42a190c50a660dd201ec5e100da21fc2ff872f10f2172c02e8887022621f43bd82fb012a21ec263911b0de63c0c90b88810a3e43ac2c386270c5a1764153886f2756435c949803d1f6a156204ac87900da21fc02e888710fa184425a8cd110e20a94430857d20c6011486b886e80db017444380850226014403688850106117c1f88ff1199e2e7431f408380a2221443a806d10fa21e4426856d012a020c1fb887a823321fc04280ed10e9044e04288750882044c397888482270144227887f008221f2042c225110a170c028887f0082044c220867f193e43ec15c88771102021443d4113844a2214028887f022621e41f88b5708ba2c2c64882b910ee015443d9243023a0e347784113844a044c442805110fe0184148802282270894442805110fe010443e85d10c0e1d7c43b8111024e0472088c055110903b643b84ad0a56181c07680c790fe014444280c724b621e2063c87f00a22214330887708ca21fc063811110e9031e02880c6822321f4088916710f504461f08305095e014444286610882181c2bf85c50c2212dc898811110c21b8c3869343109904461da838b271a13143a140e790fe0144442822510ea21e4257918880a702f408840518be2014c2f8805111021614073888682230444089887523ba044c43a88770afe171444281191b521d3c1828df110f221ec2378da28227183c43b90750dae1d4c08c85c9022644ac43041199bce2212089c87720ea1c8c369811310f604747fb8870822717742c484cf090e044c7b2814a817b02f408bc22510e902f6295884d0ada017405e887682270104593811d10f621fc029811710f2191c08941178bd24dca02dc4eb00b60472076cf431101016e43e88710a3615e42e2805b008a03b448884ad0227017443b40ed843e135c430405b8ef607ba029c88500a2014c4404051910a0924076887300a2174c049805b00ba21dc18284d710f103b6442811d1bce1d3433288711362093c43040e7849e22142e8805a818f089444240bd817a093c04c40bd81da21fc06380bd10f1031e43f857f10ea0c0429c87230da2031c42680e710de420c92d8880817b02f4088c585110103b611280c681cf1dec1408475084a0a8443a887d03e202641f08e64818f0e944518884817b14642bf84af19861b5c438860d1a21010602080c701790396409877323650106063804121150376348853e819f15f40e4404189a2134c07280e701ba4b642c685eb20fe147c87584d501ba3cec061804103864b144218b0b019d039e26884d51e8d039687784d3000a001c0e1934681bb031c25d8dfb21de031c546800481a7087c1ee40c7818e172c069850b01ba039c7ad823f0c4637149bd80e481cf0374069850b0a12172c16d851101cb469c00440dd81be06fc7ad40d3818e172c90c8507278e01fc49d82dd0c4608fc9dd40c7818e36b406285090b9614fc2da850b0a2244c412a40c78372031a066c5210a81) (ReplayFast.packedGroup 6 0x3d401e405ba1b6016c54e860b25021104878405b9b7611044b3405380760a942608f6900b6210c5d184c1054a012498689dd00a61304152805b02e606bc024817701223da41f8911d00764ab407f405b9ec63da401d83f100b6106c308876700123ea4394405b8c2216b43a387670011014e01d8f69200101260248f6280971e5402f87da80933da422e803b0c1e2d5c3088619195e49940048fe90b5a0fc42dc85b5083e256c2c6403b87e200ec7b4804908ba4cbc029804b0bde03ec7a5815880a700ec2e6816900924cbc2f783f117ad01267b485cd07e217bc02d81690076012405f80530cda14cc15a40539226229a024c4c1009217342f7803b07e207540b4923d03e501262c3803b1ed20fc430c81690a66003402493bd04de4eac2114049a11218447b4803b1e9214cc04e403b9ed205a402d85ef07e21734024805309ae00ea029c01b00f2235449985c08077012401d932f061e0fc4190805301c6093c05f85ef0b9a00940b781d703b20a442aa800c82df093c05f805b01fa055e2f782c52715014e22e9100809300ec22e8b5700b617bc1f8842101f601242da8611083e4b6481f816a809300ec1f885cd1492014c0b48cf8807700ec1f8911d09820a940b485cd0092431c414809d0c4501261f8804902d217bc2e68961219a2584308893302ae1e6c7a483c0809300ec0b4805b0bde0fc42e68171126a012484d816f0a51012601d8169017e01220b8c03b07e2447401d8169017e016c0b880498cda01220b8c5ef0b9a225c84d404987e2186415a8b9d084500ee1528fef02d2016c2f783f10b9a03ec01d841b00922f6c0ac8749066200940b7c1dd17d10566308816b05da490a01dc0fb07e2358c075842d17b6056401d8f6302d700347fd800880772f6c1f88d6308621abc0b4805b0bde17340b580910bea190c2ab863500760ad20b5c4c101fa17bc15283f10b9a258467790cd02ea003416f8fd482b303ac26080fb02d2016c2f783f10b9a184413b8793093244e48ef815903ba25820b4cd4509820a944ee80bf88be3de202dc5b91ec500ee2978a6a800f016c2c4803b24ea423c019813d017e16242f4814d2456001c02d803b02d214fc29182f102d60cac2a7416b9e9a31549bb4169a456162430785cb009614ec9498f4712c63e6201dc03b1e0e1cbc13888c8807700cc2a180fb02d2162402d803b000e03d4299922b02de05aa01dc5e90b9600ec63f8cc504ea07120b5c033000e118c02d85850c1e423c0b59283008605c405889d302fa0054429417d87e24474075825a82e3148417c416f9eaa0a420b5c46314e105a62c28589000e1a749d6834c80b700cc09e85850b12001c49c834d017e1bfc192805b215640ea02dc3f909ba016c5ef40338c1e00cc0d681692775050623f8481028105a686b82bb006620b423f800701ea23240a0c735028100ce019858502d2027c86b87b1031a452c9dd40338f3e0a9412780f51dbd001e112800708fe00cc15d93d50f9a16140b5879f00460a44235814109ae05b60b6857b0fa900ce019800708fe01e411285e90b0a03449ea816b0f3e0a94122938b085a16f40a08d7506fe05b6400881a82d7001c11281699d2e1f340b2c113102a11fc78885d30f8d058623f807f00fa01ec65887e31d7d00ce003824f1fda002a003c033044a058415d80070046069c1c4416182c216f4291851f044a17a4698820b04a64e2a0b0c53d00670c8c18893710066058411285e90b0a3e0c9c541618066094c69840338c1e172c0b2929306460c449b885e90b824b9415d82a7063e0c6c112853f03c60584058800708d632ac1c3843502d20154019806c82d34a0c8c08015184a19e4792822711da273a0b2c53b00150586191831126e2183c2f785cb0a7610042e081cf00460a4415d83fc82ab33f4139802282a714642b08882829f40047d880ff165e05ba060c5a5125a0c22033cf13018232f4033414d9f8e40a20a5c5c51205008601093b2828b136444a8c3a8287047402a90ec82833b14131807b00fa38ec751827304e23a5477091190306050c71580c902820adc33d86251fea4d1c2a281cc82873b14136807d1d4609cc138888d00f6446407a80791c2e006400d8dc304c6050c7c284c107e2426c20e853b19e9050e74a8e790d7a07fc79e413d8b1248ac0554139808617da069c57d01a504ce25284c7257102362f6808c826312a4277406b824201aa096c4c1064d03b625480ec824f129c65341198a4e298a08bc4b50279044e317801482230d3c38b40f78b8a17ca076c57b25e5039e2238cc3060a46a2063c579078d0256021901a810b00d4127806d823a02145348095154a01540638a790af601b41fd8a8680db02540368aa10f7e039c54f85850105039e04a8aa500da105c55040c7812a2a9402a8085023a01b45508a69006a037c1728a9f082e005442e8a86812b0214534811d006a01b455086610882025415280df14162a7c549857924b64bc454340bd8ada116a04ac03500da2a841528a0b012a047453c8a93162e15ec0368aa10cc211040428a690c120bfc90a4085823a021454f85790a3600d40368aa10b0a2a9c1128aa50ba2015480d81ab01261d340f182fb0e4a199405e821d14f102f66618417150d02160368aa1006a1efc1778c7301f616a2036c06d017a2a9448085670109)) (q (ReplayFast.packedGroup 6 0x3fcc274417387e2061c594932082e3010c2fd901b01ea05ea0b4c169008617ec09c85d30b0a246a0b4c0430bf602142298f690079057e53982af1475009e013851282bb009c333412d84e24eca05cc3f901710246685808d86020fd2039c08d0b0a1b24046862500e62a5c4c8855f0b023cbc396869911fe0864515821b00ae024204ac56d0abe2592046c52b00ef162415290331e8e065c8994075a29e0472039ca9d00e6299c1128a9a806701043568033056501ce039807514ee2a54941858500822a5c58b85d300aa3bba03aca4100aa183453b857f0a5601d441885f71e221d342c7872509ae105c663407594ee15fc58b8f110b0a4422039c07300aa2a549418585152e174c6f3874d023a15e478884a3036101ce2618a670ec6158c2c491ae80e30d3c002406f808207c202ecfa9118a4dfa013c12d02e6009c40b805d0e9a1b8403980711049017604a802700ba01bc165815f00c101ce0968173004e205c2bf805d00aa01cc03a87250d6201dc17d85310b3e0a7c3f740778e0e01dc3928095025a05cc013881700ba015403782cb00c23c9c8058473101a41d404687c480ef05cc013881700e601dc1f683f3106612a42484095825a05cc013881700ba01bc165806100aa016c41e87a1100a0572013c12d00ba015468a873b0e9e1c342fd8f6708820bec0138d6502e1009e02e8055025a345439d870d1ece0bec03782cb00c21d3c2fd8441012a1cfc37d817300e601dc01386af15a605a20b9c12d00ba01bc165806100aa047468a873b0e9e1c3404a85fb1ece110417d90f102e2009c415844d01ea1dfa0b8c07700ea00548b7415f812a009c425415d80762092096c05d00de0b2c030815d00e601d4096884b012a1d343588d910fdd0576096805d00de0b2c030805502ba1cec3a78095027217ec42285d30f8a05cc220805d2342327c40784491055057602e806f05960184096815d0f8a01cc03a815f02e6211404a81710e9905ce875805d00aa01dc03a9053234e3a7a0afc05d00de0b2c030812d02ba1f140af884502e61d3404a417380de01cc03a81718d6236443f5415f80ba17c40f6415d80ee01d42bb412d8f82017403782cb00c204a60208006804f017402a85fb0882009a037c12900ba1eac09680870fae1754037843c825b01bc02e8095025a1f3c2c2815c825b01740378095008604a4422858502bd04a6037805d02520154875815e825301bc02e878102521e04037805d008242143e2851f025a210477f880f20d605547d2412d80ba17440964169906e3404415415f8bee174c3e2415d9bce1f12096c43d00b904a62c290850f8901be3d5806f025101c603b80710afe3662094c74d0cca1f0468a811c80df1d342e5866500ee01d4020806f0b0a04742bb87c480df1d34042870700e601dc3e7848f08161eea02ec05d0f95017e4a486c080bb017402f87ab00de01cc03a87a70f9e364435882d881231ec401e406f8122172430785dd02be0f64094806f22da3eac09684111f9d04b6039807504e238ba037c06f025202440af8fab0bba183c2e49263025a466c9258f3e825b498c2ee860f0b9201d40398e2f04da466a037c1290122057c7d58d1907b201bc0cd84dd212648da094c0911f56057c0ae83d9025a12540ca8128825b01c403a916d03260b04096912f1c11057e048807300ee01d40af8fab1c61057e048816902bb183c2e4815d02be188a0b4c07700e201d47d58e0a81231ef4048816919de24da0b4c169012234643de8cee82d31ef48d2412d80e201d41418e08812304b46738091096e44c2048c12d19ce02440b48f63002a1edc3dd807300ee182c68085c50df649843d941698f8204b404882ef00e601dc03a9237045a38c2096c15f0259017e25e805f025b44c40fb8ce680bf017c25e806f08f22b0202fc4650f5e1e5c03880410f8219843e285190abe08d43c0405d80ba1f2c3dd805f0e5e1104039807700ea3404779870b05f61b9408e8d150f8215dc83f87c480bb01743e5409d9fae00f202fc72f08be1eda02ec2a31415016e04e816901d2017c2c0822f0492010c0b8805d025a0bec02d84a5153a36ec22091b5199104b612480430fa217342c0925d040e2ad42528a9d0c220fcc5248407025905c604e8f6902d20924021805f01d214ac042803d14c207e42fd87570d8a300a0b4c0e9013a017c295816902e205cc61184ad02ea1d3456f8b6882eb3da446d8f2308a625c42fd4173882e02720b8c169013a03a402f841718d105a6074809d00be14ac541925d06020bec9978ac881d303a404380430ba2181c2c08f1102d203a4043822f00ba02543a68665094a29040b7c9b1023905a607492e3013903a604e80e9049202543a6874b0cca3c0c0b4806d094a29541f9811d0786105c52d41698f5a0922074c0e900860922074c5d10bee1d2c781874d0cca16043038f11013a0214252841702b2290452383f301d204720acc4f109da438204ec2490086005402f8581010a436c548844522ba4a0202fc055010a02742fd874d0eae19943628159002a017c7b48c030079017e04284a500be295451c811d043e25dc6824159813a16044b3409d813a1d340428453007a11147b4801515be28fa04ec08508a600f422285f70baa3da4272405f810e0214021811d0c12017c2fd874d1c1e26fc00a405f88a6) (q (ReplayFast.packedGroup 6 0x6946be80591039009e00185cb0b92094c0f88027003e2f3446b807d0fe63472013c5c90056172c00181f1016218742e680d501b22acc01e88d7190e346c690804d1fa20b5c67d8d250206042407d824b19b634d405792e7085a10c469383c51a6e34a440c80270a8e36f206cc003016200ac06a85cb03e2010c69d8003016200ac06a85cb0166036402180b10b4616ac65480e904fa000416d80dc81d3000c02180b11fa2354406ec0030b9622641089183098a443407488dc81b3000c2e5804303e202c43f085cb120503562e485cb03e20a346478d210002235c1088087120500ae05880030b9617242e6810101ea0354165825305662f340f880d9001e19b465487e11a7600ac46b80b3010e36144ab8fd10892345c3b582b081b3035423580f505661e2c5c840d581ea000c2e585c90b9a07c43ff82891eb619b4690840d08d6235c4868c94817717243e640b19f46083c05d8043016102ee00185cb0b92235c1398d20816309cc6c2406985561d42007c0b121de003c0348a6d24b602c2007c08501ba003c53980d501ba036400a80bb016203dc5e184c7024a29ac529891d016217949888661179600f4220857925a903de06a80dd14d6036405d891d002a299c09685e500ca131c058869b01ed04ce1558132825b02ec06a80b1149e0496140906881ef1c6486e93110079036609280b1017603dc1418281007a247400a85e501b2021496d8a4e824b1ef405840f781763c1c05840bb81ee289404280bb14e6057c51d8257016217242058a67098e20fa07bc0b10916035206cc0b1002e0a5a06aca6d00d303dc06a85d700d202c400b812514d604742bc824f01b224f207bc0b1002e01a42f28a6b11f2054c4c540f18546275c26081d10aad037600b80b081ab29cc05dc033001d01a605890ef00d102c653880b100aa02ec535824900c61d34392866502862b2408e85d11ece03545328091018e0eba06ac1e900c502ee02080b1817629ac0588a7114d603360188004817729c42e185e50492018c3a780bb00ca18f205dca7100b6262c00a8a710076092205ccde9000d02c60948004813f1e3c6e9404b8492005413340078062027c0258006815322a434d409f813e0a948198380813f170c025801500c6027c3a640a786ae016c454409fa2c61a6c0948348809700c4031874d0096183c04bc0032255012e59385c317ca411440888150f3e1a6a01fc4bb164e37ec67f8cf71e7100c600f8060805b07c404b40259de23bdc2448e3a803f00cc15e824f11322eec012801f0061009615181bb1ea6022c854911e803f093c4df90870fa62c641518899098640f40cc8f54802f47e41128025002e0b5c8284017a0a20094129802d002e02a49ad80090fb9005e012802d003e005c9d987dc805b007c012801721ae1cbc01690c508be00fa016c02521ae007c7e8825300664ca466c814e804b007c01991e7019a178c78385fd03a611a400b82730b1a172c28f855b025a0ec200bc0171f362c2c49c8aec803f093c01285af0bfe007c14180cc803f00942d7824f0bfe0a1c15280411dbe007a012d1f9261a037c29f853d0402093c2e582250e5e36bc7a69051050e03f40b58558803f03ec29082ef016200940a385428033066402580190082007c2c384e90c2202e200fc09f005a14fc290804b05de093c05380610586002c10582892762007a053c2ef00960064127820b02ad00b6025801905de093c04f802d0f9a082c16280bb00c100b60258041049e006404f802d00be13a2016cf8b07b63e8c05d802c813f10b4397404b85de093c020800709ce01846cd820921a21614559804b11dd006604f80190b12139c7a34019813e0bbc0208019000e098204fc04101aa027c05280a709d212dc3f640d581aa47e400280f118e5035606e800501aa31ca06ec5bd01ba16cc12785ff050e4dc4135852501ed04e651a81fd1211046627180d080bf184425b81ad054a017a07fc4d7008d03e63058c8481ef22442c640cda3f20a1c8284033825200cc03085e71b3617fc06685851566000407b81fd146903de0308908819b493c2c2820a808f43fc020800700c24c343e6804701ee0c5c06640f78bce0fc402080070b0a03dc0238589069a03e407f8f691efd03fe20d892e81f30fc499e8041000e43fc2f38461085a03fc31880f9058103fe216850301fd011e1f885e70c1e172c0ea8c5f008e2d5488e40f787e2179c2e58d9d049a011e023860f24d90386031874d0086170c34d90db0c162a72038cb571131018e03880430bf61104411813902aa0384021901b023201c402085fb0882018c54e8163243605a45e0823d17e225b407b8b3682d311246008c4b104e42c20b1c04302c5055607080710082010c2fd901b14d6115407a88d88273046403880430bf6110409c921909a24d540e188230082465400e8b628273070c25c88a110850466070804326d503860388041008617ec22081390ba616442c98b270b0a4c2c2698de901ea003c90488c308aa222c41d8bd50a5901c62f88169023201c40b4811902e204e42e980430bf6406c0aa8c6908a603820aac169023217c40aa800481c3236c5f6884701c104660b8803b008617ec22081390ba6406c0b9844f02ea046450c805b18e105d6535805b13c105ce633805b141904662108347023203ec07e8173014e) (ReplayFast.packedGroup 6 0x23ea053c00712160234275801501be2374067811c811b02140208043920600d602180530069010e12480630e9a1bd4069800f0086004c43680a70e9e170c7348a748087034c00780a7011a029c06a80d300c61d3439280431ece00d41528003150e003c031874d19422ff206ac0d3001e018c3a687250086424408e40d3806a034c2f880d5012e2024148800d125a3d2a06ac0150086029c03290db0086001c42840d3814e0b540f1804300c61d3439288e4814f0924031874d0cca1c940218035023a050c2bc851b051500d601a811c810f00840094035806a021c02180630e9a1c9487681e305aa130c0d840938716016e24c801280a344e400940358a560d2401a80d501b2016c2e1915d0d36014400a405b80b60354124804301b219943928093023a3d9c9e582fb19760e2c78788f4806b092402180d50e4a130420b803516ae003c7b4811d18ae3d9c17d8bdb0221014606c80dc806b03648ae824900c61d2c78180d501a6014401a80a681b3092402180d50e4a14ac2e18007098203648328ff301ca27b4405869a81cb01e482283c500b60bec7b387a281b314ac12480d901aa0d245f2805b000e105c021872501ca0bec7c3813c81d3130405e8f411b2503967b3926681b30924031874f01aa14ac2e189ed01b2183407288e91be2004c593808481cb14ac4f68007082e092402180d50e4a29f4874898d05f61abc02d40d98492018c3a780d5147a14ac4f685c3014e37c406040a78a56016c0538a4311d226ca01ac05b0b86267442b803502b21a6a06ac74d00c60922069c0b901250146124805b138e018c46f80511381024e07285c301aa105c06c8093131229440698a5a81b3170c541899d156a034e6f3925d0e9e0362049c0d3012615ac57c915905f606742628da90eee291c51880431edd024e2e8800f0602024a069ca3d14fa0aac2ae80d281ab03940748a51147a2a0c53a82ab01e6003c2b480d481e70aac404803d01a611340218f05144d03a607985d101d2294c182809281e72a4418284af00aa081a074c2490086436c2578a3f0556034a072c58101bb0924031874b1e06010c25e8987131226747b783ad21c1036617d83011be2003c8a9801281ab190480d40d3859e436c87c819d09464d12066c2ff001d031e1f784ab038103164ce890b146e2f2455a40c38256425a060cb270025000e00187d8817b000c6e240bb8006473205bc00316e902ce0018f0a8163000c2a840958006154a03ec003226d01ce001862280b3000c2e0404d8b8a2762022c01f0be20332013c4b50025007e00f80608043000c205401f801e021c517801f155e240c2b7901b0e9a1ac41278995148a320c08e4013802629540138017152a0164013872f08be00841d28017065a003c180824f03e21b2473b856d11fd00860138fd714ee016401382a3008a130c3ee81d1001a0ad40268587203a0082026c027002e011402c800f041e0254060885b15fd011601390d714aa004e013804d0006004c0138073153a28ac47f807d0c0245ac022800f0ada015c52080b1132244ac3c482b4816300ac34b902a80fb009c0398a9d023a01f44c886c901a6290203ec11d11fe009c1128053001e2a1400a80bc802723fc0138073153a004c03e811c80272a5c013801320d101f62b080e480db11440074059844a009e0138a9b153a001c26b80ff1bd20162013c0b1153601845208a9b004e01b402d811d00c61d3439280431ece0bec876822f0cca033c787838b075632ec059406d823a009c2be86251536033c54a8041000a005404190fb0d560592013c11d153602ec05b806d00fa2d4c52180df172e009a036c0b70176047454d80630e963c0c02180b1152a295406f80411ede438453b806d09ea15ec27840b78176047454d80630e9a199439280430ba202c40638f6705f602dc5208a7714aa4d8c20287c9001e2a142b5806c816f290408e8579007a2a6c2e880630e9a199439280430176031c31280b101c202dc30b8bd316f902ee4da80b1138a02de01c8a9a816727940f2894c8163093c54d80b1010e018c3a687250d92050a058ca951536007c54e805520361d3412786070b860104002875f0162280c62987f5181102c61278a9b003e00143af8041153a264458b80ce815f102400740ad8606003a04cc225001d01f60208b5280b3264402d8a94809b005c54a402b83ca086a013c05521b615ec59d401384c60b2c6cd4003804e01342d580030b4600ac13e82df01fa03d4009861d0b4e17242e6906b0ab60d2c218843b0a1e05047aa402b8006009c00985a70b460b5c02c8c8f018600ac2ad4059809a009c16d82d701ea000c00985a70b460164218855a80b3340c6be81090079000e0268273009a361402180030b9617240f880ac809b000c01382530566004c2c380590155009e0138003087e172414485cb0b9a07c469088d7068202dc00382c701660ab46b54027887e000c8f38f5b277621ac07a85cb03e218742e48291104208146818341009a0262009c5cd002602ec00393468027009c06181a300fa187430f80af02423d2c1cf801310d60f6426d8188815f01f401380c3236101f601380c300063ed45e68cd880b3187c2e480f301fa0a348bc402b834610c409b40278056009c2e480030c3a172c0f8820510420a4404c834104aa0314681804d8212)))) (q (q (ReplayFast.packedGroup 6 0x33e06792b5022702940094111810a44ec01840ed819a049c68f80ec8167023c05940b9827602e2079cf59085a4552077c0571ba103a60748e4f1caa03946e640e981d203bc0798dce81d3372c0748e50813318dc079863a80b7026402d408d800e146c2bc91c10ec2077c046410980720222081c0530111011e25284a9008d03fe022801f0e5a1b1407bd02b00850306303860b0182007a007c33b001d03ce1ad800e81df0d7400740e986e6003a072c361001d015e02b800e81c3159c00740df8ada003a06ec365001d03661aa800e81ab112c00740d38886003a068c48309d1033e24183a0817b120c7c740138936004a05cc49d002502ae24f80128153128400940a78996004a052c4b7002502662598012812f0fe4009408f8c22004a033cb5700cd000e201800280bf129c498405d8c0e01e40994039849e011401c91c1000e007c03c805f0026010c08e808f09520174025408f8556181c34d875d127a47443b78feb0b2e18b424493be80ef0aac021405f823a1844127804500724704003801f0c0e01e402182ab00ee1a6c3ae91d1127a1dbc7f5838b00bd01de117809700ee005202fc62d0b2e1314052829a807300e402a805e8073023c0208038811f004c021801f0c0e01e48c0824f00820114099808480f304742be857b0af2007402580df000d000e00a84a70546000a03bc0530039001600080048007000c009403f802e240a008c301001d00060008129014e01dc04780010bd217f4220803f21ae17fc141830d002a0044009860b0b0a02141a4811d007a02a403c809881534b6c52c40798c1602a41f780790abe47b2054ca53009a263a047c077011d029e26b930d011f001c2c2808b0022004c01f80890106129418e8561003500ce04487608023137400085e90b123a5c0a68011025200fc068808f04de00ca047c1f10bfe020c0448e3c806700042f485891d2e034415f886b002204a464481f10bfe1fe400d401180023a5c128858911a604647a34001800217743098b3c8003161410780330b0a022c047800100220a22019c04b006616140458007238215fc0548089049e029c00d80350086011430686a88153001c2bf85850116146401f80850036010c25685610f71029e01f860f1ec6005203cc4a7244d00fe1018041000e4c2c08e800f0a562c9c2c28de90026022c2af803f00f22cac025403f8bce162425d8145007d029609d904a81370f840074039849e0a9401c4007800e2ab2047c0070271023600391ca805b001c016408b800e2aca044c00711ad020e0038aa480ff001c44e407b800e284203cc007103101c600381e680c7001c82a4061800e4aea02ac0070f99012e0038a80808f001c60a4045800e297a021c007149500d60038a348063001c5474025800e3132010c0071699007e0038aba803b001c4cd401b800e242200cc55f001d004615184c30179001e008801b0982007c4a2801d003e006c01080850806004400385f1002612941278005003200d200ec01f00363514022401b803e007400d804501de33f200ec01d0036004400f875f00890076003915d0036008400a801100aa010c127801d004a00c4023857d10cd011e00a915d251201540238b4310cd011e02a8f1124e6160c3228aea8063457402a8031143a26ac32289ba80634dac3a986df002a00c4495890f13e100c6409899e804b00944fc8a1513d628649518086804b457400a805510ce2e6c456401da2ba4a2495087a88037004400f824f00c61d340108015000e17c42e1915d023a0074067869b0f32283c00d8004803b04748ae923313390046003801f0be2001401880210022006415280df0072255200cc1790f3e020c93f4011800e007c2f88005006200840088019141e006e0448d2c8033001c00f8021006200442f88005068a0182008c4030be2001430a806100c61d3437a805500f6006c008801d00f201fc05293d502da0b143cf8dc700320a947a280851dbe004c0b090df004a04d4887403180c217c40038021003e0014018803480730e8c041403580c61d342e1915d0d3500c600a808316ae044a010c041003f00d45228039049e226401c82a30042093c0df8047003e001c02a80b3221a13141c9808f006243e4153809b00123eac7a58a1b0c0a0a541a14039800e007c01a8039155d011e00f8007006a011c1518aaf011600e601c803514b1011e0018020803f008400f85f900c100860108007049e00d402a8031148a00d42d08a58806300d45574021806a170c018801500420184031874d069202a2010c031002a001c010804706920382023c035000e22cc02a8349009500c6018801f00e20182018c5c300c61d3c042803125c6004c1a480f88063018c3a680850e963c0c003803116ae003c2278349006a001c045804714b1022e01a8a44808f00d42788aae806300d445985c313da1a6c256923f167e05645c04007800e02e40424007800e135c0238349000e023401880630e9a1d3c2f480350b8603e40548013105e0fcc449811701d2356c055831326e2022c60882770716145c4ca803100c61d343328035148a450c08e408d8062018c3a680350b8627b405484ad14f5011e023800681131d8c62f917d1ab1010e2f8808900861e0c041c0ff0105022601a8903014e001c485808d09d60e0c6b0874f011200542e1863d06fe) (ReplayFast.packedGroup 6 0xc7248033034a378c01fc03f11ed010e01a8041014a035c01884eb002a3b64021819d0a0a011602e871a8087002471c810125ee394c0d28043054a28e414a822b1d41010e06592e880830294047815b00e500fe234805680730a1c0124035807a000c012812f050600c40178ed9006a23f411280d2806b000c0128283005e04ac76e8de3042a00d47d28e8e806f043c28240359bc639c410b8edc806700dc724403180420212017c00916ba48ea016cedd01b20394765865d1bc5009e2368002804b4144001402388ca000a010d0ef0005007e1558a44803b005c00140198032343a00dc0df20b900260438003044a005c3978465010a006c04d800914f6003453a80ad11f6037c220911b0df21b5c82e824f1319002600180090fb9006e0048003002e007400f8021120a006c4814021824a000a00fc003003a007c01f401b8a32000c006801d11fa006c3978465010a02743ee803301ce23ea00fc0031fae400408e8003044a003400e88fd015a006c397842d0852119400a8441156e0fbc089401d8012000c00b8001013a089402b801b0e5e10b42148465010a3f5c00690d700d640046fe801d15122abc2638013004e0cb453d80cd1bd900760018017013a089402b800d0fba0cb40488dec8037000c3978431013a3f5c112800921ae01ac800801b00ae037c07080171552052405d80030002005c557800d15121cbc216842908ca021411287dd065a29ec06780cd0152131c6f5401b8006003447e8fd721ae4004004872f085a10c42148465010a089400080171216240c00c8905029202ec3ee811d019e23ec05484c7005d004611280028013000c11280030b5a17fc14287890022000c86b86190b5a17fc00482850c36074400d400980060ce41428b9d0cc60e2c80e800880370ad431a80dd0c75004604c82b480171c642ca8412800f15fc0034003801a000a003c01110bd0016056859c80070004002806100360054001918100f2007c01880850d3e1bec003803504fe044400583ef098e2b5406382fb123e012a005c0870035001e0028043010a00c400d824f003a000400f906302390016079801a8007006c0188003000e006c127806f000e002c0f180210009002e021801b049e00740039181023a07c4000801f0046418401a4007804a0054005804300f2000400f86072302006c12786790dca001c0b7801c804b006c00080410212348c05b4021806201e48af80ae8037011400d8001003e460403c80150c0e1a6c35f80f6803700c4022801b2302000403c801f0072007402182ab0042012c25d8025094e00ec05384bb0082001c886819d02ce4edc1e086bf071604743328f0e804b000400f8043055600e40608041011a131403b90d3008e00f2010c0c1000200e400f8041095e0094262808c80370114018800100c20bec8c080790086007c155801b095e3c9200dc0010072007400f80430556460400d8007008241fc00a802c8037012c01083c50102000401c801d003e010c155801b059a1a8483b4047855601a405c862b033a4d140424005800a001a01dc4a701660052019c2a3014a01ca017c38d01d900b608e8f9701150036986802f001a00cc00380df00350036029803303e23da4986800d051a00ec019930d049e00b201dc00d261a0a3c019800100e20b0c0818e62806700bc9868004805f4c340068049000200cc6ba8517005d00ce019800d111d00ce986808b261a0124003851900020034017c11d006a007400f802f008500360068017006603ac019800d06563b9a019c00d000a03d41f8800d08ba367418f80fb2191003626080bf001a00ec019932f05f6000408e8007011203fc6794033801a3da402c803b052200f404481f1212e03bc00d400d80664cbc02c82a3007600340618046801b00cc99782a31ed2003415181d0801b00340394047811207c42ab8072806701643b6803b00f6001c1f882fb00b60544023805100aa0c3c95a811d00fe02ac28d803280ab014402c803b00f61db402d804702a206bc02a841b0bde0fc4923811501562494031c3df01a1014602c82a30eda016c20d8f69007a0fc45ab808300ce01b431f8072808f05440ce803b1ed200f48e0800701ae421c0288061023a146c0238b57010601b407c805d8ce2042a023c2fb000e00ce023803280b700ec15180590836038c1f8806301fa41f402e83d500b602f4129908080bb00ec7b4805c80c70a8c0cc8063011e01ca031c05901c61db405e931b00c626fc068406380763da40518fd300bb2d5c0784059908602149898001000e018c2c083f108460bec99288431932362401e803b0126356c49a80f105f6470400385ef00aa007c0219371008a069402e93b7011e1afc02c87250a2e14c433680fb00f903c604481f101e102e60d280688127000403080070b02470400f804b095a026c8ad87430db6131426380930769018e989803b0039009601c801d003e12bc03c80c10eba3fac0208025000e12f4021811d00c60edc903829d071602e203bc03900ee0072046c079003a18ac03bc597011a0472012c07701e60112010c0790242029430584a3098246043ae87050232000401081310239008609084c123020464052802114a6009415581168243130c0254117894618ac2ca8116823312f40528001003e131c04241179e2e0472005c00b0009)) (q (ReplayFast.packedGroup 5 0xb406f806f00ae00f4025801523a900b6006800122ba011c00b8059005a0054042804d0079005e0088017003a00fa00bc00d0082005c01c8037008a14ac03080ad03e239dc3c3811d0456398410f803480730074006803f023a010400880df008a02b47b3872b0de201c40298039008501c600680450882018e88d8003811e000a01cc00d007e010406f8045015a48847b3872b0de21c8c368851b0bb600e40248029027e0a94220807322360292012c063004901be04f802480bb0174012406d8f1e0092028c051004901ae097802480d309a40124055804a01547e8405b8002242c303814b002a1a6c35f8041276e23d202ac02500a601a409a805b054a015444d40698046014a013c02700a5000e052800280cf251c9bf8fa905da1a02031c26b01610026004891880c300245004003a262000a02fd1f9000501760048d9a80b700249be40599862000a02ac0091dbd014e330800280a30a0c001404b88fa000a024c5e30005011e2ef8002808b002452940438012296a020c00911ed00fe0048a588073002451140378012262201ac009147100ce3978002805f218c517402da5d6000a014c5fd0005002e00180250062002c141803d009200240128031006a002c014802d14a63b641558a3e805b00240018283007a294c0d284eb002a11046ae80450e4100a6001802500160a0c01e80350062111c0148ed9005a00ca014c0030062002c014822500060094141803d088e00bc15581a51ca64bb46fb805711e900be004803d11ee015c3c48df68053000c004802500160a0c01e8469005223dc01f878f005d005e0048017000500be0048047000500a600180250062002c141803d088e13ac00a82ab034a357438d867111ea015c086400b8012000c01a800b006213ac01280290236367c01e802f1c4e378c0838ed9005b10c4234802d1da500a601a800b006213ac01b802f0c4a00947138e491db606642168ed9020a00f408f8de3016a00a40208e3700c600e2020c42d1db210ec8718ed315963b5a01cc0c901b6488a01bc025098a00bc7258123006600f201ac009004a189413882c28027002401c400b800600243128025006a002c7fe803c8017002401884eb002a012406b80110016294c47e81a500ae00da005c031006a0a9c27580150092035c02f80a50082025c00984c50a02002c3ba4035806200d40218049802201b2021c009006a035c01884eb002a010c263805f0a02294c39081a5008b1b149db8a3e8087000c0048025006a035c01884eb002a010c0228037034a23dc23480c3008f37e400bc0df002e2962022c03f034a01146ae403f801200fc00140338012) (q (ReplayFast.packedGroup 4 0xbc74a400b888200ca003d1b304ca1dc42cf8f08800b00342958001000a004406f800715222ad405685190016003c028803d01aa006c37c86d7003214d454181e300cd006e006800100c62a42007c001000e001455a8017146e003c39186a722422932007c00d000e00040088a91015a037c12f400b801a00440008007152202b4002899d018a006c02880570079001e006801101be001402e8051007a015c0058007131e2a2c0079150800f002c008805d00a200f402b80ad0036261c002800b002e004402e8051007a015c056801b132e146406f85d7005614c430a82ab000e3f22015c0170e463c0c0f086288037037c00d800f8d2a00aa005c00d0022037c002800b1516003c1f382a50075003e006800f1515002e0068011002e037c01a800b055628fc007c0ad00e9002e2eb80350b8a019449e4007801a00442eb851901be1dc43888549001e152c0fd804f00ba014401e80170c0e222400381a5033e06840ae800a806b175c00b8959001a28fc2538002800b00440108004805b01b4029400581be00b402984410002457402a8017010a001401a8101034a015c3c48dce800b003400a811d0af200144c74035801a014c01e806b0002005406f811d0af245742e280170d36453c35f8d3f012100b6006811d00a614ac11781e503e2) (ReplayFast.packedGroup 3 0x42003400b8005003a240c042805f007a069400088dd0b02016a000c00d000a23f4008808501a60054000890b003a240c0568003090a131c968809b11f500160088031001e002c0038005003a2aa40298055001201b4074400f801600f402b8013000e001400e8aa900a600045578021084e0214004802d000e00145548055002e373c1f18095004a01a400f80a08017001c002801d004e2aa2003c007010a008c00880e10a8a00740054007803a004407080170a8a00140008aaf0bae003c0288a2f005e0ab4003400f800a0004557801700122224522400b801600140148049041e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32647 : (runProg 6 (evenMask 217) (s32647,get4 s32647 0) p32647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h75 h78 h84 h90 h93 h104 h107 h116 h117 h118 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s32647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4464,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z5285,Z940,Z940⟩,⟨(R u121 Z2128 121),Z5716,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u128 128),Z6926,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z247,(R (R Z4794 u26 26) u90 90),Z247,Z247⟩,⟨Z1427,(R (R Z5371 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2294,Z5968,Z2294,Z2294⟩,⟨Z3449,(R Z7590 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z546,(R (R (R Z5081 u26 26) u84 84) u90 90),Z546,Z546⟩,⟨Z1724,(R Z5484 u117 117),Z1724,Z1724⟩,⟨(R Z2475 u64 64),Z6304,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3727⟩,⟨⟨(R u7 Z714 7),(R (R Z5189 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1866 u104 104),Z5602,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z2790 62),(R Z6558 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R (R (R Z5313 u26 26) u90 90) u93 93),Z1038,Z1038⟩,⟨Z2186,(R Z5743 u117 117),Z2186,Z2186⟩,⟨(R u126 Z3209 126),(R Z7133 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4831,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1541 126),(R (R Z5398 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2347,(R Z6012 u104 104),Z2347,Z2347⟩,⟨Z3528,(R Z7678 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u75 Z581 75),(R (R Z5102 u84 84) u93 93),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1753,(R Z5516 u93 93),Z1753,Z1753⟩,⟨(R u121 Z2541 121),(R Z6362 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3764⟩,⟨⟨Z775,Z5209,Z775,Z775⟩,⟨(R Z1922 u117 117),Z5636,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2948 57),(R Z6622 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4671,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1114 88),(R (R (R Z5332 u26 26) u90 90) u93 93),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2242,Z5777,Z2242,Z2242⟩,⟨Z3333,Z7414,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z365 71),Z4861,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5424 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6068,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3616,(R (R Z7759 u28 28) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z620 u14 14),(R Z5131 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1790 u43 43),(R Z5537 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2611 u118 118),(R Z6410 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3823⟩,⟨⟨Z802,Z5236,Z802,Z802⟩,⟨(R (R Z1974 u104 104) u118 118),Z5662,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2964 121),(R Z6694 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨Z180,(R (R Z4768 u26 26) u90 90),Z180,Z180⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5351 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2272 107),Z5838,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3385,(R Z7510 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z470,(R Z5061 u84 84),Z470,Z470⟩,⟨(R Z1655 u128 128),Z5454,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2441,Z6238,Z2441,Z2441⟩,⟨Z3672,(R Z7792 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u78 Z689 78),(R Z5165 u84 84),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1828,(R Z5572 u93 93),Z1828,Z1828⟩,⟨Z2670,(R Z6476 u104 104),Z2670,Z2670⟩,Z3875⟩,⟨⟨Z859,Z5257,Z859,Z859⟩,⟨Z2041,Z5693,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6846 u28 28) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5294 u117 117),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2145,(R Z5728 u117 117),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4799 u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5376 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,Z5976,Z2310,Z2310⟩,⟨Z3472,(R Z7594 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z564,(R (R (R Z5086 u26 26) u84 84) u90 90),Z564,Z564⟩,⟨Z1735,Z5489,Z1735,Z1735⟩,⟨Z2487,Z6318,Z2487,Z2487⟩,Z3737⟩,⟨⟨(R u71 Z733 71),(R (R Z5195 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5607,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u120 (R u119 Z2859 119) 120),Z6572,(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4584,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5317 u26 26) u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u107 (R u75 Z2219 75) 107),Z5752,(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7143 u116 116),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4838,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1554,(R (R Z5403 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u62 Z2356 62),(R Z6022 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3574,(R Z7735 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z585,(R (R Z5109 u84 84) u93 93),Z585,Z585⟩,⟨Z1757,(R Z5522 u93 93),Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z6374,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3780⟩,⟨⟨(R Z780 u14 14),Z5216,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1928,Z5642,Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z6644,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4716 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,(R Z5784 u117 117),Z2256,Z2256⟩,⟨Z3351,(R Z7456 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),Z4866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1605 u87 87) u93 93),Z5431,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R Z2423 u43 43),(R Z6082 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3632,Z7769,Z3632,Z3632⟩⟩,⟨⟨(R u78 Z626 78),(R Z5137 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u107 Z1805 107),(R Z5544 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2634 u55 55),Z6428,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3854⟩,⟨⟨(R u1 Z814 1),Z5241,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1981 7),Z5667,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6784,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4777,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1368,(R (R Z5356 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u107 Z2276 107),Z5846,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3412,(R Z7528 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z481,(R Z5066 u84 84),Z481,Z481⟩,⟨(R u1 Z1672 1),Z5459,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,(R Z6254 u28 28),Z2451,Z2451⟩,⟨Z3689,(R (R Z7810 u104 104) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u78 Z693 78),(R Z5171 u84 84),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1832,(R Z5580 u93 93),Z1832,Z1832⟩,⟨Z2680,(R Z6488 u116 116),Z2680,Z2680⟩,Z3879⟩,⟨⟨Z887,Z5262,Z887,Z887⟩,⟨(R Z2054 u56 56),(R Z5698 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3057 121),Z6859,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4397 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4516,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,Z5301,Z973,Z973⟩,⟨Z2157,Z5733,Z2157,Z2157⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6999 u28 28) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4813 u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5381 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2320,(R Z5992 u28 28),Z2320,Z2320⟩,⟨Z3501,Z7601,Z3501,Z3501⟩⟩,⟨⟨(R u75 Z573 75),(R Z5091 u84 84),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1741,(R Z5495 u117 117),Z1741,Z1741⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6332 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3752⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5200 u26 26) u90 90),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1893,(R Z5613 u117 117),Z1893,Z1893⟩,⟨(R u57 Z2938 57),Z6588,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R (R Z5322 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u107 (R u75 Z2224 75) 107),Z5766,(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨(R Z3260 u128 128),Z7337,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4843,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1568,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1568,Z1568⟩,⟨(R u126 Z2377 126),Z6042,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3591,(R Z7741 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z589,(R (R Z5114 u84 84) u93 93),Z589,Z589⟩,⟨Z1761,(R Z5527 u93 93),Z1761,Z1761⟩,⟨Z2581,(R Z6382 u104 104),Z2581,Z2581⟩,Z3786⟩,⟨⟨(R u78 Z788 78),(R Z5223 u93 93),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1934,(R Z5649 u117 117),Z1934,Z1934⟩,⟨(R u121 Z2956 121),Z6660,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4268 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4755 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5341 u26 26) u90 90),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2260,Z5818,Z2260,Z2260⟩,⟨Z3357,(R Z7472 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),Z4887,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z5441,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R u107 Z2432 107),Z6092,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3641,(R Z7774 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u78 Z679 78),(R Z5142 u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1819,(R Z5559 u93 93),Z1819,Z1819⟩,⟨Z2655,(R Z6442 u116 116),Z2655,Z2655⟩,Z3861⟩,⟨⟨(R u65 Z843 65),Z5246,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),Z5681,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R Z6796 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4312 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4785 u26 26) u90 90) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u75 Z1373 75),(R (R Z5361 u26 26) u90 90),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2280,Z5856,Z2280,Z2280⟩,⟨Z3434,(R Z7534 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z5072 u84 84),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u65 Z1695 65),Z5465,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2458,Z6268,Z2458,Z2458⟩,⟨Z3696,(R Z7838 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u78 Z700 78),(R Z5177 u84 84),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1836,Z5590,Z1836,Z1836⟩,⟨(R Z2740 u55 55),(R Z6540 u28 28),(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z3883⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5267,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5704 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3071,Z6865,Z3071,Z3071⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4540 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z992 u24 24) u28 28),Z5306,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2173,Z5738,Z2173,Z2173⟩,⟨(R u126 Z3198 126),Z7086,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4819 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1469 u30 30),(R (R (R Z5393 u26 26) u90 90) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2342,Z6002,Z2342,Z2342⟩,⟨Z3515,(R Z7646 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u75 Z577 75),(R Z5097 u84 84),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1749,(R Z5509 u93 93),Z1749,Z1749⟩,⟨(R u57 Z2509 57),(R Z6344 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3759⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1908,Z5626,Z1908,Z1908⟩,⟨(R u57 Z2942 57),Z6604,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4648,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1104 88),(R (R (R Z5327 u26 26) u90 90) u93 93),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z5772,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨Z3322,(R Z7388 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z343 7),Z4853,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1585,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z6052,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3611,(R (R Z7749 u28 28) u104 104),Z3611,Z3611⟩⟩,⟨⟨Z598,(R Z5126 u84 84),Z598,Z598⟩,⟨Z1765,(R Z5532 u93 93),Z1765,Z1765⟩,⟨Z2586,Z6392,Z2586,Z2586⟩,Z3803⟩,⟨⟨(R u78 Z797 78),(R Z5230 u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1957,Z5657,Z1957,Z1957⟩,⟨(R u121 Z2960 121),(R Z6674 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4761 u84 84),Z162,Z162⟩,⟨(R u57 Z1253 57),(R (R Z5346 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2266 u43 43),Z5823,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3375,(R Z7486 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z444,Z4893,Z444,Z444⟩,⟨Z1638,Z5447,Z1638,Z1638⟩,⟨Z2437,Z6110,Z2437,Z2437⟩,⟨Z3647,(R Z7787 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u78 Z683 78),(R Z5152 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1823,(R Z5566 u93 93),Z1823,Z1823⟩,⟨Z2659,Z6460,Z2659,Z2659⟩,Z3866⟩,⟨⟨(R u65 Z851 65),Z5252,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5687,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z3031 57),(R Z6840 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4348⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4789 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u75 Z1384 75),(R (R Z5366 u26 26) u90 90),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2285,(R Z5871 u117 117),Z2285,Z2285⟩,⟨Z3443,(R Z7562 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨Z1706,Z5471,Z1706,Z1706⟩,⟨Z2465,(R Z6288 u116 116),Z2465,Z2465⟩,Z3712⟩,⟨⟨(R u78 Z704 78),(R (R Z5183 u84 84) u117 117),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1848,Z5597,Z1848,Z1848⟩,⟨(R u62 Z2777 62),(R (R Z6550 u28 28) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3918 u93 93)⟩,⟨⟨Z917,Z5272,Z917,Z917⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5711,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6876 u104 104) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4469,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R Z5288 u117 117),Z941,Z941⟩,⟨Z2136,Z5725,Z2136,Z2136⟩,⟨(R (R Z3123 u116 116) u128 128),Z6950,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4795 u26 26) u90 90) u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1430,(R (R Z5372 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2295,Z5970,Z2295,Z2295⟩,⟨Z3469,(R Z7591 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z557,(R (R (R Z5082 u26 26) u84 84) u90 90),Z557,Z557⟩,⟨Z1726,Z5486,Z1726,Z1726⟩,⟨(R Z2477 u64 64),(R Z6310 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3729⟩,⟨⟨(R u7 Z719 7),(R Z5192 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5603,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u62 Z2792 62),(R Z6560 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5314 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2187,Z5746,Z2187,Z2187⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z7135 u28 28) u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4832,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2348,Z6014,Z2348,Z2348⟩,⟨Z3531,(R Z7683 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u75 Z582 75),(R (R Z5103 u84 84) u93 93),(R u75 Z582 75),(R u75 Z582 75)⟩,⟨Z1754,(R Z5519 u93 93),Z1754,Z1754⟩,⟨(R u121 Z2542 121),(R Z6364 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨Z776,Z5210,Z776,Z776⟩,⟨(R Z1923 u117 117),Z5637,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2949 121),Z6632,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4676,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1116 88),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2253,Z5778,Z2253,Z2253⟩,⟨Z3337,(R Z7424 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4862,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5425 u93 93),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6070,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3618,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R Z621 u14 14),(R Z5132 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1791 u43 43),(R (R Z5538 u93 93) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6412 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3830⟩,⟨⟨Z803,Z5237,Z803,Z803⟩,⟨(R Z1975 u118 118),Z5664,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6696 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨⟨Z185,Z4771,Z185,Z185⟩,⟨Z1341,(R (R Z5352 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u107 Z2273 107),(R Z5839 u117 117),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3386,(R Z7522 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z473 78),(R Z5062 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1659,Z5456,Z1659,Z1659⟩,⟨Z2443,Z6240,Z2443,Z2443⟩,⟨Z3674,(R Z7798 u104 104),Z3674,Z3674⟩⟩,⟨⟨(R u78 Z690 78),(R Z5166 u84 84),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1829,(R (R Z5573 u93 93) u117 117),Z1829,Z1829⟩,⟨Z2674,Z6480,Z2674,Z2674⟩,Z3876⟩,⟨⟨Z864,Z5258,Z864,Z864⟩,⟨Z2048,(R Z5694 u117 117),Z2048,Z2048⟩,⟨(R u121 Z3048 121),(R Z6851 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4492,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5296,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2147,Z5730,Z2147,Z2147⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6976,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z288 78),Z4800,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1443 u90 90),(R (R Z5377 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2316,Z5980,Z2316,Z2316⟩,⟨Z3475,(R (R Z7595 u28 28) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1738,Z5492,Z1738,Z1738⟩,⟨Z2493,Z6324,Z2493,Z2493⟩,Z3738⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5196 u26 26) u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1871,Z5609,Z1871,Z1871⟩,⟨(R u119 Z2868 119),Z6576,(R u119 Z2868 119),(R u119 Z2868 119)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4587,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5319 u26 26) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 Z2220 107),Z5761,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3234 u64 64),(R Z7168 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z4839,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1557,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1557,Z1557⟩,⟨(R u62 Z2360 62),(R Z6024 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3575,(R (R Z7736 u28 28) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z586,(R (R Z5110 u84 84) u93 93),Z586,Z586⟩,⟨Z1758,(R Z5524 u93 93),Z1758,Z1758⟩,⟨Z2560,Z6376,Z2560,Z2560⟩,Z3782⟩,⟨⟨(R Z782 u14 14),(R Z5218 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1929,(R Z5643 u117 117),Z1929,Z1929⟩,⟨(R u121 Z2953 121),(R Z6646 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4719 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2257,(R Z5785 u117 117),Z2257,Z2257⟩,⟨Z3352,Z7457,Z3352,Z3352⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4867,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1606,Z5435,Z1606,Z1606⟩,⟨(R u107 Z2428 107),(R Z6084 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3633,(R Z7771 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u78 Z629 78),(R Z5138 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u107 Z1808 107),(R Z5545 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2635 u55 55),(R Z6432 u104 104),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3858⟩,⟨⟨(R u1 Z817 1),Z5242,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),(R Z5668 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6786,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4782,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1369,(R (R Z5357 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u107 Z2277 107),(R Z5848 u117 117),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3413,(R (R Z7529 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z484 78),(R Z5067 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u65 Z1689 65),(R Z5460 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z6256 u28 28),Z2454,Z2454⟩,⟨Z3690,(R Z7813 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u78 Z695 78),(R Z5172 u84 84),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1833,(R (R Z5582 u93 93) u117 117),Z1833,Z1833⟩,⟨Z2681,(R Z6534 u28 28),Z2681,Z2681⟩,Z3880⟩,⟨⟨Z897,Z5263,Z897,Z897⟩,⟨(R Z2055 u56 56),Z5700,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6860,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,Z5302,Z974,Z974⟩,⟨Z2159,(R Z5734 u117 117),Z2159,Z2159⟩,⟨(R u62 Z3181 62),Z7001,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z296,(R Z4814 u93 93),Z296,Z296⟩,⟨Z1459,(R (R Z5390 u26 26) u90 90),Z1459,Z1459⟩,⟨Z2332,Z5996,Z2332,Z2332⟩,⟨Z3505,(R Z7603 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u75 Z574 75),(R Z5092 u84 84),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1743,Z5498,Z1743,Z1743⟩,⟨(R (R Z2505 u104 104) u128 128),Z6334,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3753⟩,⟨⟨(R u71 Z745 71),(R (R Z5201 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1898,Z5615,Z1898,Z1898⟩,⟨(R u57 Z2939 57),Z6592,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4635 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R (R Z5323 u26 26) u90 90) u117 117),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u107 (R u75 Z2225 75) 107),Z5767,(R u107 (R u75 Z2225 75) 107),(R u107 (R u75 Z2225 75) 107)⟩,⟨Z3317,(R Z7358 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),(R Z4845 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1569,(R (R Z5410 u26 26) u90 90),Z1569,Z1569⟩,⟨(R u126 Z2380 126),Z6044,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3593,(R (R Z7743 u28 28) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z590,(R Z5115 u84 84),Z590,Z590⟩,⟨Z1762,(R (R Z5528 u93 93) u117 117),Z1762,Z1762⟩,⟨Z2582,(R Z6384 u104 104),Z2582,Z2582⟩,Z3787⟩,⟨⟨Z791,(R Z5224 u93 93),Z791,Z791⟩,⟨Z1937,Z5652,Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z6664,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4756 u84 84),Z141,Z141⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z5342 u26 26) u90 90),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2261,(R Z5819 u117 117),Z2261,Z2261⟩,⟨Z3359,(R Z7479 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4888,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5443,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),(R Z6094 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3642,(R Z7777 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u78 Z680 78),(R Z5143 u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1820,(R Z5560 u93 93),Z1820,Z1820⟩,⟨(R u119 Z2656 119),(R Z6444 u116 116),(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3862⟩,⟨⟨(R u65 Z845 65),Z5247,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1995 7),Z5682,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z6804 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4786 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u75 Z1375 75),(R (R Z5362 u26 26) u90 90),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2281,(R Z5858 u117 117),Z2281,Z2281⟩,⟨Z3437,Z7535,Z3437,Z3437⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u65 Z1698 65),Z5466,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z6272,Z2459,Z2459⟩,⟨Z3707,(R (R Z7844 u104 104) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u78 Z701 78),(R Z5178 u84 84),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1837,Z5591,Z1837,Z1837⟩,⟨(R Z2741 u55 55),(R Z6542 u28 28),(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z3884⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5269,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z5707,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3079,(R Z6867 u116 116),Z3079,Z3079⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4548,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5308 u117 117),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2177,(R Z5739 u117 117),Z2177,Z2177⟩,⟨(R u126 Z3199 126),(R Z7097 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4825 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1470 u30 30),(R (R Z5395 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2344,Z6004,Z2344,Z2344⟩,⟨Z3519,(R Z7648 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u75 Z578 75),(R (R Z5098 u84 84) u117 117),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1750,(R Z5511 u93 93),Z1750,Z1750⟩,⟨(R u57 Z2512 57),Z6350,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3760⟩,⟨⟨(R u71 Z751 71),(R (R Z5206 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1919,Z5630,Z1919,Z1919⟩,⟨(R u57 Z2943 57),(R Z6610 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1105 88),(R (R (R Z5328 u26 26) u90 90) u93 93),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z5773,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3326,(R Z7393 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),Z4854,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1586,(R (R Z5417 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u126 Z2388 126),Z6056,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,(R (R Z7752 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z599,(R Z5127 u84 84),Z599,Z599⟩,⟨Z1771,(R Z5534 u93 93),Z1771,Z1771⟩,⟨Z2596,(R Z6394 u116 116),Z2596,Z2596⟩,Z3805⟩,⟨⟨(R u78 Z798 78),(R (R Z5231 u93 93) u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1968,Z5658,Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R Z6680 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,(R Z4762 u84 84),Z163,Z163⟩,⟨(R u57 Z1254 57),(R (R Z5347 u26 26) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2269 107),Z5831,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3380,(R Z7491 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4897,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u88 Z1640 88),Z5448,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u107 Z2438 107),Z6114,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3651,(R Z7788 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5153 u84 84) u117 117),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1824,(R Z5567 u93 93),Z1824,Z1824⟩,⟨(R Z2663 u116 116),Z6464,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3868⟩,⟨⟨(R u65 Z853 65),Z5253,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2021 71),Z5688,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R Z6841 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4791 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u75 Z1386 75),(R (R Z5367 u26 26) u90 90),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2286,Z5956,Z2286,Z2286⟩,⟨Z3445,(R Z7568 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1712,Z5472,Z1712,Z1712⟩,⟨Z2467,Z6294,Z2467,Z2467⟩,Z3713⟩,⟨⟨Z705,(R Z5185 u84 84),Z705,Z705⟩,⟨Z1853,Z5598,Z1853,Z1853⟩,⟨(R u62 Z2780 62),(R (R Z6552 u28 28) u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z3988 u26 26) u90 90)⟩,⟨⟨Z924,(R Z5273 u117 117),Z924,Z924⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5712,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6879 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4471,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,Z5291,Z943,Z943⟩,⟨Z2140,Z5726,Z2140,Z2140⟩,⟨Z3124,(R Z6961 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4797 u26 26) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1439,(R (R Z5374 u26 26) u90 90),Z1439,Z1439⟩,⟨Z2297,Z5972,Z2297,Z2297⟩,⟨Z3470,(R (R Z7592 u28 28) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z559,(R (R (R Z5083 u26 26) u84 84) u90 90),Z559,Z559⟩,⟨Z1729,Z5487,Z1729,Z1729⟩,⟨(R Z2480 u64 64),(R Z6312 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3733⟩,⟨⟨(R u7 Z720 7),(R (R Z5193 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1868 u116 116),(R Z5604 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 (R u119 Z2856 119) 120),(R (R Z6562 u28 28) u116 116),(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,(R (R Z4133 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4575 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1047,(R (R Z5315 u26 26) u90 90),Z1047,Z1047⟩,⟨Z2188,(R Z5748 u117 117),Z2188,Z2188⟩,⟨Z3211,Z7137,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z324 71),(R Z4834 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5401 u26 26) u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 Z2351 62),Z6016,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3534,(R Z7733 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z583,(R (R Z5105 u84 84) u93 93),Z583,Z583⟩,⟨Z1755,(R Z5520 u93 93),Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6366,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨Z777,Z5211,Z777,Z777⟩,⟨Z1924,Z5638,Z1924,Z1924⟩,⟨(R u121 Z2950 121),(R Z6634 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z5334 u26 26) u90 90) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2254,Z5781,Z2254,Z2254⟩,⟨Z3339,(R Z7449 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4863,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5426 u93 93),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2401,Z6076,Z2401,Z2401⟩,⟨Z3619,(R (R Z7764 u28 28) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R Z623 u14 14),(R Z5133 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u107 Z1796 107),(R Z5540 u93 93),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2613,Z6416,Z2613,Z2613⟩,Z3833⟩,⟨⟨Z809,Z5239,Z809,Z809⟩,⟨(R (R Z1976 u104 104) u118 118),Z5665,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6702 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4772,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1363 u28 28),(R (R Z5353 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2274 107),Z5841,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3388,(R (R Z7526 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z477 78),(R Z5063 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u1 Z1663 1),Z5457,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2444 107),Z6244,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3675,Z7799,Z3675,Z3675⟩⟩,⟨⟨(R u78 Z691 78),(R Z5167 u84 84),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1830,(R Z5576 u93 93),Z1830,Z1830⟩,⟨Z2675,Z6484,Z2675,Z2675⟩,Z3877⟩,⟨⟨Z877,Z5260,Z877,Z877⟩,⟨Z2052,Z5696,Z2052,Z2052⟩,⟨(R u121 Z3055 121),Z6856,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4393 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4499 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5297,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2149,Z5731,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6992 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4808,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2318,Z5984,Z2318,Z2318⟩,⟨Z3489,Z7597,Z3489,Z3489⟩⟩,⟨⟨(R (R Z571 u11 11) u28 28),(R (R Z5088 u84 84) u93 93),(R (R Z571 u11 11) u28 28),(R (R Z571 u11 11) u28 28)⟩,⟨Z1739,Z5493,Z1739,Z1739⟩,⟨(R (R Z2501 u104 104) u128 128),Z6328,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3739⟩,⟨⟨(R u71 Z739 71),(R (R Z5197 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1879,Z5610,Z1879,Z1879⟩,⟨(R u119 (R (R Z2877 u87 87) u117 117) 119),Z6580,(R u119 (R (R Z2877 u87 87) u117 117) 119),(R u119 (R (R Z2877 u87 87) u117 117) 119)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4624,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5320 u26 26) u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u107 (R u75 Z2222 75) 107),Z5762,(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨(R (R Z3235 u55 55) u64 64),(R Z7322 u28 28),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z334,Z4841,Z334,Z334⟩,⟨Z1560,(R (R Z5406 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u62 Z2362 62),Z6030,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3579,(R Z7737 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z587,(R (R (R Z5111 u84 84) u93 93) u117 117),Z587,Z587⟩,⟨Z1759,(R Z5525 u93 93),Z1759,Z1759⟩,⟨Z2566,Z6378,Z2566,Z2566⟩,Z3783⟩,⟨⟨(R u78 Z785 78),Z5221,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1930,Z5646,Z1930,Z1930⟩,⟨(R u121 Z2954 121),(R Z6648 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1222 88),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2258,Z5788,Z2258,Z2258⟩,⟨Z3353,Z7458,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),Z4883,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5437,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6086,Z2429,Z2429⟩,⟨Z3635,Z7772,Z3635,Z3635⟩⟩,⟨⟨(R u78 Z632 78),(R Z5140 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1814 u67 67),(R Z5549 u93 93),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u119 Z2651 119),Z6434,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3859⟩,⟨⟨(R u1 Z823 1),(R Z5243 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),Z5670,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6788 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4783,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u75 Z1370 75),(R (R Z5358 u26 26) u90 90),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u107 Z2278 107),Z5852,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3415,Z7531,Z3415,Z3415⟩⟩,⟨⟨(R Z490 u90 90),(R Z5068 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1692 65),Z5462,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2455,Z6260,Z2455,Z2455⟩,⟨Z3691,(R Z7823 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u78 Z696 78),(R Z5173 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1834,(R Z5586 u93 93),Z1834,Z1834⟩,⟨Z2682,(R Z6536 u28 28),Z2682,Z2682⟩,Z3881⟩,⟨⟨Z909,(R Z5264 u117 117),Z909,Z909⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z6861 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R Z5303 u117 117),Z980,Z980⟩,⟨Z2162,Z5736,Z2162,Z2162⟩,⟨(R u62 Z3191 62),(R Z7007 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4816 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1461,(R (R Z5391 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2336,Z5998,Z2336,Z2336⟩,⟨Z3509,(R Z7628 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u75 Z575 75),(R Z5094 u84 84),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1744,Z5502,Z1744,Z1744⟩,⟨(R (R Z2506 u104 104) u128 128),Z6340,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3754⟩,⟨⟨(R u71 Z746 71),(R (R Z5202 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,Z5616,Z1899,Z1899⟩,⟨(R u57 Z2940 57),(R Z6594 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5325 u26 26) u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u107 Z2226 107),Z5768,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3318,(R (R Z7360 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),Z4847,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1574,(R (R Z5411 u26 26) u90 90),Z1574,Z1574⟩,⟨(R u126 Z2382 126),Z6046,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3594,(R Z7744 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z591,(R Z5121 u84 84),Z591,Z591⟩,⟨Z1763,(R Z5530 u93 93),Z1763,Z1763⟩,⟨Z2584,Z6386,Z2584,Z2584⟩,Z3789⟩,⟨⟨(R u78 Z795 78),(R Z5227 u93 93),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1945,Z5653,Z1945,Z1945⟩,⟨(R u121 Z2958 121),(R Z6666 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4272 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4757 u84 84),Z158,Z158⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R (R Z5344 u26 26) u90 90),(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨Z2262,Z5821,Z2262,Z2262⟩,⟨Z3372,(R (R Z7481 u104 104) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4889,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u88 Z1634 88),Z5444,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u107 Z2434 107),(R Z6096 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3644,(R Z7780 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u78 Z681 78),(R Z5150 u84 84),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1821,(R Z5564 u93 93),Z1821,Z1821⟩,⟨(R u119 Z2657 119),(R Z6454 u28 28),(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3863⟩,⟨⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2016 71),(R Z5683 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R Z6808 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4787 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u75 Z1379 75),(R (R Z5363 u26 26) u90 90),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2282,(R Z5859 u117 117),Z2282,Z2282⟩,⟨Z3439,(R Z7537 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u65 Z1703 65),Z5467,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,(R Z6276 u104 104),Z2461,Z2461⟩,⟨Z3708,(R (R Z7846 u104 104) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u78 Z702 78),(R Z5181 u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1838,Z5592,Z1838,Z1838⟩,⟨Z2744,(R Z6544 u28 28),Z2744,Z2744⟩,Z3885⟩,⟨⟨(R Z915 u90 90),Z5270,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2117 121),Z5709,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),(R Z6872 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4420 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4552,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5309 u117 117),Z1023,Z1023⟩,⟨Z2183,Z5741,Z2183,Z2183⟩,⟨(R u126 Z3205 126),Z7098,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4826,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1471 u30 30),(R (R Z5396 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2345,Z6008,Z2345,Z2345⟩,⟨Z3521,(R (R Z7650 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u75 Z579 75),(R Z5100 u84 84),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1751,(R Z5513 u93 93),Z1751,Z1751⟩,⟨(R u57 Z2518 57),Z6354,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3762⟩,⟨⟨Z758,(R (R Z5207 u26 26) u90 90),Z758,Z758⟩,⟨(R Z1920 u117 117),Z5631,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z6614,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4659 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R (R Z5329 u26 26) u90 90) u93 93),Z1108,Z1108⟩,⟨(R u107 (R u75 Z2234 75) 107),Z5774,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3327,(R Z7401 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z362 71),(R Z4855 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1589,(R Z5419 u93 93),Z1589,Z1589⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6062 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3614,(R Z7755 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z615,(R Z5128 u84 84),Z615,Z615⟩,⟨(R Z1787 u43 43),(R Z5535 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6396 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3806⟩,⟨⟨(R u78 Z799 78),(R Z5234 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5659 u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4763 u84 84),Z164,Z164⟩,⟨(R u121 Z1276 121),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2270 107),(R Z5834 u117 117),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3382,Z7492,Z3382,Z3382⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u88 Z1646 88),Z5452,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u107 Z2439 107),(R Z6130 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3661,(R (R Z7789 u104 104) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u78 Z686 78),(R Z5155 u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1825,(R (R Z5568 u93 93) u117 117),Z1825,Z1825⟩,⟨Z2668,Z6468,Z2668,Z2668⟩,Z3873⟩,⟨⟨(R u65 Z854 65),(R Z5254 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5691,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u121 Z3045 121),(R (R Z6843 u28 28) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4792 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1389,(R (R Z5368 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2287,Z5958,Z2287,Z2287⟩,⟨Z3446,(R Z7588 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1720,Z5481,Z1720,Z1720⟩,⟨Z2469,Z6296,Z2469,Z2469⟩,Z3715⟩,⟨⟨(R u7 Z707 7),(R Z5186 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1859,Z5600,Z1859,Z1859⟩,⟨(R u62 Z2781 62),(R Z6554 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4004⟩,⟨⟨Z926,Z5275,Z926,Z926⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5713 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6881 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4472,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,Z5292,Z958,Z958⟩,⟨Z2141,Z5727,Z2141,Z2141⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6962,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z270,(R (R Z4798 u26 26) u90 90),Z270,Z270⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5375 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2304,Z5974,Z2304,Z2304⟩,⟨Z3471,(R Z7593 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z561,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z561,Z561⟩,⟨Z1734,Z5488,Z1734,Z1734⟩,⟨Z2484,Z6316,Z2484,Z2484⟩,Z3735⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5606,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u120 (R u119 Z2857 119) 120),(R (R Z6564 u28 28) u116 116),(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4576 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R (R Z5316 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u107 Z2217 107),(R Z5749 u117 117),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z7140 u104 104),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4837,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1553,(R (R Z5402 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u62 Z2354 62),Z6020,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3572,(R Z7734 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z584,(R (R Z5107 u84 84) u93 93),Z584,Z584⟩,⟨Z1756,(R Z5521 u93 93),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6370,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩,⟨⟨(R Z779 u14 14),Z5215,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1925,(R Z5639 u117 117),Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z6636 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4259 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2255,Z5782,Z2255,Z2255⟩,⟨Z3341,(R (R Z7451 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z387,(R Z4864 u117 117),Z387,Z387⟩,⟨(R Z1604 u87 87),(R Z5429 u93 93),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2404,Z6078,Z2404,Z2404⟩,⟨Z3620,(R (R Z7766 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z625,(R Z5136 u84 84),Z625,Z625⟩,⟨(R u107 Z1799 107),(R Z5543 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2623,Z6424,Z2623,Z2623⟩,Z3835⟩,⟨⟨Z811,Z5240,Z811,Z811⟩,⟨Z1977,Z5666,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6704 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4296 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4774,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5355 u26 26) u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u107 Z2275 107),Z5842,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3390,(R Z7527 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z479 78),(R Z5065 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u1 Z1666 1),Z5458,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2446 107),Z6248,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3677,(R Z7801 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5168 u84 84) u117 117),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1831,(R (R Z5577 u93 93) u117 117),Z1831,Z1831⟩,⟨Z2676,(R Z6486 u116 116),Z2676,Z2676⟩,Z3878⟩,⟨⟨(R Z885 u26 26),Z5261,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2053 u56 56),Z5697,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6858 u104 104),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4511,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5299 u117 117),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2151,Z5732,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6997 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u78 Z291 78),Z4812,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1445 u84 84),(R (R Z5380 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2319,(R Z5990 u28 28),Z2319,Z2319⟩,⟨Z3495,(R Z7600 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z572 u28 28),(R Z5089 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1740,Z5494,Z1740,Z1740⟩,⟨(R Z2503 u128 128),(R Z6330 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3750⟩,⟨⟨(R u71 Z740 71),(R (R Z5198 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1888,Z5611,Z1888,Z1888⟩,⟨(R u57 Z2933 57),(R Z6584 u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4628,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R (R Z5321 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u107 Z2223 107),Z5763,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u119 Z3257 119),(R Z7333 u28 28),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u7 Z335 7),Z4842,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1566,(R (R Z5407 u26 26) u90 90),Z1566,Z1566⟩,⟨(R u62 Z2365 62),Z6040,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3589,(R (R Z7739 u28 28) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z588,(R (R Z5113 u84 84) u93 93),Z588,Z588⟩,⟨Z1760,(R Z5526 u93 93),Z1760,Z1760⟩,⟨Z2576,Z6380,Z2576,Z2576⟩,Z3784⟩,⟨⟨(R u78 Z787 78),(R Z5222 u93 93),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1931,(R Z5648 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R Z6656 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4267 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4754 u84 84) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z5340 u26 26) u90 90),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2259,Z5817,Z2259,Z2259⟩,⟨Z3355,(R Z7469 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),Z4884,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5438,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2430,Z6090,Z2430,Z2430⟩,⟨Z3637,Z7773,Z3637,Z3637⟩⟩,⟨⟨(R Z651 u93 93),(R Z5141 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1818,(R Z5550 u93 93),Z1818,Z1818⟩,⟨(R u119 Z2652 119),Z6440,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3860⟩,⟨⟨(R u65 Z840 65),Z5245,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z5671,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z6791 u116 116),Z3018,Z3018⟩,(R (R Z4311 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z4784 u26 26) u90 90),Z194,Z194⟩,⟨Z1372,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1372,Z1372⟩,⟨Z2279,Z5855,Z2279,Z2279⟩,⟨Z3420,Z7532,Z3420,Z3420⟩⟩,⟨⟨(R u75 Z522 75),(R Z5071 u84 84),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u65 Z1694 65),Z5463,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2456,Z6264,Z2456,Z2456⟩,⟨Z3692,(R (R Z7825 u104 104) u116 116),Z3692,Z3692⟩⟩,⟨⟨(R u78 Z699 78),(R Z5176 u84 84),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1835,Z5588,Z1835,Z1835⟩,⟨Z2686,(R Z6538 u28 28),Z2686,Z2686⟩,Z3882⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5266,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z5703 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6864 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4539 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z5305,Z986,Z986⟩,⟨Z2171,Z5737,Z2171,Z2171⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7032 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4818 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1464,(R (R Z5392 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2339,Z6000,Z2339,Z2339⟩,⟨Z3510,(R Z7643 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u75 Z576 75),(R Z5095 u84 84),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1746,Z5508,Z1746,Z1746⟩,⟨Z2507,(R Z6342 u116 116),Z2507,Z2507⟩,Z3756⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5203 u26 26) u90 90),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1902,Z5625,Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6596 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4647,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1103 88),(R (R Z5326 u26 26) u90 90),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z5769,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3319,(R Z7365 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),Z4849,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1579,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1579,Z1579⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6050,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3610,(R (R Z7746 u28 28) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z592,(R Z5122 u84 84),Z592,Z592⟩,⟨Z1764,(R Z5531 u93 93),Z1764,Z1764⟩,⟨Z2585,Z6390,Z2585,Z2585⟩,Z3801⟩,⟨⟨(R u78 Z796 78),(R Z5228 u93 93),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1949,Z5655,Z1949,Z1949⟩,⟨(R u121 Z2959 121),(R Z6668 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R Z4758 u84 84),Z161,Z161⟩,⟨(R u57 Z1248 57),(R (R Z5345 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u43 43),Z5822,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3373,(R Z7484 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z440,Z4892,Z440,Z440⟩,⟨(R u88 Z1637 88),Z5446,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2435,Z6108,Z2435,Z2435⟩,⟨Z3645,(R Z7782 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u78 Z682 78),(R Z5151 u84 84),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1822,(R Z5565 u93 93),Z1822,Z1822⟩,⟨(R u119 Z2658 119),(R Z6456 u28 28),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3864⟩,⟨⟨(R u65 Z849 65),Z5251,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2018 71),Z5685,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z6839 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4788 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u75 Z1381 75),(R (R Z5365 u26 26) u90 90),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2283,Z5868,Z2283,Z2283⟩,⟨Z3441,(R Z7544 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u75 Z531 75),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u65 Z1704 65),Z5468,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z6284,Z2463,Z2463⟩,⟨Z3710,(R Z7849 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u78 Z703 78),(R Z5182 u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1846,Z5596,Z1846,Z1846⟩,⟨(R Z2745 u55 55),(R Z6548 u28 28),(R Z2745 u55 55),(R Z2745 u55 55)⟩,Z3886⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5271,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z5710,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6874 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4560,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z5312,Z1032,Z1032⟩,⟨Z2185,Z5742,Z2185,Z2185⟩,⟨(R u126 Z3206 126),(R Z7128 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4828,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1472 u30 30),(R (R Z5397 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2346,(R Z6010 u104 104),Z2346,Z2346⟩,⟨Z3525,(R Z7676 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u75 Z580 75),(R Z5101 u84 84),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1752,(R Z5515 u93 93),Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z6356,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩,⟨⟨Z764,(R Z5208 u93 93),Z764,Z764⟩,⟨(R Z1921 u117 117),Z5632,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),Z6620,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4660 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1113 88),(R (R (R Z5330 u26 26) u90 90) u93 93),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u107 Z2236 107),(R Z5775 u117 117),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3328,(R Z7413 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4857,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1598,(R Z5423 u93 93),Z1598,Z1598⟩,⟨(R u126 Z2391 126),(R Z6064 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3615,(R (R Z7757 u28 28) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z618,(R Z5130 u84 84),Z618,Z618⟩,⟨Z1788,(R Z5536 u93 93),Z1788,Z1788⟩,⟨(R (R Z2608 u116 116) u118 118),Z6404,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3808⟩,⟨⟨(R u78 Z800 78),Z5235,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5661,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2963 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z4764 u84 84) u117 117),Z166,Z166⟩,⟨(R u121 Z1277 121),(R (R Z5350 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2271 107),Z5837,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3384,Z7506,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z467 78),(R Z5058 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u88 Z1649 88),Z5453,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u107 Z2440 107),Z6236,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3663,Z7791,Z3663,Z3663⟩⟩,⟨⟨(R u78 Z687 78),(R Z5156 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1827,(R Z5570 u93 93),Z1827,Z1827⟩,⟨Z2669,Z6472,Z2669,Z2669⟩,Z3874⟩,⟨⟨(R u65 Z856 65),Z5256,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5692,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u121 Z3046 121),(R Z6844 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4793 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1426,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1426,Z1426⟩,⟨Z2288,Z5960,Z2288,Z2288⟩,⟨Z3447,(R Z7589 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1723,Z5482,Z1723,Z1723⟩,⟨Z2472,Z6300,Z2472,Z2472⟩,Z3725⟩,⟨⟨(R u7 Z713 7),(R (R Z5188 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5601,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u62 Z2789 62),(R Z6556 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4047⟩,⟨⟨Z938,Z5276,Z938,Z938⟩,⟨(R u121 Z2126 121),Z5715,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6920,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4452⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32647 ok32647)
