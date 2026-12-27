import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10200875032) (lf 57349) (lf 57349)) (node (lf 15772115115) (lf 14362001460) (lf 15772115115) (lf 15772115115)) (node (lf 14430150867) (lf 9150639028225121796196) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 108862657576996) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 8412490002516081475612) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 112162400469046) (lf 1532083) (lf 1532083)) (node (lf 122610245099727) (lf 891813890416492552) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 8191210149419573297200) (lf 3178785) (lf 3178785))) (node (node (lf 828750302635278472) (lf 8456142888) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015844192414) (lf 117661971955796) (lf 105015844192414) (lf 105015844192414)) (node (lf 8781695141208057757862) (lf 7674566191972782178324) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473749) (lf 122059750096976) (lf 3473749) (lf 3473749))) (node (node (lf 123705863938201) (lf 7527109346167288709164) (lf 123705863938201) (lf 123705863938201)) (node (lf 1495239061920104460) (lf 1053952272424058952) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574799) (lf 7010555466210603302938) (lf 69826572574799) (lf 69826572574799)) (lf 3473791))) (node (node (node (lf 581639) (lf 7527109335172172431384) (lf 581639) (lf 581639)) (node (lf 96768634470564) (lf 963882476215304244) (lf 96768634470564) (lf 96768634470564)) (node (lf 12618104422856248672278) (lf 828743704423596040) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712016057) (lf 855785095410728998) (lf 16712016057) (lf 16712016057))) (node (node (lf 1812127763) (lf 7379535384781250838556) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 1026920779055136822) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206689) (lf 8191291192222633558024) (lf 15101206689) (lf 15101206689)) (node (lf 3195179) (lf 1044939579503476798) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 15435874344) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 14362329174) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 936849887495585812) (lf 62129454227529) (lf 62129454227529)) (lf 3473761)) (node (node (lf 1859755) (lf 128654404042796) (lf 1859755) (lf 1859755)) (node (lf 6375989319) (lf 1080976069211586636) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796782) (lf 6494001599448057430048) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 13690830855))) (node (node (node (lf 352267) (lf 900803496814116888) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 1053959967663112244) (lf 11879702695) (lf 11879702695)) (node (lf 52232909905995) (lf 828750301493461000) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 8560226090190170095654) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279848181766) (lf 9150485866255372320796) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16644513974) (lf 12483280954) (lf 16644513974) (lf 16644513974)) (node (lf 195719848542244) (lf 84671790792716) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408183) (lf 14899675230) (lf 3408183) (lf 3408183))) (node (node (lf 87971467526284) (lf 117656200593448) (lf 87971467526284) (lf 87971467526284)) (node (lf 57729259986953) (lf 131956697071716) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 87970996813846) (lf 132506789388489) (lf 132506789388489)) (lf 3391851)) (node (node (lf 12282355879) (lf 8265105209906579554348) (lf 12282355879) (lf 12282355879)) (node (lf 53331750395977) (lf 8855446079352376918102) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074417) (lf 7674737335355692335136) (lf 132507192074417) (lf 132507192074417)) (lf 918844280247222283))) (node (node (node (lf 81605370723245044590002182) (lf 1008889887871205400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494582086001678942224) (lf 1117018059967332404) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1826911) (lf 828753600028393480) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 104465013653546) (lf 3211535) (lf 3211535))) (node (node (lf 1261025489527685140) (lf 1008900880973791272) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 483373) (lf 125357748158536) (lf 483373) (lf 483373)) (node (lf 131407277777123) (lf 855785093665898508) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342663) (lf 130854635290686) (lf 3342663) (lf 3342663))) (node (node (lf 10671579287) (lf 11543150636) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 8043744296414825070664) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 111060741341206) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506547)) (node (node (lf 10920940888539839889416) (lf 1116987274044571692) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 132505178579089) (lf 9150639022727563657306) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 8191102056431446442020) (lf 2023651) (lf 2023651)) (lf 119855223881739)))) (node (node (node (node (lf 155659) (lf 774702702281457688) (lf 155659) (lf 155659)) (node (lf 3288703019) (lf 15435874356) (lf 3288703019) (lf 3288703019)) (node (lf 1744981) (lf 1117018060370149476) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 122056797306916) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 900805692213329948) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 1008928926708973726) (lf 999900281473581064) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227941) (lf 114361021104176) (lf 3227941) (lf 3227941))) (node (node (lf 85231410240267290920763402) (lf 1035927976698888232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 126458065109076) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 828752501322055700) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 8781650092559614853200) (lf 3424599) (lf 3424599))) (node (node (lf 1008894837821505688) (lf 8412553061706957799468) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 114912724082829) (lf 8412670172889455689804) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324271) (lf 12349292570) (lf 69826438324271) (lf 69826438324271)) (lf 327687))) (node (node (node (lf 79791760533807327459983364) (lf 117657945423896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 112158642372660) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 6272568599774962565128) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640382) (lf 1071957877524906022) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 46731190542357) (lf 112160655638556) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 1116992771602710582) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181475939) (lf 130851011411976) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 13289062470) (lf 3326251) (lf 3326251))) (node (node (lf 18143888187405) (lf 1032232) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 128657491050586) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139051561) (lf 104463537258516) (lf 57731139051561) (lf 57731139051561)) (lf 3375461)) (node (node (lf 55528357437477) (lf 7896107278036934131756) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448519) (lf 9150548947436481200212) (lf 14027448519) (lf 14027448519)) (node (lf 1076488969238724782) (lf 7674638256163890004000) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 14362001419))) (node (node (node (lf 81000833945388945089052676) (lf 918817895323631640) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 1008926169741606964) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224209946) (lf 87970057289736) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 130853024677926) (lf 3383707) (lf 3383707))) (node (node (lf 118209782161559) (lf 8634031075386093895708) (lf 118209782161559) (lf 118209782161559)) (node (lf 16644513944) (lf 954865384040333370) (lf 16644513944) (lf 16644513944)) (node (lf 15638241445) (lf 7674566187574735667212) (lf 15638241445) (lf 15638241445)) (node (lf 3178813) (lf 1071978769453793374) (lf 3178813) (lf 3178813))) (node (node (lf 4228128799) (lf 1117018059967332392) (lf 4228128799) (lf 4228128799)) (node (lf 1477237857751474184) (lf 131956831289446) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 1117024664621465828) (lf 91269531746326) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3285391)) (node (node (lf 126456052433063) (lf 9150566939844758159404) (lf 126456052433063) (lf 126456052433063)) (node (lf 62127843418129) (lf 1026938371241181270) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175145169) (lf 114359947362336) (lf 16175145169) (lf 16175145169)) (lf 981896874993221643))) (node (node (node (lf 1433759) (lf 774704900767809564) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 1117019159478976564) (lf 97318457409680) (lf 97318457409680)) (node (lf 69825498701911) (lf 91268592222216) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 8191291210914331230250) (lf 3326223) (lf 3326223))) (node (node (lf 84122774184073) (lf 1116987273641295912) (lf 84122774184073) (lf 84122774184073)) (node (lf 368669) (lf 136352864600136) (lf 368669) (lf 368669)) (node (lf 131407277777063) (lf 108861046964236) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490121) (lf 8191291226307494019142) (lf 3490121) (lf 3490121))) (node (node (lf 14966579351) (lf 963864884029063212) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 981894678385999944) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139978) (lf 122055857782806) (lf 130857656139978) (lf 130857656139978)) (lf 3424633)) (node (node (lf 10994736874783114616842) (lf 1053942375476805684) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8855446076609906966728) (lf 8855473106447699329120) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859763) (lf 93469494558756) (lf 1859763) (lf 1859763)) (lf 1053967664244621323)))) (node (node (node (node (lf 872488965) (lf 10200973336) (lf 872488965) (lf 872488965)) (node (lf 3288703013) (lf 1032244) (lf 3288703013) (lf 3288703013)) (node (lf 22817710100) (lf 1080990362862747750) (lf 22817710100) (lf 22817710100)) (node (lf 1117028512710705334) (lf 8781695104366632828964) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 11879456905) (lf 1035913683047710748) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 131953610063926) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 8560145008904202862600) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 127555160834096) (lf 3227943) (lf 3227943))) (node (node (lf 120407194837147) (lf 102263037575208) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369674957) (lf 14228111444) (lf 15369674957) (lf 15369674957)) (node (lf 57731273498665) (lf 8560036929110215540756) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440987) (lf 130857453863016) (lf 3440987) (lf 3440987))) (node (node (lf 1368229) (lf 109962706092076) (lf 1368229) (lf 1368229)) (node (lf 1695823) (lf 8855401037858544992332) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 8560181047596826542106) (lf 132507192090855) (lf 132507192090855)) (lf 425991))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449485359) (lf 1035944469373550644) (lf 7449485359) (lf 7449485359)) (node (lf 135804116066455) (lf 5903651732698609958920) (lf 135804116066455) (lf 135804116066455)) (node (lf 2040033) (lf 8560145025396877279270) (lf 2040033) (lf 2040033))) (node (node (lf 10470228117) (lf 123155772080156) (lf 10470228117) (lf 10470228117)) (node (lf 7010591510958326464662) (lf 117660227125306) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876195) (lf 828743704692031500) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 936859785516154954) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397525) (lf 1035937872303685672) (lf 88521223397525) (lf 88521223397525)) (node (lf 127008023109831) (lf 125359358771296) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500509225) (lf 127553281785876) (lf 66527500509225) (lf 66527500509225)) (lf 3506533)) (node (node (lf 15369347237) (lf 9150485875051465343020) (lf 15369347237) (lf 15369347237)) (node (lf 14966972619) (lf 8634103163766457532500) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 8781442900588476366880) (lf 62129856716849) (lf 62129856716849)) (lf 15301640199))) (node (node (node (lf 112710479126669) (lf 9150539907251877609496) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 1117012562409111604) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 6493992579054663139336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 828759099868315690) (lf 3260681) (lf 3260681))) (node (node (lf 117659959230615) (lf 8265105201110486532124) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015911276715) (lf 8855446063959214129210) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029942616135) (lf 91268860657676) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 8781541996272953114686) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 1117019159478976552) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035271) (lf 136355146301546) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621449416) (lf 8191147084731138834454) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3408241)) (node (node (lf 26940786663433) (lf 9150593961442522431532) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901350691461298454544) (lf 9150639020528540401750) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367650955440) (lf 122056528871456) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1080980466318344203))) (node (node (node (lf 1187857) (lf 1026906483658653724) (lf 1187857) (lf 1187857)) (node (lf 131953275011216) (lf 128651317035060) (lf 131953275011216) (lf 131953275011216)) (node (lf 69825364451407) (lf 93467615510536) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 891813893100847152) (lf 3293463) (lf 3293463))) (node (node (lf 88520954912905) (lf 116553870114856) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216672815) (lf 119860458373196) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143526567) (lf 7674521155976508391444) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391821) (lf 127556637229126) (lf 3391821) (lf 3391821))) (node (node (lf 53328528744465) (lf 1080958476085526572) (lf 53328528744465) (lf 53328528744465)) (node (lf 129207314800843) (lf 8855464086054305038408) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071985919098699946) (lf 6272613645666841002010) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539321)) (node (node (lf 102816082665643) (lf 900822184887795764) (lf 102816082665643) (lf 102816082665643)) (node (lf 8855446076609906933904) (lf 9150666047623862812768) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523817079) (lf 96768029491236) (lf 8523817079) (lf 8523817079)) (lf 6346382606463792283672)))) (node (node (node (node (lf 2483134469) (lf 1116976278525083672) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 1080973869248479284) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470487) (lf 1117024657439916144) (lf 52232641470487) (lf 52232641470487)) (node (lf 25233924214) (lf 7674638259462424887334) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027202705) (lf 85770363109404) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 8855355989767643299894) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556703776) (lf 8560181037701221892104) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408169) (lf 909831590682116158) (lf 3408169) (lf 3408169))) (node (node (lf 119857371906203) (lf 14362001448) (lf 119857371906203) (lf 119857371906203)) (node (lf 15302557900) (lf 126458199326806) (lf 15302557900) (lf 15302557900)) (node (lf 66527500755017) (lf 8191147083631627206676) (lf 66527500755017) (lf 66527500755017)) (lf 3318163)) (node (node (lf 1400999) (lf 119858310889516) (lf 1400999) (lf 1400999)) (node (lf 7449747535) (lf 9150593979034708475980) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058031) (lf 130852219371546) (lf 132507192058031) (lf 132507192058031)) (lf 12214255627))) (node (node (node (lf 13423018121) (lf 10201579544) (lf 13423018121) (lf 13423018121)) (node (lf 4228243495) (lf 116556688949300) (lf 4228243495) (lf 4228243495)) (node (lf 1108003719927611542) (lf 8559982879317617229832) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 8191246172719034187814) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 126456320278586) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 82472767504396) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 13960151120) (lf 3473717) (lf 3473717))) (node (node (lf 720662262378037388) (lf 1008918473160097832) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 126458200178887) (lf 136354475212896) (lf 126458200178887) (lf 126458200178887)) (node (lf 136905372803303) (lf 8191048005539336503318) (lf 136905372803303) (lf 136905372803303)) (lf 3424615)) (node (node (lf 56628540203047) (lf 8855392013067104190508) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040845519) (lf 8412697199984778100822) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792661942320) (lf 1071957877122252832) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 15704342539))) (node (node (node (lf 112160656195725) (lf 8855401009271242670104) (lf 112160656195725) (lf 112160656195725)) (node (lf 62125695672361) (lf 1080987063388209204) (lf 62125695672361) (lf 62125695672361)) (node (lf 122060489244826) (lf 8191093033839028895752) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244301) (lf 891813892698193962) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 8855473069064303984668) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155454618) (lf 116561655005256) (lf 104466155454618) (lf 104466155454618)) (node (lf 108203214782563847118798918) (lf 7674611223571009454092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 8560226103384309628990) (lf 3211591) (lf 3211591))) (node (node (lf 10805829787) (lf 128651317035048) (lf 10805829787) (lf 10805829787)) (node (lf 14027399305) (lf 16644030584) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 1044936278686892054) (lf 61030076604459) (lf 61030076604459)) (lf 3506545)) (node (node (lf 57727649128485) (lf 9150620983040286703660) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178595529) (lf 8412724223781565628506) (lf 132505178595529) (lf 132505178595529)) (node (lf 811091) (lf 6494001601647080685604) (lf 811091) (lf 811091)) (lf 117656200593419))) (node (node (node (lf 5435957261) (lf 774704901304713244) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195727) (lf 96766150443016) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 1071957878195994672) (lf 3162395) (lf 3162395))) (node (node (lf 6789122479188201341064) (lf 126450682724392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911309487) (lf 128656551526476) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143297191) (lf 7674539170375017906196) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 8191291228506517274698) (lf 3342673) (lf 3342673))) (node (node (lf 10625756950164750401552) (lf 100067101294636) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 128657491853515) (lf 9150620998433449492552) (lf 128657491853515) (lf 128657491853515)) (node (lf 62129856929871) (lf 87971265249306) (lf 62129856929871) (lf 62129856929871)) (lf 3359103)) (node (node (lf 129205167038635) (lf 1053944574500094004) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107603027) (lf 8855473108646722584676) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 999900283352629284) (lf 8523800679) (lf 8523800679)) (lf 8633778871607937433624))))) (node (node (node (node (node (lf 90117) (lf 900803493189976088) (lf 90117) (lf 90117)) (node (lf 1053944579064430763) (lf 14630469684) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14698586323) (lf 1053967665586847844) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 114360215797796) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 8486276978811053899804) (lf 5436088337) (lf 5436088337)) (node (lf 3557187621) (lf 116560447045686) (lf 3557187621) (lf 3557187621)) (node (lf 122610245099679) (lf 909828288926007304) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211553) (lf 8560145030894435418160) (lf 3211553) (lf 3211553))) (node (node (lf 828750302635262088) (lf 12214255656) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015844126878) (lf 119860995244116) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076843046387410583718) (lf 87970862596116) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490133) (lf 127557308317776) (lf 3490133) (lf 3490133))) (node (node (lf 123705863938193) (lf 7822257251347178405932) (lf 123705863938193) (lf 123705863938193)) (node (lf 182524098199564) (lf 9150666034429723279432) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826572574767) (lf 96767358402586) (lf 69826572574767) (lf 69826572574767)) (lf 3506559))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (node (lf 96768634470540) (lf 1008918473160097844) (lf 96768634470540) (lf 96768634470540)) (node (lf 12618104419007622332438) (lf 7674512142180183867400) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905708339384) (lf 891813892429758502) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 3422773267) (lf 8633913981795782049820) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669463) (lf 1035927978309894198) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709957996704) (lf 8560226073697495678984) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244331) (lf 1071961177267748926) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 15704342568) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 123159932829786) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 12349243412) (lf 62129454227497) (lf 62129454227497)) (lf 3490145)) (node (node (lf 1017911383730471076) (lf 131952938975276) (lf 1017911383730471076) (lf 1017911383730471076)) (node (lf 7449731143) (lf 1117004866230616140) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 91270202834976) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 13690830859))) (node (node (node (lf 614411) (lf 7896125281440327368728) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 1080981565829988404) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 7305631303900850290696) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 8781587019075087368230) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279781031942) (lf 8265060165114212745244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136351858475160) (lf 9150485882748046737466) (lf 136351858475160) (lf 136351858475160)) (node (lf 195720049893412) (lf 6125039685380314759180) (lf 195720049893412) (lf 195720049893412)) (node (lf 3424567) (lf 15570763880) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 1053965465221333032) (lf 1302559) (lf 1302559)) (node (lf 57729796874249) (lf 136354743648356) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 8560009908611962896406) (lf 136904835899593) (lf 136904835899593)) (lf 3441003)) (node (node (lf 15503581351) (lf 963864886713696300) (lf 15503581351) (lf 15503581351)) (node (lf 62127843418185) (lf 9150593984532266614870) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194321) (lf 108862389141536) (lf 16175194321) (lf 16175194321)) (lf 1008916274136809483))) (node (node (node (lf 1302673) (lf 8855464059666025971736) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795126800) (lf 125352782102580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332690034775) (lf 7010510420318724866056) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 111062083518506) (lf 3244303) (lf 3244303))) (node (node (lf 1261021641035644936) (lf 1026915279751708712) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 483357) (lf 126457259802696) (lf 483357) (lf 483357)) (node (lf 128108608643271) (lf 891813890684928012) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408201) (lf 8781695118660283990078) (lf 3408201) (lf 3408201))) (node (node (lf 12819095707) (lf 900814488306352172) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 963880279876485192) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164155175485482) (lf 114359276273686) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3252619)) (node (node (lf 10920940892388331929608) (lf 12214255668) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 132506252353737) (lf 1117012562812010586) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 8560036937906308562980) (lf 2023635) (lf 2023635)) (lf 1053965465221333003)))) (node (node (node (node (lf 548875) (lf 6862963498122637312024) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 15704342580) (lf 26941055131661) (lf 26941055131661)) (node (lf 22817710162) (lf 9150639029324633423974) (lf 22817710162) (lf 22817710162)) (node (lf 16577781975) (lf 127554355527716) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456909) (lf 954848888547082268) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 125356540198966) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708908190) (lf 1044936277747367944) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309861) (lf 8191291214212866113584) (lf 3309861) (lf 3309861))) (node (node (lf 85232590831888008332066826) (lf 12482723880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295867593) (lf 128657088397396) (lf 14295867593) (lf 14295867593)) (node (lf 62129454243941) (lf 90169885884436) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490135) (lf 8781695128555888640080) (lf 3490135) (lf 3490135))) (node (node (lf 1008894837821505680) (lf 8486340038001930223660) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758980237) (lf 9150539935839179931724) (lf 13758980237) (lf 13758980237)) (node (lf 69826438291535) (lf 1044936278955327514) (lf 69826438291535) (lf 69826438291535)) (lf 327691))) (node (node (node (lf 79791760605864921497911300) (lf 119856968712216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 963886874261880884) (lf 3288719403) (lf 3288719403)) (node (lf 135804653068487) (lf 7674521149379438624776) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563509310) (lf 7305766428382346068006) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46732801155093) (lf 116558702215196) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 109963645616186) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 8560289124092278980616) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 999907981276201030) (lf 3178801) (lf 3178801))) (node (node (lf 2214830101) (lf 954873077803057192) (lf 2214830101) (lf 2214830101)) (node (lf 118211393167559) (lf 131956025983066) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 111060607123476) (lf 66528037642313) (lf 66528037642313)) (lf 3391845)) (node (node (lf 55528894308389) (lf 8265042159511796252716) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966989007) (lf 8265123246295321624660) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 96767761055776) (lf 1974385) (lf 1974385)) (lf 14630469639))) (node (node (node (lf 81000834017446539126980612) (lf 8486457120597125791768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1026940568519524404) (lf 16040452267) (lf 16040452267)) (node (lf 1558295504352788506) (lf 8191075019440519381000) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 8560289140584953397286) (lf 3178761) (lf 3178761))) (node (node (lf 118209782210711) (lf 8855392004271011168284) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 8412679170193105797178) (lf 1531963) (lf 1531963)) (node (lf 127558718603428) (lf 87970325725196) (lf 127558718603428) (lf 127558718603428)) (node (lf 3309885) (lf 1071984267011932264) (lf 3309885) (lf 3309885))) (node (node (lf 6375612447) (lf 125352782102568) (lf 6375612447) (lf 6375612447)) (node (lf 14027399367) (lf 136354877866086) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461640) (lf 828755799991205910) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309935)) (node (node (lf 26940786663461) (lf 981879285223211052) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192777) (lf 9150621006130030886998) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145137) (lf 8191291205416773091360) (lf 16175145137) (lf 16175145137)) (lf 1008918473160097803))) (node (node (node (lf 1695903) (lf 85765396955164) (lf 1695903) (lf 1695903)) (node (lf 131953275027628) (lf 126452293746740) (lf 131953275027628) (lf 131953275027628)) (node (lf 53332690001951) (lf 8191102041038283653128) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162391) (lf 127554758180906) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462613) (lf 94566456066088) (lf 101715094462613) (lf 101715094462613)) (node (lf 1423169371576303644) (lf 13422805064) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 135805324288199) (lf 127552744914956) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 8560226107782356140102) (lf 3195211) (lf 3195211))) (node (node (lf 14966841503) (lf 1026915279751774252) (lf 14966841503) (lf 14966841503)) (node (lf 120410416455883) (lf 9150593976835685220424) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139946) (lf 127553416003606) (lf 130857656139946) (lf 130857656139946)) (lf 3449251)) (node (node (lf 10994736881380184383498) (lf 1116992771199516724) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8265082710607389065360) (lf 9150621011627589025888) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 828759099465662500) (lf 1728691) (lf 1728691)) (lf 1080992560946429963)))) (node (node (node (node (lf 1409359877) (lf 1035911484024455192) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 918844280247222324) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916693) (lf 1117019159881777254) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 828759099599880230) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 1053928081825628188) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 136351656640566) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332689952801) (lf 7453376393276635529224) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 130853695766576) (lf 3260711) (lf 3260711))) (node (node (lf 120409073885339) (lf 13422362664) (lf 120409073885339) (lf 120409073885339)) (node (lf 14228750536) (lf 119861129461846) (lf 14228750536) (lf 14228750536)) (node (lf 66528037642343) (lf 93468420816916) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473755) (lf 8781695136252470034526) (lf 3473755) (lf 3473755))) (node (node (lf 1400997) (lf 112161729380396) (lf 1400997) (lf 1400997)) (node (lf 5436465227) (lf 9150548943038434689100) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090831) (lf 114359544709146) (lf 132507192090831) (lf 132507192090831)) (lf 425995))) (node (node (node (lf 10201727113) (lf 128653061865496) (lf 10201727113) (lf 10201727113)) (node (lf 3154468903) (lf 1053958868151468084) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951430) (lf 828747002958528520) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1974497) (lf 8781505954281794551846) (lf 1974497) (lf 1974497))) (node (node (lf 14228324501) (lf 125354795368476) (lf 14228324501) (lf 14228324501)) (node (lf 9076653869361651925158) (lf 119859250413626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772475619) (lf 81373255860236) (lf 15772475619) (lf 15772475619)) (node (lf 3309875) (lf 13557497930) (lf 3309875) (lf 3309875))) (node (node (lf 88521223397517) (lf 1080973869248479272) (lf 88521223397517) (lf 88521223397517)) (node (lf 117661570236615) (lf 126458870415456) (lf 117661570236615) (lf 117661570236615)) (node (lf 132506789404901) (lf 130851816718356) (lf 132506789404901) (lf 132506789404901)) (lf 3539301)) (node (node (lf 15302230181) (lf 900814491930394668) (lf 15302230181) (lf 15302230181)) (node (lf 16040714443) (lf 1026937271729553492) (lf 16040714443) (lf 16040714443)) (node (lf 62129454063665) (lf 855785095008075808) (lf 62129454063665) (lf 62129454063665)) (lf 15301640203))) (node (node (node (lf 112711552868493) (lf 954846692342661144) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 119855223881780) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 828752500516749320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 7010555475006696325162) (lf 3293449) (lf 3293449))) (node (node (lf 963870386419859607) (lf 8265123215508996046876) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015911276699) (lf 1026922978078392378) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029942616103) (lf 7010528436916257636364) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 111063425695806) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 126452293746728) (lf 4228112407) (lf 4228112407)) (node (lf 114912455614601) (lf 15704506474) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 855785094336987158) (lf 1925227) (lf 1925227)) (lf 3441009)) (node (node (lf 57727649128487) (lf 1008900882987483180) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573325) (lf 1053959969005453398) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 127554087092256) (lf 974947) (lf 974947)) (lf 116556688949259))) (node (node (node (lf 1140957193) (lf 1035913683047612444) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1117024657037197364) (lf 1466419) (lf 1466419)) (node (lf 69825364451359) (lf 828759097586614280) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424537) (lf 12349472816) (lf 3424537) (lf 3424537))) (node (node (lf 101715631349909) (lf 119852807651368) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216672799) (lf 123158993305676) (lf 69823216672799) (lf 69823216672799)) (node (lf 127008828350631) (lf 82473304375316) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457357) (lf 130855172161606) (lf 3457357) (lf 3457357))) (node (node (lf 10625473221738958618640) (lf 1116987273641361452) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119860593524939) (lf 9150611991234194735176) (lf 119860593524939) (lf 119860593524939)) (node (lf 1957999) (lf 828750302701420570) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 129204361732267) (lf 954865381221548084) (lf 129204361732267) (lf 129204361732267)) (node (lf 8855446076609772716176) (lf 1080987064327864416) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121147495) (lf 8560081973902582349860) (lf 8121147495) (lf 8121147495)) (lf 85772107743256)))) (node (node (node (node (lf 73735) (lf 83571339853848) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 1117002666804314164) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834326425623) (lf 6272523563778688778248) (lf 47834326425623) (lf 47834326425623)) (node (lf 25233924200) (lf 96768163708966) (lf 25233924200) (lf 25233924200))) (node (node (lf 7674638256168252833928) (lf 100066027552796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091735) (lf 8265105215404137693238) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321425) (lf 7674755336560062316552) (lf 15101321425) (lf 15101321425)) (node (lf 3457321) (lf 936853188446388286) (lf 3457321) (lf 3457321))) (node (node (lf 119859250954395) (lf 14630469672) (lf 119859250954395) (lf 119859250954395)) (node (lf 125358554317000) (lf 128657222615126) (lf 125358554317000) (lf 125358554317000)) (node (lf 66527500754985) (lf 8560081965106489327636) (lf 66527500754985) (lf 66527500754985)) (lf 3375457)) (node (node (lf 1466535) (lf 123156845821996) (lf 1466535) (lf 1466535)) (node (lf 5302214727) (lf 1008918475173527628) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 6125057710773940551712) (lf 131407411994831) (lf 131407411994831)) (lf 12482723851))) (node (node (node (lf 109961364504713) (lf 8486403077401597247512) (lf 109961364504713) (lf 109961364504713)) (node (lf 7449468967) (lf 981902372551442484) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553853078) (lf 6051252706886319079432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3252619) (lf 8560181054193896308774) (lf 3252619) (lf 3252619))) (node (node (lf 47832447000599) (lf 136349911810076) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 128655343566906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 195720049893474) (lf 6272586616372495335436) (lf 195720049893474) (lf 195720049893474)) (node (lf 3506485) (lf 999913478834339920) (lf 3506485) (lf 3506485))) (node (node (lf 87971467575444) (lf 1035944469373550632) (lf 87971467575444) (lf 87971467575444)) (node (lf 1646665) (lf 15033417824) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 6493974572352735019030) (lf 132506789404873) (lf 132506789404873)) (lf 3457383)) (node (node (lf 10846928735012546469894) (lf 9150539918246993887276) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8781650092566125297862) (lf 9150566962934502342742) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792259289136) (lf 7674701306558673305632) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 16107044875))) (node (node (node (lf 112161729937549) (lf 963853891597418520) (lf 112161729937549) (lf 112161729937549)) (node (lf 62125695672337) (lf 1117015860944044084) (lf 62125695672337) (lf 62125695672337)) (node (lf 122060489179290) (lf 8560027915313891016712) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260685) (lf 12349423658) (lf 3260685) (lf 3260685))) (node (node (lf 13745439023113) (lf 11543085096) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155389082) (lf 117661166649416) (lf 104466155389082) (lf 104466155389082)) (node (lf 108203214782563847118798886) (lf 93467883945996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 8781587032269226901566) (lf 3227975) (lf 3227975))) (node (node (lf 10805829783) (lf 1117024657037197352) (lf 10805829783) (lf 10805829783)) (node (lf 15638012041) (lf 9150503904843137646664) (lf 15638012041) (lf 15638012041)) (node (lf 1630363545429098570) (lf 7305766419586253045782) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359091)) (node (node (lf 57727112224777) (lf 1035922480751755308) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085556937) (lf 9150593986731289870426) (lf 123709085556937) (lf 123709085556937)) (node (lf 811059) (lf 828753601907441700) (lf 811059) (lf 811059)) (lf 1008926169741606923))) (node (node (node (lf 2214731785) (lf 94568469331996) (lf 2214731785) (lf 2214731785)) (node (lf 11289668611578937106450) (lf 8855274924974350483510) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 123710025195679) (lf 8191147077034557440008) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 7453340386469849055280) (lf 3244315) (lf 3244315))) (node (node (lf 720660063086346376) (lf 128649974415400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911309471) (lf 131955086458956) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805189808295) (lf 84672327663636) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375445) (lf 122059347443786) (lf 3375445) (lf 3375445))) (node (node (lf 88521357631641) (lf 819749698637578284) (lf 88521357631641) (lf 88521357631641)) (node (lf 128657491869899) (lf 1035937873914544200) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129856929839) (lf 7674611231267590848538) (lf 62129856929839) (lf 62129856929839)) (lf 3383707)) (node (node (lf 12550791339) (lf 13422362676) (lf 12550791339) (lf 12550791339)) (node (lf 5704933443) (lf 9150621013826612281444) (lf 5704933443) (lf 5704933443)) (node (lf 8523800663) (lf 1044936279626416164) (lf 8523800663) (lf 8523800663)) (lf 8855139800492854706200))))) (node (node (node (node (node (lf 155653) (lf 954846689523728408) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 15033172020) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 9150666049822886068324) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 8560226089090658467876) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 774704906270769180) (lf 5436219409) (lf 5436219409)) (node (lf 3557072917) (lf 117659958689846) (lf 3557072917) (lf 3557072917)) (node (lf 1008928926708973774) (lf 936849886690279432) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244321) (lf 108863462883376) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 954863182198259752) (lf 1269787) (lf 1269787)) (node (lf 105015575691422) (lf 123159530176596) (lf 105015575691422) (lf 105015575691422)) (node (lf 9076870068535266164902) (lf 8560009907512451268628) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539285) (lf 130855843250256) (lf 3539285) (lf 3539285))) (node (node (lf 123705863905425) (lf 7896044227642150830124) (lf 123705863905425) (lf 123705863905425)) (node (lf 182524299550732) (lf 1080973870188331080) (lf 182524299550732) (lf 182524299550732)) (node (lf 69826438324327) (lf 891813891624452122) (lf 69826438324327) (lf 69826438324327)) (lf 10469212167))) (node (node (node (lf 40134926082057) (lf 112160387203096) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119165653132) (lf 1080976068271767604) (lf 95119165653132) (lf 95119165653132)) (node (lf 122609976631495) (lf 81372987424776) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438225983) (lf 12349390886) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 9150422815860589019164) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 1053942376819408950) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859683) (lf 122054918258696) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 909835988728627270) (lf 3260715) (lf 3260715))) (node (node (lf 2214830107) (lf 16107044904) (lf 2214830107) (lf 2214830107)) (node (lf 98531217785703672605851654) (lf 125358956118106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 999900282278887444) (lf 66527500738633) (lf 66527500738633)) (lf 3514795)) (node (node (lf 1351717) (lf 136350985551916) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 8043744303011894837332) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913600174) (lf 8560036935707285307424) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 14227767303))) (node (node (node (lf 1155085) (lf 8043699234030272217112) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1117010363385823284) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275530) (lf 7453205256490795139080) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 122056931524646) (lf 3514795) (lf 3514795))) (node (node (lf 100615985504407) (lf 8855355975473992138780) (lf 100615985504407) (lf 100615985504407)) (node (lf 136351858475160) (lf 900822188511789114) (lf 136351858475160) (lf 136351858475160)) (node (lf 15638241507) (lf 6272613637970259607564) (lf 15638241507) (lf 15638241507)) (node (lf 3473719) (lf 15973417070) (lf 3473719) (lf 3473719))) (node (node (lf 2214846491) (lf 1035953265466703912) (lf 2214846491) (lf 2214846491)) (node (lf 1477237857751474246) (lf 15301853284) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 136905372803273) (lf 90170020102166) (lf 136905372803273) (lf 136905372803273)) (lf 3457387)) (node (node (lf 15503646887) (lf 8265123224305089069100) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192781) (lf 1008923972731666518) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194289) (lf 8191246169420499304480) (lf 16175194289) (lf 16175194289)) (lf 1053952271081603083))) (node (node (node (lf 1433745) (lf 1035911485635477528) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 1053968763756265524) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701915) (lf 7305658325498614562824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 8191264189316566958122) (lf 3260687) (lf 3260687))) (node (node (lf 1261025489527668744) (lf 1035922479140667432) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 434221) (lf 128656283091016) (lf 434221) (lf 434221)) (node (lf 135805726957799) (lf 12349177868) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424585) (lf 8560199086184591867974) (lf 3424585) (lf 3424585))) (node (node (lf 14966579355) (lf 918828887084269612) (lf 14966579355) (lf 14966579355)) (node (lf 58829979639883) (lf 8265123239698251857992) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 8191291199919214952470) (lf 131407411962059) (lf 131407411962059)) (lf 3375481)) (node (node (lf 1400875) (lf 963870381587218484) (lf 1400875) (lf 1400875)) (node (lf 123709085524113) (lf 9150612004428334268512) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023603) (lf 8781397866791225835556) (lf 2023603) (lf 2023603)) (lf 1080987063388209163)))) (node (node (node (node (lf 548883) (lf 94568200896536) (lf 548883) (lf 548883)) (node (lf 3020251173) (lf 16107044916) (lf 3020251173) (lf 3020251173)) (node (lf 186922681647124) (lf 1053968765098475622) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577781943) (lf 130852890460196) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940557) (lf 963856087936040988) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 126456051843126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926440472734) (lf 1071957875511640072) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162407) (lf 8560226095687728234544) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 918836583665713192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369609417) (lf 131955623329876) (lf 15369609417) (lf 15369609417)) (node (lf 66527500755045) (lf 6494001592850987663380) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 127558247841886) (lf 3359067) (lf 3359067))) (node (node (lf 1008894837821472912) (lf 9150422824656682041388) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027432077) (lf 8265105227498765598796) (lf 14027432077) (lf 14027432077)) (node (lf 69826438291503) (lf 104463939911706) (lf 69826438291503) (lf 69826438291503)) (lf 11543085063))) (node (node (node (lf 79791760605869319544422404) (lf 123155503644696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719399) (lf 981901273039798324) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 82472499068936) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884026638398) (lf 7674701309857208188966) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 46732801187861) (lf 117658213859356) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 112162668904506) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504023779) (lf 8781650052977196253192) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 1044943977549987910) (lf 3211569) (lf 3211569))) (node (node (lf 2214830093) (lf 981894675969933352) (lf 2214830093) (lf 2214830093)) (node (lf 127007486189767) (lf 136354072559706) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642281) (lf 114359142055956) (lf 66528037642281) (lf 66528037642281)) (lf 3424613)) (node (node (lf 55528894341157) (lf 8486403088396713525292) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040730831) (lf 9150566961834990714964) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913489) (lf 8191147090228696973344) (lf 62129856913489) (lf 62129856913489)) (lf 14630469643))) (node (node (node (lf 81000834017453136398098442) (lf 8634031073187070640152) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 1053962166686400564) (lf 12819226791) (lf 12819226791)) (node (lf 12765570287405265141786) (lf 8560009900915381501960) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 8781650069469870669862) (lf 3211529) (lf 3211529))) (node (node (lf 100066162573463) (lf 9150539909450900865052) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228341803) (lf 8634058113476532584506) (lf 4228341803) (lf 4228341803)) (node (lf 1892455) (lf 7010501415318493364236) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 108864402407486) (lf 3162431) (lf 3162431))) (node (node (lf 2080595991) (lf 1053968763756265512) (lf 2080595991) (lf 2080595991)) (node (lf 15638012103) (lf 15436071014) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425608) (lf 93468555034646) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342703)) (node (node (lf 22542605918217) (lf 8412724198492798189612) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553901283135817486237712) (lf 1035945570495938646) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789224625) (lf 8560226086891635212320) (lf 132506789224625) (lf 132506789224625)) (lf 1053954470104891403))) (node (node (node (lf 1695919) (lf 10469310492) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328720) (lf 1080992560946430004) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 69825498701855) (lf 8560036922513145774088) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 8560289142783976652842) (lf 3227927) (lf 3227927))) (node (node (lf 101715631349911) (lf 426024) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564735) (lf 116561923440716) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 130851279847436) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293515) (lf 8781587036667273412678) (lf 3293515) (lf 3293515))) (node (node (lf 1318945) (lf 1035922479140732972) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 1008916276150272072) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857655943338) (lf 130851950936086) (lf 130857655943338) (lf 130857655943338)) (lf 3473785)) (node (node (lf 10994736881380318601226) (lf 100064014286900) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8855378520966094717072) (lf 1035951068054077536) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 135255098540210) (lf 7010555471708161441828) (lf 135255098540210) (lf 135255098540210)) (lf 128651317035019)))) (node (node (node (node (lf 2483101701) (lf 1053925882802372632) (lf 2483101701) (lf 2483101701)) (node (lf 3288702989) (lf 981894675969933364) (lf 3288702989) (lf 3288702989)) (node (lf 14295908500) (lf 9150666053121420951658) (lf 14295908500) (lf 14295908500)) (node (lf 206716307161192) (lf 7010555472807673069606) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879587985) (lf 1080949679992504348) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 12214845494) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556818512) (lf 108860778528776) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 8560289146082511536176) (lf 3309863) (lf 3309863))) (node (node (lf 120409073901723) (lf 13690830888) (lf 120409073901723) (lf 120409073901723)) (node (lf 15302492360) (lf 123159664394326) (lf 15302492360) (lf 15302492360)) (node (lf 62129454243913) (lf 828759098391920660) (lf 62129454243913) (lf 62129454243913)) (lf 3490139)) (node (node (lf 1466533) (lf 116559775957036) (lf 1466533) (lf 1466533)) (node (lf 5436465223) (lf 963882478899740748) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090799) (lf 8191291202118238208026) (lf 132507192090799) (lf 132507192090799)) (lf 8456142859))) (node (node (node (lf 109961364504713) (lf 131951596797976) (lf 109961364504713) (lf 109961364504713)) (node (lf 4228243499) (lf 1080980466318344244) (lf 4228243499) (lf 4228243499)) (node (lf 999917328870719638) (lf 7305604282303086018568) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16644964576) (lf 7674737338654227218470) (lf 16644964576) (lf 16644964576))) (node (node (lf 14228357269) (lf 126454307012636) (lf 14228357269) (lf 14228357269)) (node (lf 9076653869361651925142) (lf 123157785346106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892579) (lf 6124994649384040972300) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 999910180299456586) (lf 3375413) (lf 3375413))) (node (node (lf 86322065875085) (lf 1117002666804314152) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457663258823) (lf 128657893703776) (lf 126457663258823) (lf 126457663258823)) (node (lf 136904835916005) (lf 8781650059574266019860) (lf 136904835916005) (lf 136904835916005)) (lf 3359079)) (node (node (lf 1368103) (lf 918828890439909420) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 9150666041026793046100) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662138960) (lf 12349341728) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 15435874315))) (node (node (node (lf 112711552966797) (lf 8043744270026546003992) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695688745) (lf 1026943867054456884) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410684874907) (lf 7674584199774221926408) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 96768432144426) (lf 3178765) (lf 3178765))) (node (node (lf 117659959279767) (lf 8855446047466539712540) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015911211163) (lf 1053944575842664506) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 7305676342096147333132) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 114361960628286) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 1080992560946429992) (lf 6375596055) (lf 6375596055)) (node (lf 128106595147913) (lf 136355548954736) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030076801099) (lf 12349259798) (lf 61030076801099) (lf 61030076801099)) (lf 3457393)) (node (node (lf 57727112241161) (lf 8855464070661142249516) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595533) (lf 1080981566769725526) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 130852622024736) (lf 974931) (lf 974931)) (lf 1008923970718318603))) (node (node (node (lf 2214731789) (lf 1053928081825529884) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 131949851967540) (lf 3691421747) (lf 3691421747)) (node (lf 105784551419033653416149022) (lf 7010555456314998652936) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490073) (lf 999900284157935664) (lf 3490073) (lf 3490073))) (node (node (lf 101715094446217) (lf 123151745187880) (lf 101715094446217) (lf 101715094446217)) (node (lf 11732412989545260630046) (lf 125358016593996) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135805726941383) (lf 8559964871516177481748) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 8560289158177139441734) (lf 3490125) (lf 3490125))) (node (node (lf 87046200935750735069642768) (lf 94566456131628) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128656686547147) (lf 8634112164368642523208) (lf 128656686547147) (lf 128656686547147)) (node (lf 62129856929895) (lf 7305631313796454940698) (lf 62129856929895) (lf 62129856929895)) (lf 3219847)) (node (node (lf 12550774955) (lf 1026922976333217844) (lf 12550774955) (lf 12550774955)) (node (lf 1728595) (lf 1117015861346893920) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 855785095276511268) (lf 8121147479) (lf 8121147479)) (lf 8264843990133075312664)))) (node (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 109959619084340) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 6124985639985762959368) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130793) (lf 8191147093527231856678) (lf 16712130793) (lf 16712130793))) (node (node (lf 1543675923) (lf 8486322014807327686684) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 9150548930943806783542) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025113761) (lf 8560199052099731406856) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522857) (lf 12752191550) (lf 3522857) (lf 3522857))) (node (node (lf 119859250970779) (lf 15033172008) (lf 119859250970779) (lf 119859250970779)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (node (lf 57731273269289) (lf 855785094202769428) (lf 57731273269289) (lf 57731273269289)) (lf 3408225)) (node (node (lf 1859751) (lf 125355869110316) (lf 1859751) (lf 1859751)) (node (lf 6375989323) (lf 1026932873683042380) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 90170691190816) (lf 131407411994799) (lf 131407411994799)) (lf 13422362631))) (node (node (node (lf 106507) (lf 8855337958876459368472) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1008923970718318644) (lf 7449600047) (lf 7449600047)) (node (lf 9076798001593970114710) (lf 6125039683181291503624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 114360350015526) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 10470015004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 131953878499386) (lf 136901614297241) (lf 136901614297241)) (node (lf 1603338648727339044) (lf 828747003226963980) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522869) (lf 1044949475108126800) (lf 3522869) (lf 3522869))) (node (node (lf 87971467575436) (lf 116556688949288) (lf 87971467575436) (lf 87971467575436)) (node (lf 57729796874311) (lf 126459138850916) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 828750302432985110) (lf 136904835915977) (lf 136904835915977)) (lf 3539303)) (node (node (lf 10847144907794660253702) (lf 954857687458938924) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1712209) (lf 8412724221582542372950) (lf 1712209) (lf 1712209)) (node (lf 16175194345) (lf 104464342564896) (lf 16175194345) (lf 16175194345)) (lf 16643981323))) (node (node (node (lf 112161730035853) (lf 8265123213309972791320) (lf 112161730035853) (lf 112161730035853)) (node (lf 62125695639569) (lf 123153758814260) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410617757850) (lf 8781388844198808289288) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293453) (lf 999900283755282474) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768329) (lf 900814488306286632) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816283967642) (lf 119860189937736) (lf 102816283967642) (lf 102816283967642)) (node (lf 108203214755541699262988326) (lf 7010555458514021908492) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260743) (lf 122058542137406) (lf 3260743) (lf 3260743))) (node (node (lf 12819112095) (lf 131949851967528) (lf 12819112095) (lf 12819112095)) (node (lf 128107132035209) (lf 8486457146985404858440) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630363545429098538) (lf 104463671476246) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3391859)) (node (node (lf 57727649128457) (lf 9150638997438796218412) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178579145) (lf 9150612001129799385178) (lf 132505178579145) (lf 132505178579145)) (node (lf 679987) (lf 7674593222366639472676) (lf 679987) (lf 679987)) (lf 1053962166686400523))) (node (node (node (lf 3288473609) (lf 7822194192156302082076) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 123710025162959) (lf 8560081958509419560968) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277083) (lf 7674701315354766327856) (lf 3277083) (lf 3277083))) (node (node (lf 828750302635278484) (lf 131948911951912) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 860289795624386718) (lf 136353133035596) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870068535266394310) (lf 6493974571253223391252) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391829) (lf 127556905664586) (lf 3391829) (lf 3391829))) (node (node (lf 123705863954589) (lf 102266124582956) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679437) (lf 8855491107652069310536) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 8191120065332397817882) (lf 69826572574823) (lf 69826572574823)) (lf 3408255)) (node (node (lf 15772016811) (lf 13690830900) (lf 15772016811) (lf 15772016811)) (node (lf 5704933395) (lf 1035953267077333092) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 1071957877390688292) (lf 8523800631) (lf 8523800631)) (lf 9150287705672744402968))))) (node (node (node (node (node (lf 548869) (lf 963853888912687128) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 15301640244) (lf 26941055131685) (lf 26941055131685)) (node (lf 119861130461395) (lf 1080989263351119972) (lf 119861130461395) (lf 119861130461395)) (node (lf 16712130775) (lf 8781587017975575740452) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 10469408796) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 119858981978166) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8265145767599913156766) (lf 12349145096) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277089) (lf 8560181059691454447664) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 1008906378532012072) (lf 50031738724379) (lf 50031738724379)) (node (lf 860289795624386718) (lf 125358553464916) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870067985174806694) (lf 8781370836397368541204) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 8560289163674697580624) (lf 3359063) (lf 3359063))) (node (node (lf 725166411895472272) (lf 8264979109117012951084) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14027432139) (lf 1117002667207360584) (lf 14027432139) (lf 14027432139)) (node (lf 69826438324303) (lf 936849887898239002) (lf 69826438324303) (lf 69826438324303)) (lf 10469212171))) (node (node (node (lf 79790579942186610048679940) (lf 116558433779736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96768634421388) (lf 1117004865827602484) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609976631447) (lf 8559955857719852957704) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884563640414) (lf 1044936279760633894) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 29139004497941) (lf 109961632350236) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 1080963974583681078) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913040483) (lf 127552476479496) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 936857586492899398) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 16643981352) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 126458467762266) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 1071957876316946452) (lf 66527500738601) (lf 66527500738601)) (lf 3539297)) (node (node (lf 29140078370853) (lf 11543756844) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448523) (lf 8265105231896812109908) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317645164718) (lf 7305703374689027883040) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 14227767307))) (node (node (node (lf 80999653353768227677749252) (lf 8855355973274968883224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 117656200593460) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275482) (lf 7674566185375712411656) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567))) (node (node (lf 118208171548823) (lf 8486457122796149047324) (lf 118208171548823) (lf 118208171548823)) (node (lf 136351858475160) (lf 8265096210403906191418) (lf 136351858475160) (lf 136351858475160)) (node (lf 15369789605) (lf 828750301761896460) (lf 15369789605) (lf 15369789605)) (node (lf 3522871) (lf 1044957171689521246) (lf 3522871) (lf 3522871))) (node (node (lf 2214846487) (lf 1080989262411497512) (lf 2214846487) (lf 2214846487)) (node (lf 1477237857281687560) (lf 128658296356966) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 9150666052579048063176) (lf 8191093041535610290198) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506539)) (node (node (lf 127005875364007) (lf 8634058105779951190060) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395921) (lf 8634103164865969160278) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507191877809) (lf 8560181050895361425440) (lf 132507191877809) (lf 132507191877809)) (lf 109959619084299))) (node (node (node (lf 1695889) (lf 1080947481909264408) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 1080990361923141684) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332690001999) (lf 7674593206973476683784) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293455) (lf 114360618450986) (lf 3293455) (lf 3293455))) (node (node (lf 88520954929301) (lf 1080958476085461032) (lf 88520954929301) (lf 88520954929301)) (node (lf 434205) (lf 131954818023496) (lf 434205) (lf 434205)) (node (lf 131407277777095) (lf 1044936278015803404) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457353) (lf 114362497499206) (lf 3457353) (lf 3457353))) (node (node (lf 12819095703) (lf 954857684640104492) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 9150566955237920948296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 8560226081394077073430) (lf 131407411765419) (lf 131407411765419)) (lf 3408249)) (node (node (lf 10994520702001000833034) (lf 1035927976698888244) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 132505178546321) (lf 1026943868799320160) (lf 132505178546321) (lf 132505178546321)) (node (lf 1859795) (lf 7010528450110397169700) (lf 1859795) (lf 1859795)) (lf 123153758814219)))) (node (node (node (node (lf 9518817189505810874372) (lf 7822194189957278826520) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 24741897609229) (lf 16643981364) (lf 24741897609229) (lf 24741897609229)) (node (lf 186922681647124) (lf 9150666050922397696102) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577650871) (lf 8560289139485441769508) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 1026906483658752028) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 128655075131446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1004422578034032798) (lf 104462731952136) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211559) (lf 122057602613296) (lf 3211559) (lf 3211559))) (node (node (lf 102815008792731) (lf 1053944574500093992) (lf 102815008792731) (lf 102815008792731)) (node (lf 15369674953) (lf 136353669906516) (lf 15369674953) (lf 15369674953)) (node (lf 57731273498697) (lf 91269397528596) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391835) (lf 130856782774366) (lf 3391835) (lf 3391835))) (node (node (lf 1008894837687255184) (lf 837764097147093036) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 114362968260748) (lf 8412679180088710447180) (lf 114362968260748) (lf 114362968260748)) (node (lf 110620845065368920025317422) (lf 8191210137324945391642) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 11543085067))) (node (node (node (lf 79791760605869320014209030) (lf 125354526933016) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228259887) (lf 1008922871206674484) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068439) (lf 8559964864919107715080) (lf 135804653068439) (lf 135804653068439)) (node (lf 2040049) (lf 104464745218086) (lf 2040049) (lf 2040049))) (node (node (lf 117108525703317) (lf 119857237147676) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505322647) (lf 116560715481146) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772459235) (lf 8781695088973470040072) (lf 15772459235) (lf 15772459235)) (node (lf 3244337) (lf 1071965575314260038) (lf 3244337) (lf 3244337))) (node (node (lf 1946329101) (lf 1026930672914726952) (lf 1946329101) (lf 1946329101)) (node (lf 127008023060679) (lf 14630764634) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129453998121) (lf 8191291198819703324692) (lf 62129453998121) (lf 62129453998121)) (lf 3457381)) (node (node (lf 10773348923201055662084) (lf 8633977040986658373676) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 13893198023) (lf 981901275455766612) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913457) (lf 8560081971703559094304) (lf 62129856913457) (lf 62129856913457)) (lf 15033171979))) (node (node (node (lf 95118293082253) (lf 8855392002071987912728) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 1080983764853276724) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066955) (lf 6125057697579801018376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 8781695105466144456742) (lf 3227913) (lf 3227913))) (node (node (lf 117658348617879) (lf 954848891365916700) (lf 117658348617879) (lf 117658348617879)) (node (lf 34638576050203) (lf 981886981804605498) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273482311) (lf 90169349013516) (lf 57731273482311) (lf 57731273482311)) (node (lf 3277119) (lf 8560181067388035842110) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 1080990361923141672) (lf 4228112411) (lf 4228112411)) (node (lf 13490512009) (lf 131957099724906) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621465800) (lf 96767089967126) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375473)) (node (node (lf 57727112241189) (lf 8486511174787770613804) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553901350691461298487312) (lf 8855491115348650704982) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16174948529) (lf 8781587015776552484896) (lf 16174948529) (lf 16174948529)) (lf 112158642372619))) (node (node (node (lf 113261375897744) (lf 954848888546983964) (lf 113261375897744) (lf 113261375897744)) (node (lf 131953275027600) (lf 1117021358502264884) (lf 131953275027600) (lf 131953275027600)) (node (lf 69825364451415) (lf 8781397851398063046664) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 855785096081817648) (lf 3277079) (lf 3277079))) (node (node (lf 101715094462601) (lf 109955995041832) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705591) (lf 117661435084876) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143526599) (lf 828744804740546580) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375437) (lf 122059079008326) (lf 3375437) (lf 3375437))) (node (node (lf 53328528777241) (lf 1053936877918650412) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314784459) (lf 8486529204579442917448) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207784521898) (lf 8781650060673777647638) (lf 129207784521898) (lf 129207784521898)) (lf 3506553)) (node (node (lf 11745468587) (lf 12482723892) (lf 11745468587) (lf 11745468587)) (node (lf 8855446076609906966672) (lf 9150639026026098540640) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023543) (lf 7674638258362913259556) (lf 2023543) (lf 2023543)) (lf 131949851967499)))) (node (node (node (node (lf 1409392645) (lf 1080947480969248792) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1035937872303685684) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 1117021358905032810) (lf 1761367) (lf 1761367)) (node (lf 206716307161192) (lf 7305703377987562766374) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14027071633) (lf 1116978477548339228) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957911) (lf 900819989488533558) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520556818464) (lf 8191246156226359771144) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326247) (lf 891817192172601406) (lf 3326247) (lf 3326247))) (node (node (lf 102265185861787) (lf 14227767336) (lf 102265185861787) (lf 102265185861787)) (node (lf 15302557896) (lf 125358687682646) (lf 15302557896) (lf 15302557896)) (node (lf 62129454243881) (lf 96766955749396) (lf 62129454243881) (lf 62129454243881)) (lf 3277151)) (node (node (lf 1859749) (lf 117659287601196) (lf 1859749) (lf 1859749)) (node (lf 6376005711) (lf 8265123241897275113548) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058063) (lf 127553684439066) (lf 132507192058063) (lf 132507192058063)) (lf 12214255623))) (node (node (node (lf 13422952585) (lf 136349643374616) (lf 13422952585) (lf 13422952585)) (node (lf 7449468971) (lf 1117009263874179124) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553951382) (lf 7674539163777948139528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 108862791794726) (lf 3187075) (lf 3187075))) (node (node (lf 116558702772373) (lf 128653330300956) (lf 116558702772373) (lf 116558702772373)) (node (lf 9076626847213796245654) (lf 125356808634426) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925347) (lf 6272568601973985820684) (lf 1925347) (lf 1925347)) (node (lf 3391797) (lf 1044946176573243466) (lf 3391797) (lf 3391797))) (node (node (lf 88521223348365) (lf 109959619084328) (lf 88521223348365) (lf 88521223348365)) (node (lf 126458200129735) (lf 131956428636256) (lf 126458200129735) (lf 126458200129735)) (node (lf 128108608659657) (lf 7010456384819777716246) (lf 128108608659657) (lf 128108608659657)) (lf 3408231)) (node (node (lf 56628540153895) (lf 8043735273822407524396) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 1117009264277127252) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662138928) (lf 1044936279357980704) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 15704342535))) (node (node (node (lf 94568470151309) (lf 8265105198911463276568) (lf 94568470151309) (lf 94568470151309)) (node (lf 26941055115281) (lf 1053965465221333044) (lf 26941055115281) (lf 26941055115281)) (node (lf 122060489244874) (lf 90169080578056) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195149) (lf 855785095679164458) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 1008892086894460956) (lf 1253401) (lf 1253401)) (node (lf 104466155454634) (lf 112163608428616) (lf 104466155454634) (lf 104466155454634)) (node (lf 61029808136231) (lf 7453250294686092181516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 8191291221909447508030) (lf 3162439) (lf 3162439))) (node (node (lf 6375858207) (lf 1117021358502264872) (lf 6375858207) (lf 6375858207)) (node (lf 15638077641) (lf 16107159664) (lf 15638077641) (lf 15638077641)) (node (lf 61030076801067) (lf 999900282413105174) (lf 61030076801067) (lf 61030076801067)) (lf 3482023)) (node (node (lf 26940786647049) (lf 1026915281496997932) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085573321) (lf 1117010363788755030) (lf 123709085573321) (lf 123709085573321)) (node (lf 974899) (lf 8781695102167609573408) (lf 974899) (lf 974899)) (lf 1053959967663112203))) (node (node (node (lf 3288473613) (lf 1080949679992406044) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 136347898544180) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195735) (lf 7305703361494888349704) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522841) (lf 1044936280431722544) (lf 3522841) (lf 3522841))) (node (node (lf 101715631349897) (lf 125351036878888) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732696719070832476190) (lf 126457528238156) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 135805726941351) (lf 828747003763834900) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 8781650087062056714310) (lf 3178833) (lf 3178833))) (node (node (lf 10625756950164884652056) (lf 6863008545114027376684) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1053962173398221003) (lf 8855473093253559795784) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826572574827) (lf 7674566195271317061658) (lf 69826572574827) (lf 69826572574827)) (lf 3416479)) (node (node (lf 15772000427) (lf 1035930175722176564) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 8634112179761805312100) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 12349374500) (lf 8121147447) (lf 8121147447)) (lf 8486204919017992585240)))) (node (node (node (node (lf 319495) (lf 102264782405656) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 954875276826345524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672326) (lf 6493920521460625080328) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130745) (lf 8560081975002093977638) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 102265050841116) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 8855446061760190873654) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321377) (lf 114358336749576) (lf 15101321377) (lf 15101321377)) (node (lf 3162411) (lf 999903583229689918) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 15301640232) (lf 1286173) (lf 1286173)) (node (lf 47833655337027) (lf 136353804124246) (lf 47833655337027) (lf 47833655337027)) (node (lf 66528037642341) (lf 891813891221798932) (lf 66528037642341) (lf 66528037642341)) (lf 3440993)) (node (node (lf 1466539) (lf 126455380754476) (lf 1466539) (lf 1466539)) (node (lf 7449731147) (lf 9150666036628746534988) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317913796814) (lf 8560027928508030550048) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 13422362635))) (node (node (node (lf 221195) (lf 9150485864056349065240) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 1026938369496236084) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 6272613635771236352008) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 8191291208715307974694) (lf 3350935) (lf 3350935))) (node (node (lf 84023517438318590189256710) (lf 8265042150715703230492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416630936) (lf 136351925076026) (lf 12416630936) (lf 12416630936)) (node (lf 1603338648727339044) (lf 7674539165976971395084) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359031) (lf 1071971072872398928) (lf 3359031) (lf 3359031))) (node (node (lf 86321998758028) (lf 1008923970718318632) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535120453641) (lf 128658162139236) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803301) (lf 7674566193072293806102) (lf 136905372803301) (lf 136905372803301)) (lf 3359083)) (node (node (lf 10847144912193109417990) (lf 8043744281021662281772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62127843434569) (lf 8634085150467459645526) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074449) (lf 7453376406470775062560) (lf 132507192074449) (lf 132507192074449)) (lf 1032203))) (node (node (node (lf 253969) (lf 981868290106933272) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 1080989262411497524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999919527894007962) (lf 6494001586253917896712) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 1044936280029069354) (lf 3162383) (lf 3162383))) (node (node (lf 18143619751945) (lf 963864884028997672) (lf 18143619751945) (lf 18143619751945)) (node (lf 483381) (lf 123158724870216) (lf 483381) (lf 483381)) (node (lf 108203214782563847118569510) (lf 96766418878476) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293511) (lf 127556100358206) (lf 3293511) (lf 3293511))) (node (node (lf 14966595743) (lf 136347898544168) (lf 14966595743) (lf 14966595743)) (node (lf 1044949476249747592) (lf 8855392028460266979400) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1630363545428901930) (lf 8191210135125922136086) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424627)) (node (node (lf 10920940892388331929636) (lf 1053936879261270060) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 123709085556881) (lf 1026940570264436826) (lf 123709085556881) (lf 123709085556881)) (node (lf 1666396739890462770) (lf 91270471270436) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1080983764853276683))) (node (node (node (lf 5435957257) (lf 7895981168451274506268) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 109963377180726) (lf 1499315) (lf 1499315)) (node (lf 123710025162911) (lf 855785093397463048) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293467) (lf 104465416306736) (lf 3293467) (lf 3293467))) (node (node (lf 828746454143238280) (lf 136347495333928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015844192430) (lf 13691240524) (lf 105015844192430) (lf 105015844192430)) (node (lf 9076870068535266394278) (lf 828750302298767380) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424597) (lf 8560289160376162697290) (lf 3424597) (lf 3424597))) (node (node (lf 88521223381137) (lf 7379535393577343860780) (lf 88521223381137) (lf 88521223381137)) (node (lf 182524299550794) (lf 9150639012831959007304) (lf 182524299550794) (lf 182524299550794)) (node (lf 62129856897103) (lf 828759098794573850) (lf 62129856897103) (lf 62129856897103)) (lf 3441023)) (node (node (lf 129205167055019) (lf 14227767348) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107619411) (lf 8855491123045232099428) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 104464611000356) (lf 7986798679) (lf 7986798679)) (lf 702645113209454616))))))
set_option maxRecDepth 524288 in
private def p34924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c37946e78eae1b9a397c7570e5d1ace3bd86b28e331dec39f47178ef61cd2369c6d30e991be636986f88c731c6431c427b8e3209ea365c7190e951a2e38c868a8d931d2438b46878e921a1a007c775001d177e3b085de8d671d6c2ef42eb8d920baa31cc6cb05d509ee359827a801f18e400746eb803e1baa7e8c0a1003a3f4281ac145206940ee04380329fc703ac7f14f5381263d4a7f3c2511fcd40e60ad80ed019940de0ad80e7019940d601f809f024204227abc49d1ead40ce245848d1193101422e467d919219f2368c7190da119c60a98670937f11a44df46798ee619e2818c09d01b202f2811c165204540be0d58f32a05b031c21c502b865e10e2814c24b0b51409e1da8506a04b0b8444f46658a2a3dfa030c66500c1408e04c83ab00dd19a6334804aa04303a401950118dae192a31fc01b008618fc80846eb846606ea36cc6d90eea1baa80fc23f00dd3f6600d8fc28db7099c037466380c23f6405f465f80c2197c33187730ec6192c36d8029000e0c8a80ec2ab060d406e045901892ab253c4aa858512b94066120806ea02f0a2c338501580ce09ba809c011009518ee03e839b0c7540461c9801b06120cfc19246f780fa0e8426a863a879b1bdc1e6500f8036037405f4f4389263d0a31dc1dd0682006c31d500d8cbe0182805c2cf12f93f0e7e181bc8ebb1ddc3ae85de8b9b17341374fdd8036073400a80268c9f193c357469581ba01ec0e8822d0ce10f4624983d08ce3006c33887190d2a06ea338c01b0ca619c47ee46cf8e921b3a804c66d0cf51a9e38c86a6a00f01b41f850058326088a450c2df114119a633480608cc319840304f4380c20f447a1865ea007006c039804700524006327865883cf0b3c0f34fff87fe118c2234ffd88c62f9a7fdc24306053fe61fc840a9fef01040f34ff585be2aea464c7490d49197635387190cb9228e045821d04d1213616f88a2902b022c10e80568c7b18f437c47f98ff2205451980a911251fe63fc80a7015623223fcc84d015a1fe234dc7570d353fce03180329f6f0fe47db46458c8a1c0a1f9c3f3092d3fc62f886169fdf1df4387c7770e1d1da63b587688ccf199c030470b8e161c943c146fd8eee1bf27f6c5fb08d218aa7f5c163060d3fa62868f329fab02247ea47798ef61de47d74fe7875a01ba7f2c3b909153f8e0b3829b01991a7e3b9869e8d231d8c34846858d0a193e3b1864e8d5b01ac18346a18d421ab413046578eea195a355c6ab04c13f5e79187289f8f12f4370c5df1f8e1ca2347c041003e06f40f4868f0d1b1dd435046698cbe1dcc32a463f8dc218f6030863f0cd118de34686950c6e18f432586df1fad3f8633180608c77018432f86630c6e18ec32586db1faf3f5c0154fdf8ec61b6a7eec027000a02f2356c7750d593f6e1d3806e8cdb1d8c3364fd98cda1d8c33146b18c7a1ac27ebc00706493f5609b80568cd71dcc3354fbd804e01847de864a9fa71d2433e4fc99f921a327e8c14d01793f3e3b9868c8daf1dcc36b4fcd81021a060b980611f7a1a02349c06304d119be33787490d253f2e3358fc98ee6192a7e3c77b0eb53f163be87418eee1d027e1c69500c218f43334fc18492080a7dfc25f0d5701843558fbd8ee6197a794c06300ca0c1a3aac7810b6e190e32187548c8319043b48f1e9e4b3c9430a43018be23ca217fc30100d20bfa7ddc06b06051b1e1e5852b1ef5191e32386c69f73066c0ce85ec9f6f10347dac7030c321916322876e8c9319243bc4fb381920ada7d8c5f30a3218527d7c5f10c553eb63b386b78eee1ada324c6490eca18627d5c5ff0642107a7d4c06d09193e9e2f886189f4b125c1fb871f1f471bfc2064fa18bfa18aa35fc77b0d7d3e7e24a8f9d8dfa1ddc38e4f9b82fe3e66057813a9f2f0ffc2234f9588023e4e05784148d6b1de43bd86b49f230fe4206475f8ebe177a37fc76b0dfd19d632286749f1f1bec386c77b0e193e36386877b0ec93e2e32086c3051d3e2620f86fb0e0f1dec3834f8785020b627c2c051030604f27c1c6031f0302ec2104f7f8c4e16d47bec7790ef61d3a7bdc6151ef312541f9c7690ed61c7a1f4c3e900ce0fca7bbc3f708153dd60ca8f7383260b727b8c09100653dbe1d7837a9edb327c19e8c948003000411681bd1ed7098434687730d551b3603180670915098e117826305ee1aac3b986cc9ed30cd43058332806b023c07880349ecf1d243374f65875e13ae19a84e389c613ac2f64f63832a065c2f644358c1610d47b0c3af06693d7e1d783329ebb0ec41bd4f5b877201ba7acc5e10bce10da7abc3ab02be121a7aac6050c45063e04780f7006506260c7806303113d4e1ae80369ea30eac1f84f4f84de3d36034818a9e9715442a586050bd93d2604880369e8f0d6c01b4f45812a09ba7a1c7730ded3d0612285a69e7f0ebc1b9443b8876178c21a4f3d87560fc4031848a891310dc21a860b07520d2c19a4485891201ac2424f3b81260d6401b4f39870e0e9c1b94f378496080a79ac3630abd3cce30b84bd1e631d9c395c7770e553cbe2f585e302c2058c15a4f2d86c6112a1ebc3d707ca01ba795c5f10a06141c28485731e53185c793c6291e4b1d94791c77b0ef13c862fa86189e3f14c430d4f1d8bee186278dc4631e330ffc2224f1587823c5278bc3c307962e6278ac3210689) (ReplayFast.packedGroup 6 0xb7289ccf1b226f118c89ac70f0e3a125a899c0410456199a36cc48d00c60fba1b4c39b06120ca436c8368a26302641f7512f8bf218a2896c09522570574037512982be01ba893c5250a3e2dda5b8c5130a3214345b847798ef21d92892c4a91e65448e1fc8446a243147c261911f9e62185a88ec405213d446e25484c0a0f741ec16351198b6e4456321876ca0f7057488a4d33a0f60c8a689cd2b1a26036c6b685591a99344e68985591a65445e7f78446a22b18c40c6501181b6353a193c395067e404419340478416011a32ec6d30d51011e023865d1fed444e0a680a1021144461218304a21f03cc09f439380fe0e4c331510d849201ba331c01d0cc5442e0a68109201202fa884c60d0bd9441e0298222a20b019c01b510382c20352880c55d21f30bb40f282d6a1bf1c543c187130e7615dc2ad85d30c4d09c618182d3208909ae138806504d523de02a8140899f133c47b88ff0a46298247bc52d0a3e23da267ca7311fa149c52f4279a1f209e416f90f684f3182486f90f905be284430382ff1402278c23482ef04f23fb43be877f0e12181c5008605141217bc2f1861d082a27fc1fb875d083e133c76f50ff80b2088a87dc243060d43e686f8ac113de187c87f860914f209d43038ab10c0a2ae42f785e308d243e4313877d0efe1c2430e8415155e0fdc3ae841f099e3b0a87cc57d0c5e2af286fc6070bde029486f90f9158218bc87d82e7113e2ac455e80af0afa2abc87e90ff8c622ad287ed0f108d21bec7918626a1f727bc87cc2df05c60294304860713c6221c5088a0105de02bc4ff90e321ef18c450250f582da125a879c4a7097943c61fb840ca1df136c876c7170e51438e1fb90e2a1cb1cac25e4fc7894e3f1a86fc60521ca437a875c4691fda43a624b90e78e461e0a872c2df1411438e7f6840d21c31bfc3bf50df8c0a2ae286ec5f11f6d436e2028458a1b315dc31450d784920c1286ac47906e9434e1dc85a6a1a302341f750cf8a12433625d90cb8e4a1d0a864c08d00b5431e1c58312a18b1bcc1c150c388ca125a860c403082942fe37e872b09761764205444d88de113285ec3f721771bf420550b980aa044c09f50b78de21c7285ac60f05694296852855ea16711a424b50b188021052857c4611f5d42b630780c9056942ae0fc82dc8abf15dc2af50a9895e15a2853c36f08ad429638c86eea1471bf4234871d0929428630780c9086d427e0898458a13b11942244fa387f23e8c388509b84920c0a84cc7670c31425e1de8494a12b100c22b5093808601042af46db84ca1b6a0c1c18302fa01ba848c1f90ad5423e25784caa11b07e416b508b8de61c4a844c043007a0e02843c04300823faa842c7690e850e061e28380a1073ffc840c7110ed218627f5c4a90ac1357e1fc844a9a73092416a8fea8caf0224037417382e6195c0234d379a6e05346af4d379a7234dc0aa8d8e9a73054c0a781571a71411e04b90469abf05440a78d5ea0ff07741848341064a4046808802aa0fb12cc2b4507ba02200a283cc48120ef101422b507582c2045a839c451023141c60488f46a0df03ac066506d880a11dc22b506b82060332834c1590262045a833c15d0319419627784f50bd904e681d8138805b0d0426a802d20c73f240de506187520cd282fc7390e22111282ec3f908891a4e0348692a0b73f747e481ba8b9b02642e65059876a0ce282bc34d066941560b3806ea0a7090c134449d893a0632828c0eb0161413e0b480cca09b024433e504b848a09a2824c63304dd411e24e818aa08b0c0c821c30504fa0b727adc16b1eb51dce0f48773035d41062d385a5096615ba7f3c59300dd1a0e0b38fe68caf195c341503f877235827abc43f1ead3d6e1288f5aa07b12bc2b750318966140a342c68502e9404e1da8332a01f1c3438d8494a01b0ea419943eb87520faa7b5cf6b03790f3636a83cc9ac309442d3467d81ea00ca0f6c1090cfa07b2375cfc90dd534ae69580db1ac1400e1db83349fa30edc03746a184561a840f44fc3832e15ba33cc251060502f605081450cb219543368679017a042414482cb05f93d3e046838d00b51dee14482be8eef009c7e58fd08eeb094418247738d121a8a3b5c08f01e200ca3b1c72309291d8604b83ea8ebf033c15cc60f05650ac615885e5057119a601e86688eb7007c7e1463b808618ea37bc22d0ded18fe1cd863e8c6f008431b4435886a10da0f3c04103cd0f461cb83d08eaf00f4801474d812a3d3a3a5c14720611d260a3900e8d2b051c34a4745807a404a347c2330d1d00ae00d802a804f006c013402d803600b2014c01b005100be00d802e821300fc08441bb803e06ea025c03d009507ae02081ea83d301040f4410b807e042a086c03f02190c960108324808f00f4023436780860d9a191c02106450ca60108328864f008419341bf803e06fa0dec01f0379030e00e80c2817f007405f40c1803a030205ec01d0179012601e8048809b00f4026473f878a0dfa0f6c04103d90da602183688e731dac3af472d8ed61ce2384c76b0e111b963b586e48d871dac36146738ed619ca392c76b0e591bc63bb86f08d131d8c34446d58ee6403235ec6d50d791a7636a869c8cef1b5433b47238e4a1c8a38ac7250e291c0e39287028deb1c9437a46e98e4a1ba239dc7570e891cd63ab873a8de7)) (q (ReplayFast.packedGroup 6 0x27ec5038a0f0a4a48e2426c2e71099490617382df113d48fe17388b6a47b092c2d2523b8be217dc4f649f98a4e23b2449c9f905c6224a91cca0f1416281c5088ff1095242142b049f1910e0b8c4f7488991120b8c4f851d782b2062a084c39f0211011e1178046a0ff0e6c83f402d83aa00b2804c50b20111a26286868899bb17e48eb400780fe001a666ccdd199945ae28d916aa1fb17ec87e46d987561b62193c07f064d18fe03f863e80970064025518d8aee4632893c50d224d44b6121912ca2170284885444d87fe11321e8c08307a11d5e0088756a3df05948f74049802e01228d0c15b234111460b38450a46f142c879523582d61dd2823c15f208d1d2e00e874a83cf05940f3507382ca41ca916d22d00b548ce089845aa463044c917c4590bd60b72916c06706e948ae1dc824b00dd48a61e28494a44f0b7c3cd522585ca1e3a3ebc0430fae3c6c3ee52238ca219163228f20a443044c8fc521f84fa0aca8a8c1ab22a1487639284bca2f745ec81b46f58dea1d6290dc511035243ca90cc24103911a6639586988cbf197c001800b1a65485e8428618a42b183415b92138bd2140a908c5bb222a186a7e5c5eb056d00a67e58028a41f0ee4906c16b0915450e16f88109af33adc76585591cbd330666091431af130ae6158c86a41717fc2fa85fb1825482604c80950945481e29085150a562fea902cb7516f615d45c04b758afa15dc5ba4fdf9fbe144c29689309fbf24d428b8b789edb3f7c7b65203812209ba8e7cca71fbf473c7ef52018c1e10b415b51ff8a16148428f8b7896e32dcc5b88b6ea3fb45b42db51fb810e01628fcc40308b147de0b28116a3eb12d42f64f258be23c9431351f389ce400a8f8c455023947be1d88453091521c643891ef10f206ac44051ef834e06a4447487190d221c40d6886aa0930254824818c8b43059c182459f8b3e01b42d0519b83f20882877c57d0c521dfc361872d051a176c26d5009894e43cc2be90ee821b402408646898be6129c8cd86168cb3196434481aea3cf479c3b751338c92189a7fbc43f090d1a9e7fb86a7226505ce03a8172a3db186c8f5c3f923a547a620385ec998304a40908cc0a3cf1c8c24c51e58bc617ac15d4ec99d923ad42ac8e5ca3c7055420e80be8a0b054c28251e18ca61ac412f51df871a0162024c12900ea01228eec60f0575476e88a85b4a3b30a2c34a404b8426012a31ec76d0c350f3e31e83cea3af15f426c51d58bca10f28e9c6450815474619f8eb8a39f0cfc1a08f02a0b7073482d51cd8ef23fc28e5c60d05811d6e0e5875a9fc30bb47eec11323491a163428fdc9fbf3b9c1a18ef08dbb1854359876480131b747ef8f671fc2002405f5017895a132a63ec5e70bc210e2636cc7d18d9141611c90168a0314142f08500a39339641058e70a38f115c08c51c58c36470e3228f7699e7037467951c18be2189a8dfc36f0ad146f61f9861aa3771c8c24b51b982da03e28dbc4a7097535a605d8d689c9b02ac2084cef84ea33ba327c1cb039a31e2130c64f04c134f66a28c5701ba3672677c4a721e618043704c2b9856037406f8cee985733fc06d8d3c984730ac06c8c229c7346dc7258e3909a239328dbd1b51dea134c77b51b589aa135c78951b38ec618aa8d8c6270ec71d8c3c14c7d839631f268dc113027533c606e80df19e1307e68d8c1f03aa343262acddd03aa31528d7c025188146b60e881cd1bd546ae0e68ca2a35312b42814651815643c2003c6510dba0cfc191800700511d6e116875a8c6f18dc0de51a78bce17ac0d151a584fa0b628d1c23b03794076043803a8ddb166c25984fc88a3093480e436787160dca0f3c451023904261b3858f0d961bb2023c2cf0416079c0848005008d079e33f86a703cd011e11580468187053405080c2a343039c067519f846606fa8abc35f06291b4e21480d48d5304d408b468f82a6030a346c36b20f11986043803684af010c2ac82570eb606f4347869704b61b4c2c7425784ae07a4354868d0da6198412e858e84af096412b91570b1d15961d9856506e9467639d8712a3371d9c39584baa33317cc30a51978802465630785ec8e0b104438087050e5e1af426091938bb60a1a8c8c4a909753eb630784368baf147c2eb872f097a174c2ed86171f5a0a1a2ebc6b90eda0a1c2eb8616a31f0574886518d88ca46242ec85d52317156c7e28626a313119486f9174a30f06ac14386b90d761cbc38184bd230b176420651838a4242fa8c0c5d9098145fe3a885baa2fb1bd4398517b8c1e10ca8bcc36d071d45de2bb90cd895243342ad517588ca11128b9c5750956156a8b8c055044545be12985b6a2db1c943a9516b836e389a831d063005545a672f8ce7041639da8b3c6fb0e0e10828b2c1a90985458e1e185b4a2c33c8c31445df8bbe457e381840aa2bb0d8c78d4cf78ae618a2658ccff19ee048c658515b8a4e3cca8acc72f0d7140ae305902aa2af1b2c3334ded85de0c0266ec20f040e3372666cccd041637b28aac4a90979454e1b1855aa2a3148c25e514f86c611128a6c3630ac1452e35e8704a293100c22e44e189c217b27c5cf8b0efd451e30c86470ee1400623284468e8b004401490010e8932fe0948121197d451639c877ea287049c66551419a4636240938ce4a27f067c0d085eca27b0a0489dc5ed0342) (q (ReplayFast.packedGroup 6 0x14245078ff106021d942c28f2314123fb43058a00a20f1b6c883806e8f2b4c343ca517ba2f610ea86ec7670e1e3c6a450c6050a0d222629885191289213686e81f51ede4924426837b00ce0e9c3188888909b492486e81f506c22132444c30b111121364269241255d22262a880371eda222417388a0a49343740fa8f6f06160e1c1c5837b00ce064c11385cb006e3c7a91cc1ab1225485e92488b2a31301ac1825139870e128a5dcc46917714376201836b08b207d4927805502220c2c0c981ef227e49e4113806f1ed2024404c92090c6a187478fcf6d145b28b44fd4b7b8e861c948c84acf83ea079418583110c5e49041b09238945b0b7c555492d87961262488d27b1ede493c02a81f512222b1408e813f027a05b4059818101ce10ec496928106c228bc5169139145524b602a8ac5023a04fc09e80b3030224b47fa8acf15a3184c31a4acf80aa2b1408e813f014a4ba47b781e506c22dec986930107f22b3c1fc8ad104ee49849618bf1258a2fa2568d2c315a12dee98483f9261a2b34567d18926292b3616f8abc958b01ac1bd4a738492297e0b18302942b024c01b492d83ca0d844968a0b14064bd4508855f25f124b64968631141d24b60f28361142a297c9728509252e47b44964a33a3a6186a496ca4f14a6157c3a18769125928569748f6f03ca0d8452f92e50a1228cc53992c50a862b1450a8a04958b29d452e8a6b143a24042ba917325fe4c1252fc1e506c228cc52f87470e2a2844952929f140924460fa928324f6493c0fa863303ca0d8456690dd2622485c97285330a8214244888ac507f2473c55a931316652b1648d8b2715ba49442b14911959e0fe448882770dba2dec78f8952922324445628f1fa3a63c7a90bc361261a17c490b91cf262b0b7c55a5311a6224372989c27724c14c46317930f85be2afa986c2df15814c0616f8ab2959f0b7c56750dd80aa0d8486e8a0326022842985d19914d543763178a0e959b43741b08acd16a6473c59a4acd85be2b3286ec055149a29c43178a6f06f64374035811c925b3fc4296852b061a24b2984cb2b164a2cbc254855f0e861c948a8891aa60f0bb41465305879614bc2da530384ea0a1a980c5f125ef0fe497b4fb781563eda965c3f92595485e0f28361164a12a490b8560a59711948ba87110e1e1bfc38e8497081a05b405288f694e729cc9658a5a94bf15842548a630abe297a97fc7190e9d4bd61fc805506c21d0c3a386ff0e2a4bd2952ca4b149e294c52491770a464a9297ec17b00dd437609f80a521b94bee0bf80b2a5f30fe402a8a750be24bde30c87670dfa1c3c97ac40d1abe0294082813e94674a5c51952f3a53e1194978c7150f06189a977c3bd0b694bb630584328dbb12ac2f986dca4c312ac2fc9260a5d71c0c39852e987660dea973d19d08954b960d092e38326132a970c5f12103420494f52dfa59a283a931c5132576498c3bf52dd819210ea96dc51323314b662f385e108651ad635a8628a5af14ac30a52d58afa144c18052d382c20462968c09707e14b3e05c843aa59b0b9c45d4ef79dee2832965ca51231a29da964d2a714214b1e176810505b14b1629a84ad25594b0e7d1929ea5830414176873904e60b6295fc741256f1d442da4a15a5424adc2af918d0e8228543a892bd879616d295bca4f256e299a693c46f1a4d4aee2fc857d0c4d4ae62549150a56f4a7c8ce8562a56b48dc2db81cb09b54ace3038432a563026413752af940a2844506918d14054ab630284fca5572d3c2be8b46a47f48fc50552a985ce22ba77bc2e71171349e1908ef69a43349c2d88d20a54f0b9c45e52a591fa463447952a38aee16145bb4ba588ca11a45d247ff815a02ac3ff52a18aee1614533529f87f245d294eca0313fe28145078a111f1b0fe48ba85f11f194a3e5268a6f14e24a3c5204f8f87f23e3c6af529b9166149c4365299917a21b425485f114c94a5650788ed13f614c494a5297949a295c53891cf87f245d47c7cf8f08153db67b691cea52b280c5028a0f1422282423285851e494a4e2c28300a52342fc3b3528f88de4732946c0ad01561fca945c2e71165491e173889aa05f22cc056924694cb149c81749e991f629944f4916b14dd4a26386871a9f1b3e3430b52858e1a357a93dd27b249d3ed67da8410a4f70dac02a9285022249ec0c98055044e482480f5285827e04f49438095203e05ec059527ba4f60dac22a811100aa4a14943c193044d4a1631a901f012a024489f88f70166187c304860724fb0354080527b86d649ec93e528393fe4a0616f8aaea4fb015409f927d027949fe034818ca4fb02cc0bd9278a4f70dac02a811124f3064c36d8226a4ef0c1407982b6a4c349842b147798ef218622b1c4ab0b0a158a93ac5770a3e3c92449cff10c2a17d4523484d909a224a939c50709fe14f41994b7d8e061dbc7f84b7596ea2df2938cf2324bd49be29e84fea4db15dc180526b8be249a63248feca4cf1cec3c08628a4cb28144438a0121c604ac87552638ed23fc2930c7390e85497e2be912ea4bb0564037525b940a496617388b08feb02ac05687f4a4af1d9c7f85255a10a4662929d0cb097949468428f1e9e6717c4799524f83ea27c2926c23f04dd492e3b3861493e349044f8524982de20ba923cd2119fe124c692524593fe490e17388aaa473) (ReplayFast.packedGroup 6 0x22f493b87430ed20c3c7f88519114d4d16173812f080648843199297109a0d845028a4d14224a2c504931126a611a41768a01086617940fa82d6a51706c4984515b8c1617b2426c84d025e48844e7884d025e48845264e5d80da4d12426c84d025e488496f484d9cba04bc2018459022a4884426928b22b54d7613e82f905ad456e1b58a11140e1b6c2f884a9044206948ad88ec9cbb04bc9108e5d26ba4b325f5cbf524ee2faa9aece5d025e4884945d2a70be24a2c25482e714ca21b29adc3b30ba13976507812f2442100c22c811526b607d472e9250a6b7284413e812f08060d84503925514124d6630691f4a58f1194388877f213a158e9638fae825f158c0978b0aa6a7161493b8fc5225d04be317812ea63309f430485ec825f158c0978361263218cc5818b11160a11949a9931116114d4e7b792e926514c662b1931916222c3c2f89352a6ab3de47f853538ac64d3e48b85272657447c8c853198ac62c1a92ad2770a1a4952988d2771f8a2b128afd19122be1cc294fc3f7177543764e78a4c94e306b40d588da949b4c4444349cf85ce4caa440c2e711011b7e86e86148d971b2c36f45638c5e18cc2b149c781561032488c9c705ca2932479ca7105ca277a2b1c12f0ac60d845948b3516a64b845a845638c5e18cc09788f312223dbc1bd83b32652292c1b08563165a4c6459c456386c24a7c9a98b2305ca17c44e785630ece3fc428d88e08ac712ac1fc870f0e821d746af934f0ac54d4e9709080a53f280c502929f08ca4b8438a8a690f062b12488c91111e54c6694f84650e2a1e0c5a58ac58b0a17e43134911825e0de4562891125ef01540d88224a13309d43ae909894c30fe425485f1253e119438887130e2a1ce439d878304e63fac87c8fae91e723cc0978a60a5970b944d2519985ca266a530c3611496298484082e513364b844d2508185ca2662530ca07253a27e45074a4b942223d617289a691e704bc9aa88f311ea292c59c812f06c22b144888055044a06945a18b2d253e296e38887252235292e52585f1025e0d84562891100aa08940d28a5b0952456c48e4a5b8be24bdc5ec4a4b8be204bc1b08ac51222015411291cf034a2c949ab891a91eb0d8447a8b3916862cb494f87110e4a466488d48f591ea2c8c1fc8b3126a62bca47ac5f121022c9425493190a4e246a479d355025e0d845308ac511e629449658a5a91e717c40978361158a244402a8225034a23cc8e78a5526ae23d2479ca4b11e64d5e254915a94c30d849ac8a61144e4d5c5285359a6b22954511935714914d662f893590952420498c852711e54d662f8908114954d565ac812f168a2cbc49483f926a94d5e1fc9352a6ab149c519535388161c0439786f30e76446c1c18feb034a01140f28224a6a31c3494f534f83ca4d3a40dc0a910354d3e082934d84e60b72821c11920860b6a9a5c1e51fd54d260d588eaa68f11a4313488f85d2223a9a2c067074e09a42e84fe9894e17cc7f4531384ea180435949e78be6279a93cc4b1099504be9a2812f24f24d0c989932aa68b49e49a19313110d4d0e1b58113246211642f582d9071604f497d918ea683183415b533f93f614c4476533d88aa17b299dc9a526730b94507533785ca267299ac06f25f7014409e92fb027d4cce53b858514d14cc6305832f08654c869908a10a65f14948c8532d870645f42605279825e49e49189313110e4cae172887aa65314cc98493278322140293bc4ab0b0a156a916d22d03320dd4089911d027a01b40358459027e3e1c0cf85e30166468493b532385ca265293cd279063122061728880a63f0b944d05313825e0b9c988c2e912c149e60d09265832647562658541062504be317812e9cbb3974182412f825e4c428ccc1ab124d155e2869198825f04bc93d85570c6622c22abc633263e04be93d923f03ea49e493d84911cba4c4c94b812f117a22ec44385f10c321d94791926511360b0413a8557115a475498ec30524a13976032826521fd155e79185f107ee11a435991c10aae3972989c5eb08aa0b72932c8bb0be209f416e82d708aa0bb47f68629115a161498988b4825f07d493c929724f64c741738361142227f4476926513c63c740978766a4cb09f499182dd0efe11543b492651fe24c9628d8a08a64717c413e82dd05ae115417692650c524c862c28a08a63f0b9c502531d85ce283a98dc08d00b14c6625d8f311fe14c5e2fa8b20a4cb09f416b82ed24ca4c4e3068432a4af42fc92b5311a4f64912984c4ad0a66132a97fd18108154be61d38374825f1bc437e812ea5eb06ac43652c387820dfa097c411025e0e0a957c60b09f94a96293886aa52f0ebc1ba52818bd60b6247dc8f9120223ec2c2912ea4f7044c0fa922ea4f324449188ac4a4a30a0416b50438232410a8ead25102c6059c8ea82dca4a30b5c16d85e502c210f2817c27d05f60b5a562d02f158a2444928926185020b72928d02f0231493e16e924985ae058c08c502f92220dac9178115205e441e36d81b1044140be817924481f30b0407c502f92220dac91781150c66492422a862f0db6441c110822300ca06540d280b50712475c16b82f904a20b042e88f630a1217bc91f925905ce40bc89288baa49324441b5922f247e045422a862f14221b6c8838221044606541c482d705da09442e88f63140a)))) (q (q (ReplayFast.packedGroup 6 0x37dc75c8ec51ce6321c712807f0462416a5eec3b1091921067818dd309263c3241dc19924a1200e0d181fb00dd0abe1578803144618d418682810962101c05985ed10764e8c308927925ca043c0c882d7268a1dd4036883f86661402401c2af090a288c31a812f061a200c203883b05820a0497292791faa0b748ed9103020120ee2998611270d200e14084b1080e17b430893091ee6440c16090b6855f0abc2428a230c6a04bc05982c9061a18d413e93a3021e20ec0a0901d019e101c9ac8337090a2f747cd927925ca0b5c1768802907704cc0c683e1071d200e0a0838d114617447b6857318562104401883b107e146c1804f9b8b9216f41dd838f00a201ba157c485144618d4097827d201e101c9c382af053a3e1c16b813525ca17241c742af84fa4e1c7ea8f9b24f24b948ed82d7055e04028edcf73026a3cec1c74fd582f63f540bf8131071e3e1c16e83d522193e6e13e830d0b9213141c785ed0cc23f5409a8f9b0201403e13e830d0962101c9ac85ed066e403c14e82a31f0e0b5c9cd810f03f64b9403785c90b7a0eea807c27d201e4b9416b82af216f03fc9cd8036a01f17241c78661020603fc0998f9b855e3e1a338cd551c4a321c7398d231d3a08e414580db00fa19c27b7cd551c4a321c7398db523b23a72527c5f10bee17cc5514a3b819e0ac2511ca3b14461004303938694470c441878a3b0c5e0fa49c690b7090a288c5278a5314263c0251dd38d1475295e1b18a02947728ec31a4a13878a0f2c5094a3ba16e0c3c1888a3b080229bc5028a5713f529be9848a678c163d8a52bc9fd0782295c5378a7714a229a4232937c94af295c24a871f0ed23ec45044a57942211945014a3b850228ea520c0af1f36016c09f4a3ba16e0c3c1888485140a294c51d810505ba0b647b992e505da4c2428485bd251e295c9998f0e9477294c4fe89fb07823dbc51d8a4106c6299a7b7ca031ffe118c8074ef9895615d42ae4a6d8bee17d44f24a67892a4a242244a4f94a6299c52786051ede4952527ca25149e29b450c83631df1294e8ed8a5308c6291a533ca43144a293c5368a7514ce118c9be51db88d2119451d4d279486293c53a8a1914ce4a846934a598786476a52bd30b0ece1d045048a0b142212ac2c291011412282c9498a109447292451e8a2314ae297452c936986c64da29d3ca431fda29d29d2d26d14214e8e9c782d92743057409d426d811609b29cfc5771e494c2e7f8930a9b7b36f476a84931db94e7620e809d00860e4a9cdc17f0282021c07d53999b7a3b747178c8f02961a129cbca91151e45cc54653958c324e4e2fb85f515094e4630d92caa71f04ec09f8089031942de85b938d8806044c22e922107624e2e1888374a71315dc8e05387850212c42f6538586c6463285bd0b711e946c62fd91b0a16f0c3c1889199263e42dc840538389561614880912ea16f1194172899313220d8c1e0837f216e12529c0c5350c451d8e234876323813be61e08ef8a6ff11a4589537d86c64c429bdc46f23814de688c8ff0a6ef15f428985b4a6eb07149b9c50309fe4dc61db8332a6df05ac7c35255895a14d492a536d88d23c929b4c3ff08de437c22252cd88de189a94cc1050895495696285030766093c2d2484d8c1209f416b82d90332043c42651b5808a04fa867c0a502da04ea6a3c52b242130262348494980348c49a1922c97df0a048fa4beb864233725f2c40125652f86384871092af18cc4ab8beb06f1255e2ab8a0b17ca155c5a98d4700aa04bc5f58c090aae18bc7b790cf17c22fbc600846503ea089411185c50b960c2c4ab8b7f032214a42808e4b1dea46d460550cf9a8e2fac2ab83610be20a040fa82dd05ae04141768b351652119494c4d478aae4c7a604c311025d2fae097922117cb155c91f4bdd83820be415845578c5e155a54bca9716c6210423180bb1a8d2ee62328bb8909b0aec90f82bd019d155e319884d06f2155c507812f0aae21347b78361219e49545ee85eb06f607d4036806700d60f541d9917105ae0c149af85cb05da0c2c01b8f6d170e4d4c5bc4bdda19e495402a884d0aae0d845ee837b050207d4036806b044a0b749a281a5020a2cb488d87290e1a1c642248beb08ca2d625eec12f062201541b08bdd18122f9423281f5044a0a047b18f7505ae17bc08282ed253318ac7f7909ca4ab155c96550cf8aae4b325e1c46f08ca2f0a2abc84d06f221341bd83b300d601b4140812f0aae3dbc1b09299142249548678a08a6c3066416b50cfa6c212a40f281991fd6433c280535f8bce178c9af52998622281a2abc84d0aae0de2320c3c10929155e320812f109a18cc1738f6f25324da402a81f522e208942e282650b9606940c881971eea446c1408501020a043c394872f05ae1c343b68305232e155c5998b271ffe2c629b4d369061612a4532932b26d7149448953698be223d29b3c2e513214d96172899e8c8318cc097884d06c20c445928b31168a247c185828115c21904963536384fa465a9b0c4b5268a0b5c2f1830526bf07142835345850247d416b860d0609441e2378bbc959f17a416b4a4d83522402426c12f24424b7c426812f268a2b3c910836b139e100c9108459149a04540fa9106959f04bc201922108b20dac08a8acf220d4d16426812f24424d1444389cf025e48841b0928b116a) (ReplayFast.packedGroup 6 0x17ac3b885e306160fd49a693e721ae0af431185092646457c98f53e782261dc40bd936f027a0e2c22d534d805a281c089877106164d3430482bd0c4644f428483f51416457c4ff534d82264d349f2d11d09064f6614090d6a69b00b4317811327c6178c2f385eb05ba0b6486b8199049201ac2d2927327b11dc6089934d06164f8c1c886070bd21dc29a6c40326994f8e089845d213e0dac9b7848ca7bf0b944d1472793424f7c4ca46778cee1c9a9f0d16d0b754f7e4cc8991133a14841fc915ea7bb12ac300857527b706dc26d53d98366278c4b08a0911da281c0db81a91bbd4f5e07580ed0275121e1d88486a7ab357c9e9d19d0ab54f460169336a293044c8a453cf86c60dfa99bd337140d4d2e9b389fa9f1f0d8c7fc8f8f0e02041439d934b05b94f368408a02a7974c7c50553c993260b944fe53c7933206a448d53c58e1a1ca29e1cff925d6130a9e0c43708720ed4245516787860dfa862d0c50e253006059813a942f0fdc8b34327883a0c9a016cc01005a282a32fc067091900b650b8113180200b4317865f0c4214d42cf8a1125423b12793cf270c314efe1b09172a10717d484153bd812e063403583ee97c32f8478d4a17942e30045054a17942e30045014f3d84b2246a511c5b70ea23cf43a74a17942e30045024a1794460c3450b8c0125264eee3178a0c86ef0ec41bb4a239446285a9dcc2590b6d4ede1d38376a42314b412c9210a76b15dc9bc53b3820a24ea79ec7411e464e0a511ca230a7e14d46008a051422280c2328a0b0b3e4a844fd8f0f1e7a3c141e58a0c944730045028c01144627fc6008a0318020fe420586fb0e1a284449d81050cbd4ec63868446a147428c7bb53af87824eb67cf8ff8a75711a495d47598e461d629a6c11326994c161e283c115cd3e0e1ff84631f05300660093050226197a982d199005a0b9447a931f13324c144c98363231a4ea631789a2a60b2664232862f134615dc18682811322440498288daa7230af4311538d85320b5a600d199005a288c284853f0a8614d417288f5263e268c4c8899f0aee0f2c2fc8f7f08c211946008998a6fb0d8c8b950d785ba435c16c53518a860c4a9a6c5eb07214d1638b874ea5c34b844cd53438322140a970c259123944063a8874f0e823c8c313862d0ba64402016ca23142e00b49708634a66715dc2fe8626a5c3044c9708312a617117497dc3b106e94b862a0865e9803044c600845aa52b10149b94a17942e4a5450152af895a4a2294ac02d142e288c5028a0b13fe28447fc89fd0df60d8c9a8529394224e144fe51db8c16476a947c32f06bd4a2619792aea4ab07949a651e784ea0a3a8edc32f0a0544261fc9108a3a71bf47fc510987820d8c205837f0de61c027bccf790c31285e50b92caa1df04ec09f808900b5403e06491dca0030fe47964fd1878a35e62bb85b496bb109c2f64a69895a442250bc02d142e23d41729199263e264c4cc8a1b86c64b8249dc3f9200124ae49d85190a3624aa50bca23264524ee5ae8531127527a699189fe91ff09649bc48fb8bfa43ba157c2750bee0a32016c02d055e197e25884cb1ee617ac2f28770855f0abc0168f8714461424262865f0582183c3b883f511fe27fc8e988fa91ff4c8c8e9939091f7186c507465f8c6a14cc01682af0cbe179430782dd04920c142d0806b02d6415c21d465f855e1314016830d1446197c3b8c2810bd9197e2f582dd25f60664124803707223ecc18285a102ba04021c8c0b3274500b615786350722044c087877124f2131c0168a23025e4b9418682c1059209f43078fd501920b5c17c865f0b860e3c21d80511fa1197e27f843b20c2197a449d1d30c311dc68f7848b00da0eac1dc92790cbf0e3c45185d0805b0abc31a839125ca043c089830d144604bc0168a6f270e17942f085ef0c1e0b5c26583050eea0bb40d2824d048617441de838d0cbe1dc44f48d791126286c534851d11fd224e30c87651e4623ec298851b142d1dc63b880a5028205b4965861923ce1a823b8c5dd050e1af43b88619259500b631a8a23025e0abc1c892e5021e044c18683f50bc6179c2f584cb05ae0644016838f07aa0f842e1806f09fe0be432f46a1951224748b58b32805b17ac2f1863500a204d4099838d0cc2414c2e88775056e10a472d8d231b6a321c7398ea91c4a3b0c115801301be00b232fc65f252a27a232fd2cb149e18648e9932287230abc31a830d098a13242e485bd0b961a848f7838f026a04cc330900f021e044c2458281076a0e44033865f112617b441d90b7885e3dba32fc417084e35546158db5190e3ae47398ec51d5200740a38081067e08c432f46a18c6a1724157830d144604bc1c7813502661984350900f85820b2406480fa9fab0a6441d46a18c6a0abc1868a23025e132426285c9071e198409980510b9616f408786a1112620ec9c385e510060eec50ec4311edd224e08782d30bda183c182806d049a200a350c5c9071e04cc02885cb0b7a043c2f185eb0d4220ec90f880307761b4c7b746a18b9616f42d582d5190e37dc7398eb31d8a396c03e81d7040e156435042af855e288c7ea811326de12341b5845d0bd60b7497285090bc60ed41dc85e70332141c18683f51f0e0bb4230900f141e224c8e6876514d6287452387071f55403e96591cd11e93f569a192329f37)) (q (ReplayFast.packedGroup 6 0x4c7e254855aa633143c60752cb8a4a149c28f893297270d8c5c94f8188de3e0295ec0bb1aa94ade319802ca52743e49d152698bee4caa92ac60d09fd46762938924a30f0fe41fb8b129f030ffc7c0513b88ee4472382c0ab0e09445e39592b6a2273ebc99d50998bf610843134a9d8bf617f454e4a6d85f20bec5364faf8c6200b27c7c2e511cd3e162fd846f07fe445c3134ba980ce123a536c02d02263e14037836b08f248ca530c3f907fe2ea231ec3df07a601ba097d19d1e5900b69e8802d263e282c016c63d005a09f409782e512f212a42fb897b94ca236a097c961142217c409788ec8ef325ec4de47718ab64674224470b8aee0f2c2908f7e8e130cbc23092dc8cff11bc13d402d805a4402210c70b084100b633f931f005919fe016863d149612a42f88a650c930b9446d42098aee08222b1c3f904f71d9c3b2870f1e46158c223412f83524d5a051c083079900b650580a304f610047ca812f0c7a00b450884650c92183c89d81050cfe3ebc17682c922bd19fe3be877f0e1e1da484e8ff106c614944fe830b13f5192620089e31e3a1d9c3b287411e464e0c50485898c1647d213dc12f0c7a09ec3b843658be21de213dc46524ea17c44ff87910f2629847c7836504f61c743b3877d092a125c7f88faf0c4e052404185250b120f3213dd1d313fd028e097863d0c920a24254843f14a6292c2f88a0121320ffc08f82cb17363fb43be877f0eba1c24051842104f619fc8894649825e18f45368a11140219247f6909985da0b640829082841b083425e41a1845e02147df412f825e06843079099080244ec08990810802183c89d8113140542660d0812f279a044c202911d05b21174241848105f24cd41ba41a18ee20684840863d02260b6417682e50be249a44cb41a1a1321dc4501811305b20bb450081a113fd04be92a812f1e624202097d255230e49540979080a4ab49545018f3182263cc488e5255a132280c097c02d0226435c9b7845b025e18d28c3ca4d210142665268a029e63120c86b4a4d88064d32479c53b230d1dc631e88f3149a49543b88f30949b42641728a4d1e61426629382e5120125ee4e583f912ea42644bd52558a4e23aa929c30504a20934280522d937a0b9451c473984ea17f439c4fef88ca24ec7f78fa08413147c104463d805a18f401693388c7b4b2c4b9420d8e5e18f2104c2090ea21cac3a09155041a4e8a5bdcb7b27453cc6798861a8d4f08ac35350998bee4262798cf3122a92956975911a939b27341728a54a2c345843a746c985da2e6a23ac0610d9211d28c3c32f0a01457e13e9361243d2e6e2fd83ff08de445c3154b8d971a11bc5cd5101a3322812874c18d180100b60169199005a2812867c523230d2a5e874862a935f15dc29186271fae45524b7c77105ca29323b8d34912e9068687590cf21c500b601693bb05ca4ea2016c02d0ee2292c9e681a11a4e0b9494941a193264e144d0402d805a4cdc31781a113c91c9e98f896e8343292c016862f0342181c3b889af1f2a4f3454b89a112c21c9c4ca857707f244048af86230a7a06cc538859f1bf9457e25482bd14e225e48aa85fd04ea1b82880c52311b52a5e69384650aee0b9454b82090e9e4404791827d2666278a54bc52311d926be5258771152e20344cc89a112c2119425489af132a02ac8af8f9112f21bec13e870d27660e424d7c577061626444d7828122012a5e6938771149621342328a97095215dc8af82e513c609f488082090a460b94476515f87f2102423285fd26661df4387875d127609cc0828390952f2a5c693c2e514152a5e2bb89e906160a0488089af05ca27ea104c4a90b6e08241089253274526be29092bc83430684082862f0ee2292c4d789e5a7be28324d7c5ef13ca265c4cc89af134127962f7884d05ca280450589af8bf63ffc2bb92f0909b0b9450141a1a7a206843b88485149621344d7827d1ee648b24d7c7710342292c426862f135e0bb416c82730bde0b944bc8997134626644d085fd152d26be3b881a11496213431789ae937f11944df49afa7be4c7c2f784a90aee18b43be877f0e824e8c0f282dd04e60b944bc8997133217f41ff8738909b18bc52989af0c120af442682ed1416188c28491910e523c8c9d385770c5926be529862f135e0bb416c827313ca280c50589e3141a280454bc4a926660ffc8a249af94a618bc4d78a0a93cb17ec2fe89e4935f12a450189e3141a28042fe8fa10aee0ffc3be87410eba49549d141a18502068242ac46508d221522f7c46526fd06869e882d905ba0684317915f2632435c0ae813d22761814035833900c603442f782ed03ca3dcc3b8848507220c2c1c6803b1a4e18747b68a9727c60b944d753e3a546499e93393a2952f2da449b89b303522a5a916c2e5245944f62c2899e9a4f167c5298a0b1e1e44f469353a389521572916c99714e226648d0c46f1c11457e9d187710826101a89ed2a10aea29aa3b8c1130ee24fa4089934d0bc617ac20182dd22be0664877922d26de123486b8067057a016c15b91a102791dc6089913d0ee200b49f18403062d1dc6089877127ce4fa688e840509020dd422e53e7805a4d342018318a45b044c916845aa69b044c84f845d26de2f728afc11307211dc60898771227b181c202913c8ee31dc4016899d05ca4d323b8c11327c6) (q (ReplayFast.packedGroup 6 0x9fc8cb42a38b7a04dc34289d10992131428486610b5612e44ed837d071a0c443b9863f0eee0cdc1d18133026a03ec081910305460a5c14f91a70bd90e8e3bc845b13763aa47608d891cb6321c7398eb91d8a00841d189bf007e054411b807d079d1de64de898f07ee270a3bbc661284a41dc3bb82c111921de23bbc0d70512428406483f50eee263a31fc6610c7e04cc09a81e7284a03ec081910305460a5c2f647738592396c6438e731bee3acc7628237002a075c2ac87728c7f198431f848508ba0fd44c788c9059226ee16093d701ae0a243bb48c993763b123bbc9bb1c1a3a4c6548d991ada005403e81d70eed18fe330863f0166287231fc8c90c7e27741fa898f137626da31fc2ff0582277c819806d076a072431f49df82f605a408049dd8c1e03249e0843900d60cd24edc1370d0a016c032806306060c4c4e9d41d023a29041648d891cb6402c74e49bba27a26824dbc5df0be244cc30a898d8ece1bf44cd897388ca102c4db45df93ba27644c68973137612ac2fc82770bbd1de64f089df13b612ac3bc49cb80ca019c2d4468593a204dc101806500b60c44319820300da415c26485090406019402d838d0492092c114806d00d20664330811f13a6123431b89cb08ae116c1fa8133026a263c82d868502ae3a7282dc2c90582035c1448e490c4a37fc6478e7f1b7a01f49cc4e499c1a3a4c6548e491e0a021482d498f931e27844ef897513b609dc36e49cb939626fc88049d380b60e3433089d320ee0474874843b27ae18fa4e9c661091640cc2028133227e183c21782c11edd27462de90a89393274423289c89397274c4e58463138526d64e989b3138626d44ed83c127e94fbea1594149d6f4fbc2b54e83890a100ca184c919e223b7c3128f0c826f06c409b49379d0632440e88e308457322c7568e771d8e3af4713822b067e07441768935060224da70eceb71c3a07746354eb783a6075463d46ab85de242a115cc8b1d6e397c73b8ea11c4e006c03e8043073a08ac0ab86aa9e4f17c4793543f8bde2b7aa18c48508ba044424683b90756174212bc23b04ad3c7e3308f1ea85b0ee481980690b515096099813501f6040c06482c0a26717c4899413780aa50c409b90c727160de41d8840308b204d420a41378c6604daa0ec40308ba4ff609a90c0826f04dc2e59278943b4ff49c7413784424b941109435283a509426281ef0b9208840cc804f285a067c0cc8661232e100417f82c7227e42c409a8137143a18fa98ad315140950f655f82ef152550b619b943d026a104c22e942ca87b4304a16c2c9090a0eec0378143285950de15b9437056550b67398eb91d6638946fb8ea91d8a3b041cb8085008650b2a1dc3c109312e962348bba90bb2e9442e54399c4a37dc0e68c868c7f3ae47598e251d3a3aa46438ec51b1208ec26b814f0c7d5076a0e8221286a02bc2e584cb0bce1052a0ec055284a507497283130c6602bc7ca85c9066e0eec8608484a83b013c330941d286950de12481670605509e24294270919507605781ef00de05eca0e8102a86b01541895433951e1614546539d9e4a4c8677d82df1576161455c4efba642282a694ced31d9a3b546ae8d29273a323a31bcf0f1c123a3c77d8eef1c8a3294780839f09ae072c03e8636a8635094257942f83ee15aaa16c4d70eb550ae0eb81cb18c150a61e08348a84f04440bd813aa84b50942e28220a84b16f4972507f99ca39cc7598e251d52321c03b84d5002241fa355c1d10d55508e1608ec2a843322c73b81d11c4d507e1ff846f1f5547666db8c8b1ab23a8473b91d91c4d4fae9f588ec9f633ec459c51dda41e122c242816923b91a167398d231c4a36d47608df7190e3ae406f808109261a12a0ec2c90582506e06280fa9f67183c7d9541980aa0e3aa0bc0c90561503e2f582b2a75f06042514fb1a81a4eba5d5d40f1fe21d9c37e8ff9150e37b45594ba796b22d345758b11165e47ac7d8485d974e11bc5d5485590aa2174237885690bf217c42dc46310b5505670991ad18e54c3e9878a0ea827060431a5411955e0bbc541540f950637b4557540d965a119459c4ba1970a0f045d0530da61a2842a05c6c30efd5026a03813c953b17c454e540780ce01ac0c65405806e05fc01c540382be123297ec17f25f9500629b8ec2a7ff057418153e9a7d2384c0ea8c72a7fb057c09d53918c124e429fdc2bd05654fe60c080b2a7df12bc9f793f78362132a9f7c4c9044217049f753af95fa2cb458793af15d14fd61908ee8a7e70b7c55a8ab3155e3e3456053f1940611bc5004a3b859228ea5e6c6171fe217d42f98bcca5df060497784a2a7df0894110804f27db091413753eb85be242a9f4c1d303ba31829f3ca112777278c17789eea45f12bc0fc856b2776044c91782db04a205ac82253bba77612bc9f1c1f927bf15ac2b793d187660dca512ca25078228629ddc1f925ed4a4e0278222a22715dc7bf4209805a18cc104497ba5264362104d3cb2226082425489a712c217c44bd53b386c20e3a104ca4b04120b9450653a98a4e239a9d3c60b09fd413e21c904f08654dfe019835e86ef0ddc2ab536f8be217d45ea53578aa23b0a9a6c11308b9435601684030226435231bc33f0c6d296e52d8f2c979717e45e550d5a442435422e534985920ac299cc06500c60c1299ac2c9056d) (ReplayFast.packedGroup 6 0xe1c1b781930ba215cc2c889ad05da0b5c5d391331f4e1d9c37e89b104563fe449549ad9e4e292a2dfc137184a26b485485bf071d26b6612850914960dbc1b089ad25391a16342897c984b12bc2de92650ad52f4616f8ab097570b041c98a2f92160b8446d49ad85ca26b231bc31304d204dc31b93090a6612b40c8883f0b8e0e3c98481910a6612b42e289aa93c3178c94a49b3a6b2508a4d5c501274e3d7a31bcbab005a26ac5d589e1005a28bc10885cb1922118431b4211842226ca5e6c5cf071d2f2e77d82df13652eee2029194907f4e9c41f426980da09a25d6c23f048a15aa5d5c4af0b9617142658ba9832615aa5c9cdf719ca084c7394ac782c2033a517c8c920a527864e5904a93bf064c4e9422b95ba14c4115426980ce09a24eec1610199276e5dd8b9317a12766386909c939327246818cf31849274e257856b0ade27462c983729393272461680df1a81272606c80db1891271615b82b31387059c06749bf895e3ada4decc871ce6074471249bb80c62ea24dbd20b179516a612885a8936b0ed419a49b39572146455549b1a7e64a724d6c99513363e344cc49ab934e0b84560475f8ebe0ac24d4ce9d1d821894762498f94c24a7c5d6498d80de261e241811108b1261616f8a048c6f4c8489941378c6e0c4409b8633130a00b402d84af00c6019c140898706e613124c3c1130806116486b9197091926160d89279026e13242e5898183ea08824bfc1b10059243633888dc8c77146c4d64637826e18cca1a802d218e131685485bd0c7d08ae48e8465123504de31981370a664c24330822b040a3d3c262831100b6018c0338089011623242e88195032216449c5941d023a43bc520841305924d642c480d51edd13161898051218e08ac1028f4f026e4c242568533099a19840ca81910c6e09a42e885730b2e01bc0a184c506664dcc30682c11ce63acc7618c871d523894116863a898b431c102860b0b12140c214933b05460e0e2f88fa70eca3c8c31482ed05760e0a115c1370a664c242628f4f04560c4402d806300ce022c46485d1032616449c589d28457131409b84ad0a664c2418980510c6e09a41154637a6120644256853300da166499493a7066508ae0c88f4f0cc217442b9822b07ea178c2819373084a10144d3863711d2272470e8f0c8c6f17c430c898d226508ae7a785d10ae606440ca8193218e19842d58f630b124d6427a943104551316945813688a318341e7c27f0bd90e0e2f8861922661d9c3b284610dfa3c8c83b8629175650447fc8add0a62246a108c2df267d04de1088137040a0e0c045826900da08147a783351e3d0e0e1088137040a3d3c2e8820520063d3c78f42118b9618cc26484c50a1204dc1028661008a08441b090c70716016c03283cf058207241c982a3040a4cec7f887670de20b841c143cf8a1209fc8cb8205079e2f3499d43cf8eda1b9c1728a0513f628044fe8f1514110e0e1c1890c85271aac481421185260b0426481371ce608446fb4393a7de314c8d68dda85270a4c09b82050622016c0318067098a0f3c84a84c90726066408e820514820b242ef4393826e0814188805b04fe131403284c9034608144e8820285271314149827f07261144156824d0bda297c181806b02d60cd422d843b080d0e4e09b8205052609fc0cc84c9098a3d3c330811f0726177c15085ed07ea4cec2848bcd0ece1bf420592828727142420b860f0bda0fd420282050332177c15182c9053e035c4bf86372676186c4b987670dfa1c3c1c946379cfe37fc1038e60872708f431b8153007e442c05082cf1cc6399c1c98c7092ff35146a682071a9d18de31284470c6d25ce30d87670dfa44cc4b9897f1ff22c8a4bfca2f05be2b1a4b9c4650c6f102c58142938c6e04dc26284c9040a25cc2ef8293034525ce4e88fc09193019403183028c6f04dc26484c513a218dc13f81a28c6f08147a7827f0c6d1de6307900f059250da31bc205040601a412582890cc218dca1b8f9b0c1e035c51d4637840a080c0368335045201a412582890cc2047c16480d71c92403c24686370546416c31280f3026603b469b8d288bbf39cc6fb82071cb50a8e1028a4a826f04dc7a782a3011609a403685df119119c633885310ef1232619a86611eda26423bbc33d068632022efc5cb054704dc7a782a30ba2177c863838b076615941b384cb0806016c0328063060602240ca81911ec619844d28777058218447ca80cd23b24fa446e87798a3223923bbd1971f2628ea338c9d90a3a23a22efc13705463d3c31985d10ae619842d5863f1396016c18885df20060bfc160927903260644338822b858208ac9f488da8ce350b4099813502ca41ac8ec93e90ce118fe25792e30add177e2b98f4f0cc212c426581931f860654801863f0bbe3db44d589a9136626c43b9c4692265177e83b860f0bda0fd43b98ba70bbe17c4495861922661d9c37e89731ff227123b9c9b7131d18fea1683b902ca079c246860f1ec50a8e09b84c505463d84863838b00b6019c9c583670806016c03280630112019c31f82c103924ff422c86330606198424685bd0ad642dc89f463f80b6018c0338f4f04fe465c3198509091a18fc525899b08d2265a31fc9b5134a3fc43b686e70c7e1a1616f89608c7f25fc4c58987130a3c544c042a38c660a8a1e7c48d0747))))) (q (q (q (ReplayFast.packedGroup 6 0x10141b94c5b9bc631b462d4de39bc607440e68df29bc7378c0eb8e1e92e710044b9533d88ca47027bdc5f508c63dea210c5fb084218aa961c3f70bf63fb42348420a1431004850511fa23e4cba7c4cf7707ee3e228a7c3ff229d256e99e82dc8c7712cc31d4659a58619644ad46af8d221abc12f53218a1615f42fc8f7ea5c7164483e4d8f828a052c0a48d8ea58704a44ad50319d2e13547104e138bc6503a6f5cb4d15720bbc5464d7380e600aa681cd031bf639dc0e58e269a07340c0ec81cf1c25340e6f581d31bb533ee2d290310b4d331e6598cfb0246340a4adccc7024232f232cc1271ae5006632c80191292256c2858950a57f39242dd46598cb24afc4a3851312894afe286851f129d196628d85270a5a2fe200cc019180a145c5fd40198a22148c60740098032084c32c8008a56b09442d2529f990e03746aa529d98f203746a742a183920a847dc40bf814202fa085c0a102154a562ce81fd0ad54a1e0b182d5022d4a0621f8118a01b02641f6432586964032184c30907360c92932c06300d60fb2069c16901a5482e09488d89c47388c1458e96902b205410c81a2a3b312b429a84caa3ab072403480cca3970244120826ea35b023c0c65195875e0ce28a2cb3b107205bc45e513d848a40547a046cb8d96163a1d2c3a50732125288ac01d003e0a42874c36f08b9436e07580d0a1a3093c0e450b78dfa1942130c07d04c200aa83fc463092d19163228f76a0d7181c3114b7d87ee2df4206505ba28a18aa82bc5eb0bca10da825c577222e4552805c5b522da12ea804c4b309fd06861cb815703413f5e39a87808d4f055c1788fbe89b3497c7eb9236859b15dc2f884ab1fe20c0479288ff0ece1db40ab87410e6a190c2ae84d900420b343534fbf810a0e5c7df4d4d89521cbc39d8d4d09793f0e95f855a9f8302bc7ca942687130e248684f9d8e3a1df424a85ad0c4d3e6e26b84d31d593e2e39586fd09863dbe142840e9ecf17f47c58fa09e3f3e742054f1583fe07c40164efb82b2025c7ed4dad82b2045a69dcdad1b4e107469d4eb7895e15aa3a5ce2505163a72014c07b0e96004c0144e8389664242733c1132501398e75484d51c49398603086cf05be0bd272ec3610ad139562b383749ca711942b14e49a22a185a6ffc0db01b231326f4c5e90bc20ada6f3c27d21193666395874121e635369d181a51a8b07941104d41a3863e9a69bc60d174e17a415d4d33894e1df43bf87810e561cb432192b49a5342440fc8ace8d4f15f48b984ab0aba4ddc9bc839d0d4d23fe29688fe8d4f021435347498b8a089a025c5f92011002603b804a800f0074004400581ba001c19f8f670e9200340028d3299e71cac2614ceb9a46321c06d8d5499a711947d04ccd80ca019c2d24c9180d201ac2d24c2d887226d421b4c258cf619b40614bdb810e016a023c077008d26de2f889b689ef13dc2f64bcb82d60c0a5e1c45708ba41e45d5c16500dd2e9e3068502974b100c08e4a5789624fda4efc06524fd26ce0ac811c936302cc0a04985a50e088a486cbc3174a2f6a105ce21039a31fa09bc20b026e06c448649738c1e032421c490d844a4b942e58226921712c48ea483f84fa3eca350ce0b194e0734723468582ba435a31bc1911f6513d623b90da898b00dc07d420b8c66082a1e6c0af2181082e525820b079a4c2429984ad062206540c9863b098a13d4201909508ba16240b28e8304d2123227ad33b1f4e1d9c01684f50c6d18ee2c8856a879b082c18883cd267513169c583b31cb90f3610584c50d0a0f3484a8461226600b45e5939c879b3e9c3b686e70ece00b41e684f589ea4f2c9e482e514ad0f3631d83cc8d0b13140168fa706c213d43b344c5a676082c18884c48ce318946fa44f58de213d44c286f105be27f496189fa89eb2ab455a92c3155513161058671026e13d425784c50d0a132c0ca819313be15ac0c8840306e215cc2ca85c30b8a44cc793846105da1164088806f0d42050404d8779815e00e2350cfa70ede1c8c0b692fd05921d7c3508a2d28764f22342c20b098a19c42578137099216f42e5856b03321a143bc80af05922e4a3bcc371027e05040ac94051756426c13f8779147607f497e468586e601ac08e8a41281119c6100828113a6044c16e46378ede1c8c4c9899113361a141e0849508c21194910899889eb18ec7d3876d0dce0f364c98991133e236c4cd83c11e2a0d244cb80251f2a20321c1c15d11920632105c20b267508ae6668e5319a6084c6f34215891647bc108c16b05b1082e5258215045600b431b813704164c242568313032a064c0c88211071e0f5479d883f0ae60f341c193730666472c83f43838c161624281842907050f364d983f513c225ca108d309062606441be8195095a16ac4858387135627842b989b314d217b48998f27058213d40ab8e5b1c4a3aa47398ce51d72010411a801f072a0cf403b83cc841708ac105802d0421082e10a8637026e082c115802d0d09082e7488ceb0426082c70581931cd518ee338863b1219242e1bc837b07aa4d6a107c90b1caa337c1078df09217242c103821319b5242e667820b1bd1085626481370c6e08ac01682150d0a242c0d389ad85c227ba485c2e1121508563428ccf042a37c2495c27f177516fe1d5848c845718dc25785bf0c7e132c1b08313032a) (ReplayFast.packedGroup 6 0x30520aac5770afa302a060cc13183215d460b40739b6631fa006c0730022009c325866b0dae00f400d81550742478c20e8fbd001a03040dc832880ef072c10980770d5d46ee30584388ebf1d7c066516181ee00ea8adc4ab0b0a136a5e1c14b029247324c6cbc306e22632637c25918dd445e3038c6d0bd93f5e186813699bb129c95d8fd719b940fe2bb9117232140962b785691efb092c2d34cf7a2c216d266cc57d201510d620190b108ee13d48368d0d086a128c81b907522f609f49ac8f6099ab12b48ad4cc5812a0632661c199039232de12682d6996b145c9ee4c3f8402068a614cfb9056d306e17f8e9c8ab749c4394412f86c604bc2ad463784fe18da3abc405214d1a8e18e84388d3f12942e98cf70ad51a4680281b28cab12dc2b741eb8eaa18b20bac62d1efa45ba002c25102d604f41818113241e0014319903e800b13347ad807104a205ac09e83030226483c24892350772123c307841702820b54165827d0512047c8128553096616448cb856f06e60df431e81c5237602cc7f180d701ea026c8fa826b084a081491783170676195400281eb0d461a943488687233e330c0ba8cb4800b331466a8cd9183632dc1ca80048cab1d5c02686550cb61a7c34381eb187e30a40bac14702e946ee41f80b2a04b09440b5813d0606044c90783b90c664ad2518c4e921a1212e812887a902749e418b47f78fee212c05480ad1025212e42580a7146146ae2bb93a2a327150484751358a82132a84cc2ef15d540a681485a905ad392e0b7943a9bcb45140c48db49bc3119489a844686cf15bc11283b306cd2fd64868bf4980b30142858515125d301649885211289251e287851d128d2dc65b89207180a149428c8bf8980b481c60284b9240e4c626d2c4b723fd367e28f830098df148c2be91fd243531ae2fd9347213243f43c180d9237531760fc822498b30f142da4c558e561adc8c984bc987b30f47278e11039a32ba61ecc5d18de076c6f24c3b9b3e30f461d8c590926315262ccde103aa316261ecc3d03b6073c635849318cd367e6d28d9f1c1e124c7024da5a35651940e68da50926392aa32cc4d092632aa8d5d1ab1c81518e2c88e829fcf16547f354618be22cba34cc69922a9517e7508e5f059e362aa2ec5d50819516e19791a8919706142514895919602a405588949197232c0538a34a2530ec48944e958b5a16c474a448782ca121a6b7c5e30bd60ad269ac32109bd32b66b78cad01b634d286fc36321be1122805c50b094e402a94fd29f1b69516613e8bdc8cff0ffc33f54579676350458254558a6618d2a29c1370c692f7684f934d04222f72a28c16b0919513e0fc856ea89b0a7418251ff86de15ba895c5e90bc20aca893c39702ae1b52615c2512255207e06b80b71855207640e883905de207a5b8cb71224e47fc5c153ed8b3e169c1d9856ea7c30db483e535f81f60afa7ecc5590b1d0fb61c383ec8d1706640c882248b8317049f641af839a005432e81af0d16194a2e6c2450b99000e0018fd89e8711641bd44fb89e613ec2f644f789e213da272c14b1e850c8e13f935f26b1001e00383228477075411d84e48cdf15ac9f0439f876e0ce20dfc16701a9030e0df866f0185095e1cf8256a8970aac06a4fc99f9200aa7a1c3971e8544161aa84ed220a0cd2a24c09100dd511e0b480cea0c7090c0ae90488cbb01fc015458f846e07a432e858e9a1b0e1c97c44e589a63434001c00320c5138627284e0a88b0d348f9543d809e0502658cf93022d26b66ed89ac8cb31964658542183ba075c70553e995160bbc55b500992f225f417789a69c4f10942158fb8954350f45ac48799e3a2a82429ca8905de2ad2407c7ff10a5202606380fe8fe31fc4404887d015621e2404c0a70152259a3f8c80f0fe202b44044dfb87fe4f4a6edc2e505be25f26eccb0315da453c5804d9ba286207a688c3b709f20ce23a2c0730e89343611d81d51fb131862c8900898bf198c003800d0645314e6298dfb1c4e07346454c5398be07540e78c5298bf376c0ed8c60918f0b740b182d68fef1fdc46380ab1121206e9f494208fff1ffc40d889898bb073c0ea8c5c98b7307c4004c3b9b36075461d4c3d83b6073c61e4c51834a466a60fc91d02de21b260ecc1f183a309c0e88d10983b34340e98c1c989f316c62f8dd9189e316c62f8dd918a1510e049803aa88323b4538891e98bf316c0ec81db039e317a627c1d3189d50de2b3838ea86b10048ad4cc7878a1262660ccc1198d50c616482b4a7a70d8c9e984449a1b07540ee8d0ca85b41042b64db39b6603746a94dd983aa07740ed8dd8a393472467152138bca484aa15c40508bd509e2bb88fea23f149488f54258432090c16e816300dd45de1c7836122ed50560fa9250a81f07e48cd9409844a022c02c540584a215aa9fec3b31ac14fde80c84fea2fb0e148be84c28dc31b8425d41bd845a06f29fac053044d4b9e1af885f23bd23362539312912f2334055889690bf0234043835e90ab215442f88609e6b183415d47718ee20d8c79a85d925cd1dc61b18770a7e712cc2b553db8c024f6a9f7ce271ab20a2c7504d4d84a635329f0c44f06f54f2615982b702ce465c06753a788ba47dc22b539da17e492a9ccc1f505b94d6e9f084c2a67f0dbc91952578a4a495a108c1650421378e13f935898db)) (q (ReplayFast.packedGroup 6 0x28b47f88e670ece1c3c573879f0f3a2b744fd82e51322533c17682f305e223ec2268ae491f70b947f8876d0c861d9c395857724ea4ae447d8ef2889b07e456782db05ae0d8408285eb089211347c9846115b6277482b54cd95c22bac53f8a2d299a52ac733c1130bee3fc43b3874115ce27ec1728991299e0bb473382db06c207940fc8feb15c9533e7f887651e460c0492f90d90ae62b8c7418ae4a99b52ac7f8876715ba2b644fd83f91f15532e02a813c935706644d554c9862a01544d94d4d8aee35328efc1810276477c07e50998b36167403746ed8dda29fa74bc181028204ec33091df01f51bb684c8aaa875f166c37683af20f9141e283907c9a3b0ffc6774b6f8a362dba466c3ff11990c9e6a98c7f1d3e3a6c68e8e9700260c9a7a6c0651e99061e033806b030d26ce86088ef936604fa46ec8ef035a237287ad0f511ed531e08180ff02f60352a62c1f70add10f60b3843ca987088411294c1811609baa5fc5e728ed4e860b193a0a97b1d0439b53b1820a4ec439454bb958e0ad2a5cc4b721210fce23183f2a96f229ca5ac2e713f552ce97c845a8a0f3d7c28354b18a3e41faa57c5d9097533be0d5851119dd52b602a82249a9b190c6a685b6a9572b9c28f8ae89263149c2868930a19b0d8c86650e9a1d20dbc16a8654959f07e4567944e9ccf399c9a654a982263e1aa53c5eb269909b65d6826ca94b0ee481954a38a9e132aa50c4b70bd9402e1e2900a8eb31d6462c49b393660502a4fc1590262061a96bc055044a526c132826711ee04fc92e83d528320dac92ac1f51365493604a924ca297071492a4a59a5ae14ac52c501981324062620d14b260523ee7df85b482e73aa471284d71d89005e00b817282f331046448493190905de0db851711f5017e0bc805f02ed527628891b6a023404468b4ee3857617ac21c4ed1887e0dca719cee31c661354768549b80aa089aa48c41d1a9d1d2e3a58d549c4715cc67b4d5b9c46356a779c51f0bee19aa6aec5750b693326779841d1ad92fee0eb8c6896f352446ae4b73815e03ea524c4a70a1612ea4a8c5eb04020b72447c1f921560b6c2f4827d02d61dd484848819102223c4b549498806046249ac93512922fec2948b78929314742888b72926b24d44a4850f12a1235e2f485e50bd615e67dc8502877f15e41df85b491a7104c7b1412789620644265412391a6049c0918d0091a732cc0908cc891a3234c468846f11ad011e0918046947b294c51e8a48a9331984a4bc191044d260e16f898298bf3d7c83e487d85ce21f2005d017062d001e62f800b000d525622783b106e5524e1778abca9233b7420e8ecc92b324942be857512b144962fa91249d273b142d88e728b6716cc2d68e92a33b2d048ce8b54a91f0c3475b83749fe703a47f980ce82ab4ac40368154a91b227c81253d3895615d49e9545d8dfa5172a45d44f07664242628c25318a15226463877483d308cc0f4542f896e50ba96dc1f90445441e2a1906a9cab0ecc72a426182c60b4c08b4001845a01f4000826094bb018c03583f0897f129c0d584be947b29742378a3ca10b441c5f34b6388ca118c5b14f59a5b6421477c4b7192ae425251bca371eb1151e5b885471d85521e1249404a90705740c5481786e2520a3fdc8950ff602b440b54859e0a16bc74453d9a7b20bfaa41c47908b5055604c83f08183055406054818a82295aa3fc5e50bd213faa3ec057071d51ee28791b6a8f30dbc83e54778666141a25fc511097d51d60fb84b7034551ce847830d0a9d51c62fc84650c5551be0768188a8db25cc4da90a0a8d70f142dd5469875a0fc2a33c08f006d519613f93e9896e465a9eec537202d233e6fb8e7303963892407c2c101f91ffe3ff880f119e029c51c536ba6d6149c2988ae0a6d74dac48f4a37936a31f244fc59d20f92146428889e912f00fc221839d08e9214645e82ef113500ae19d802a9033100424447fd8ffa225c05480a7146d1ff642887fd015a20626e7c07b0a0936c6791912e9a8734146ff8d429b5336c46d485af1b9d36c62d985ad1b614e8e2f48c28a6b32c242c28b0aa68f27f417388a8a6530d3426553198582206a94ad3e916894a462f285eb227d107e1ff846f083d49ce234864095970bbc7f64a3f947e0b7c5654aa9953a180c554515b88de2cea5f1c90d17c52e5e1e583c3172d0ca604b832899bb17e48ad49e18a1633724a3c515128d232e2fd9346893b057c24e414f8bce2782023c14f008d19761a1865c87cb0f9446549ad840a26b2938c4b5252935ce0088d7287130e9c1c451df82c204728eec08d23bd200e1408802842b0ec410a4f81877247725b4c60524e52d962fd8f8084af007c12b45578aa6155a444c52511112d865b08b6908d22d921f5c34b07d5471e2008f95238d121e2298486817f053405f48a18a9622842a8401d803a054c333520787160c521f6c3a707d9197600a81db0cb93d762298f5c9f97178c7e551fd8b2e0cb499451e3849a072288cc691044d41fe948861a9e4311a48d946398c72199a1f9c3f31e413ef623291b29b6718148d48191202d30667ff812520fd078e28d81b703c5305e018804f0135305619c835e981f029485c4c0b838a068a36bc2730eb91abe2be8d33257519ae88c86168743129c9ed4329875a30aa0dcc53d1ea905560aa8c0f0b0a) (q (ReplayFast.packedGroup 6 0x1424534819129ba4cd25b7c27f095a24ac1888509026e03245b780b525ca452c2cc8baf01f600dc031904311912ebe0ae904327fd2dbe064860d158f071415d4a9780ba026a210c3f708d210848718a97014a02e48dc4a3b83f245c250ad1f920ea36b408049c784fa4d848074003800625f400189878a1a149c490497d967a146c48f484b90960b8c174897c92830664498c191044124be6b78fb8911342145ec485da3f20ec432f4855880a261a37cc889126222245b7892e8d072854080465f88064e9a278c0630cbd13be63f81db1be90f4601688ee86cb100c2f6400380064dac8ce86130d0621541e8816b06ca1be21e8c1c50a1213c49b5800309de21541e8815d069e506c2098de287a325048ce936b09de000c42a86f90b2e18cc2c88599060609f41e88b71023221724b9c0fb0536040a42ec85d05b925068ce936b09de215437c85990b2e0f9c194905512820a6479d810092831424278834b26d524f625a914a90ab4dac00184ef0c26467434185090df224f40628855038a34da49ed19d26d6000c309868309de1be42e185970c6616442cc850900de00c41af8d1110aa378c13f8e13127a2e949eb94f4927b0b5c1e8885d83ea437242acd1104fe3cd2277c1c509de46749b580030c261a0c42a82c90a12270c90a44efa33a18349b580030c261a0c37c85970b3221541648d1109de2174464905511a309fc15b485d84fa4f2242ac1c50c260b24306827f05651be60e294e68d0725cc20082c926621a0c2cc863326c51a0e20093310a12071490043658b2e1be2001c1c506ca1a0c0b58509233a4daca6c8003056a1be6319848c8d970f641f3806e8d2f1644259909121b913de85e877c86cb07141b244f387ea102c92243d1805a4bf403786db182d0e762348b2286cb467430685090c660e7427b868305da0d941e884f286cb0bb48ce936b00060ad4284836509e713cc2e843d185da1424121930d29561a5a1b2c2ed1ff64c341b28a3d10ba0f4405280ad274217bc4684683a6d6000c15a94f30a1218643b2870729e2108c6f144f7a33a1424319839d0c1a31844ab84f705da0be434192330d2e15cc79392c88d2f318427f85e729b51a0e9b580030a120bb415a94f30d0614042b986191e4e1d9c4a086fd1eee24f42938bb28d071a0c9b5800304fa0ad420390648d0714248ce860d18c24daca6c82fb0ba21b6ca7090dc89ef1424306827d26d6000c15a839d29e6487c15d80ef0c320d7ca7287650e0e419421194f0873b46749b5850929b20f9c1ce82ed0612539c279c57329f50f46a7986190ece1bf41b2885d21e253c21cec27f26d64674284860d07ce000ca6c82bb018a01bc2cc94e2856b1424154c32f019231f4a684003a6d618348ce850907a209fca6f86130552000ca28860d29d10aa6279936b065e0ad42f582a923750ad69b5832f09e6000ca6f860d0a120e7427e86830c1a184c16482b5241e101427b4683884e13da1cec4f3233a1a0c284839d26d51a0e9b584f3038e000c306919d0c260f9c03780cb02d650c2279c00329be184c2799451091a05a49a444f38a124dac19784f1896a2e9a001d36b0c1a4674284800307a30f642cb832d29b20e7427e4003838a000a1cec4f309e20d7c7b885d08007184ca7b82c900063ae4760919d26d60cec30684cd0b560a242848e25073a13fc2cc89c504fa4a4472d919f0d2e1be41e88db527fe0ac40ad8a3a873b18342f4912b13860ada184c2f929fd000e9b5919d0c1a142400184b30b220d2c27e423785f60b62001d19d29ee53cca6f86130c321d9c37e82c91d824dac1f383dd067618342d594fd046e000c0e3819900de396c1848d111d520e741548d55083a53c21cec61305923b042f683f51e5e3624a598a3d25d2215475989c7088621745d743098a123b1427e92971d66156412bcff51415000e1f383dd06761834266850909fe2e9c71285990b8e0d4c94b806f1ce6321c40d8eb3028601f4116839d000508de26685e925f23acc1ce8257033213cc2788e5b1d523b1411b85590d960c2212bc60d099a0acc15b8e25158e059c3418d891ff6426c76281511ce6095c72d54fd8c1a53f40e394bb29ff0bec03754fd84fa0acc15b82f920a953de0e294f6a9f73c9c98654f982824372a7bd36b065e142496c8ba6a9eb4904a7654f38bea53c648c8527162d53be4948527168953b64768527140d25065e48527128153ae242848d02ca1172a74c2c9288e0ad2a5dc27d2975539e30694e58a12538e25a84fea9c30bec36d802ca9bf18cc8ce53638802537c1649362a9bf13e427891bb01960aa45dd8fe4a6c71424a6f816b060612d49b152018a0251fc90054df8c1a0acc158842d242553762f38429174d536e22b845912ae297aa6cc597065a1402a6bd055020153562018f62a99b05ac037519da99a147c309919c88fb02bc0a04185830a30aa1ebc0c90a1240ac19785e725ba2e9c23f847d038e01bc1eb8031251d2b4e53182df15a5108e30683f50bce17ac5d382bb063a02e421154bba9760b62a69c27d05b22b1c15d54d1838a2e9aa66d4cd1681533e176926a9f3b11a487886fd1f395336296891ea95715cc793527585ce281a779c60d09fe2e9c19685a492e70cbc4b94e9585da1a7a733ce931d7123ee74a8f06889b52dc57094ab299a2b845758a7f0bee) (ReplayFast.packedGroup 6 0xc9c0a1c5c502850c9e00182b50a12000441e893312fa08ec17f861305820c3c4428df51d36133475183270a0238840e791a31f9e192c1a7865d18fd0c9e00182b50a12000441e893312fa08ec17f861305820c3c4428e9b1d460e642e882671432133410285ab03321a2ca568e57096a32142c7806b065a156406a84fd1d32178c1bc92fb1f26116401986a909de0c9a11dc2190b8a260210cc5090ba209944f3823b29b2086436d423b945e066498e41439d3608142d58e6f12820214710822d16bd01e674d8509067617449938ea304ca099c4518191065a0e640378ce11c42050c03c823b069e31fa4bec97d126620f418794f492fb2ee42e28933107a0c2c28482b51772279c133883d16de25f436d4bb9856a24cc41e830f17720c2c001869103ea016499c92509773260415a49e78bd617947dc947e800320f415a8933000614240008a190b9e170c4a08bb88003173c499883d061e0f741f389e700012d7e0e98f6a93cf016434840018006279c15a82ff126620f418788850c260b0473783dd07ce13342d5833b1bea0764737820521fe089c0cc91fb000238824f3c83d12660ad4001850913ce28642e18b5f03222ee6192850096bf173c4c049e7856a20f42e783e707ba07d487f4933983620f45af82b507ba0c34a0c800313ce000c30982c11265279e14089571eba279a444cbb9111128be0cc819b118d0866463810f043228bc896813c990b14242e882b50db6133410285ab000606640cd88c706ea221417f8e9b1d323a8c72b83991fb1306e28482b5175f295c18c4001800231fa55cc2df15712dde1a9932696bf0ad441e948116bd2dbea6c80590d15045608a8b6f08b617ac1084b6f822a11725afd29b05ce53b2521c6db042e231a51ac95708b528be284883b28fe0b624f3c21121ad261e2848a5685270a4c494497d83ea231a499c003110a306a445c32f111617ac0638211087521a62fb89e68d271a4ca2442b58c660ad495b8a2e856b18cc15a43d7930e25f215ac2b50a3624cc43482e510d50ad61eb82b4945f0f5c517851b056928667ca89f493ef3e5405794c693eb182c197896b8802413a1ebc63307ae25a6016888c921705ac0b3843a9133242c4fa82e112d522366ed89ad12c1222e305832f20592216a7780030526149c94a487f8c160cbc63e850290fb3e9c59043d7907a14241eb830f26120644440888b10fa25d44b38d4112d121f643e82e7110a350443f488b85ca0ba444688991a82222a440c60b28b50f5e1eb88810a4e236a1ebc2e511020ba495242b5856a0f5a4e8c0890445270e305898988024e1a157d147055d1dde3bb8c8506823a9a41ec9891079262e1428fb493134dac309813712da14c4a5b496d91da0b9c436493385d2236a485c2df05ca2622448c4071ec5220e2569372907b20f42958b6e87cb10041f2483d96de14c449245998aee3b1228cc27d27050f5e4b682e105d227dc0168890856b0b9416f82e7131600b44414003856a000c1eb8599061e14622ccc2b507ae16640018807895a1834284830f26e91666001830f080214641f2c4ad08a10f5e15a83e512660ad41f280030a6214b41eb8a19146a29d4793859887af000c15a83e507ae14c4296883d1e4e2c349b78807112702ac7da4807900e3504433483d96be20f45c280ab0be23ed22cccd4114850f5e1f2852d056a0f5c9b78003095a14b422883f511262c321ebc599056a000c1eb850920aa405a1f2c2b51e5e184c1f282c9175e000c7ef82b507ca09fc18684ad0c1a14240938ef305660adc48589c287cb000c2848a57056a2ebc7ef90850b32000c13f830d095a18342848193024e452c4e891a9069641941f294950c7e4ad45bb43e587ca128c0768c2b057542162cc8003056a09fc18684ad0c1a1424093914b13a23bcc8d482b30c7e0d2c832818506e6113c25150558a1212b4306819503260c4c093914b13a246a49b9900f04a241040c29065084a44e27efc2b51fbd3bce30681c522963bcc12882b29fbf2dbc79ac52b12493cbe492851312412dde16b8a2e926714b428d8b4890b3019403683ee8a3314643098fdf1266146c5bb45198a6214ac28c894e900f216429688069e4f1834284832f038a46a25d7c003095a14242654b6f922614b457341c7838e16924e8c4ad0c1a049c8a583b72351166615a8ad089e73334a3442b58c66166427982b500062dbc18685091e4e12bc5d7863f03263dd42b5811313a12ebea408bae9e4f13cc15a800316de52040168baf945e376c992490b8c1e142425785ed0c7e064c63683b30ad516660018b6f061a0c3c48544f380062dbca4090dc856b0ad4001860d261209fc30982c9175e108e0e289c4856b2dbc00182b50a1213cc52b800304fe29a45b7800323fa12b4984830f061a14240c981272296101c31d859906ea00b47938a4b0be23e9c3b2870708462f465e88a009e4f514452f845a97b30d3c0c891a889e7000c5b784ad061e11449648fa70ece1bf42794b6f96de184c5ec80029b5b17a46d64e5b990e348c06f8db49b5b06542654bed88c62fb269bc0ff28ce03f2688c12705752f6609b8bd8982f09041504bd9a96e14c428c892087c30f841ea806e96df2dbc00184ad0c1a14249ba4bb380ce01ac0c54b6f8c26000c2568b6f062610042284b6fa61209fc5b78baf8c1a)))) (q (q (ReplayFast.packedGroup 6 0x33ca096ce9b13c5038e09680e304c7491c4f141e3a442452423c938a825b038c0008903025a186c3b28f230eda190c54887990f2e278c54a926d0aee4ed49c4822f02ae16d412e83971cc104b60718613058e0004096912b151504b648189e3095206ac10640e3825a038c8b7412d81c643740f180e3055e000430982630bee18543b786750eda1cd430982c712da02dc65a84ef0586224c17389ff13f602a401280e5184204b480e8cb2912722ac449888684c70b1c4b6830f14b20b9c13189fa94b3098c45342eb895a50d20f1c1e31dee038e07182eb107b2034172881085d7038c17580010bee18543b68735100232d441882af0c260b1c41c8577276a094c76185371046296441284c92935166624c8f7902961a02175c0e303c620d2071ce4b01c6078c17589e50b322b040718e4b05d623b42ccc5f705ca26549118fb7111a265c89d899885d700042cc883d040a047c2fb86150eca3c8c3b686430f2623b43c88a1124da15dc9da938905de0bc42da825d224e0baa41ec59903c628322ccc61303c60abc72580e3000217dc30a876d0e6a0b1c41e901f196a1664449826315b1224e2fb8892a05b01544d8459985862d342cf8598a03f17dc30a87651e461db4321902c907b17dc586883d203e44ec5af514584b2265a89cc8f70c73526c92694ac858714dc52b4263804a098a071c1e3055e0b0c08f80010bee18543b28f230eda190c81680e30c722b064b09427142118e63c88793040a0c3c4fd8a11077e49b49da82f105e60bbc12e863881c700041578613058e078c17280e3111a270c5fe899681c70b7c0f182af058600042fb86150eda190c0718ac1061e15dc55585b507860c4455640e3855e184c16381e3058600042fb86150eda1cd432187651e4640b465a876f0cea1afc18889c301c606c46fb40e384ea17dc0d2828501c602ec5908b1915de15dc9ee8a5915b540b63c4878b11da0b940d089288587000430982c716be0b0c4e1c30f1386153c7614e4b83c62b42071c0e3039a0a426acc5511ab10abe0f180010bee18543b6873513162d0448f8cb5167a0abc4178613058e392c5fe8b169c9727d49ab498b800249a2157c98b160d078e89c902d0002452c0f142638072321a0f1c63321ba098c01c81a5040a17dc30a87670d6e184c163896d055e4c0c0f1869ba51a4912157c189110e281440889fb02de46ba0f1c5ab05be0b9ca5b87f3004a0c44645853303c5098e0c485f70c2a1db439a8613058e4c2413180b71a4636d43fb8c5b036e33748a2426393e217dc30a896d261208142d5876f0e460b2c18881e3110e281440889fb1c9627f20f1c5f70c2a1dbc391876d0e6a1a6c173934709de4964a5b87f3036e3374320943b004a0abc0a5817104c6078a8b7c7f305ce20428a5c001205a15043099147858e3b0a89cd02d0c260004163912b826e42de2a08ec2a05b184c163902d000217dc30a87670e56050c8aa8633031241944438811140a05bc6da506585ce4bd2816c0010bee18543b3872b20ca184c163902d24d2262c583912b216e2bd2895c82f123e0c2c02a8ae10072009464585cb223142de93485f70c2a18cc5988b45105e247c3b686e714f642dc5709125804a50a285bc7651e461d9c3a08a19167a42161409382a0cb4cdc8aa8a7194e251040d48960a0ab41545008f7713fd41560d58285122e43c448c502d800241544148811105e40b440050558c260b1c00080d1257a49a458b502d8356449244ad16f044106862bb93b524da4e240d085b4909f2bb41b18b028ff71fec44a884e9abb0f2c6ae501f906a3edc5954fdf957228224c5c0010bee18543b386b7105e281c13a80ab13160a1a7ecc04f00dd20f641e8b0c9f9f28047b5c2e711593cbe0fa91a696ef485c598496992d243721aec35d16ed24d62568a36889b184c22646f98df224d2554c5f51551107e2fd841e8d5f17e4357466f876219ba793c537255d220629b8880893b104c05942a7812e12720dfc2a7037d01de116807686cf0d9c2b54ef382ce512a699c5231a6536ce29a8db2931b10144c646af8a461aba658cba519610b3628d82cc9d4f2c2c41990b716353a6e17289789d33221c408816f1409395e3f982e9101921764ca82e91155197e32f837500d6045c42e4b6f8bda104c18949f38232435a4c1c18110e500065b7850914ae00044f2852d0c93192447645b38b6652124b3c98312ce0b844f9498385ca260a6a0d3651411321680f82d698373e4c25a85e3069e140a161c0d105852ff606892bc9773346c0b6849708c249ea5b7c00123392d7e5668a0c94f72adc517c2df140d25f658b90f1160d24ce016889891b32c348788b1c914715dc46548858262128a439c80f220604ea161c613058620d495e8b1c907b28349118b1c8d531aa4289852d10e51d8e0fa81a28d5321dc28d88d88cbb15dc3b1458f8aee2ff2277ca0905ce22d215ac8c712920b7211dc27514f5086628f8ef6828749d44594079875a1692000c933107a0c3c1eb82b5000224cc41e830f099a000c30982c100f2086444282ff0285086603c8933056a20f4187823b0006171410c83999eea0c9e0b1877484331a4410d925080f308ec499897d056a00043098003058220f41878219110a0bfc03c423b926625f415a80010c26000c160883d061e133411d888505fe) (ReplayFast.packedGroup 6 0x103200bc38521ba038c00b8385077e1a0e2fb8001149627942bd86168cbf12ac2c293da877f18cc00b4385870a005c2fb8001268e262c0a183bf296e18543b686430c662b021dfc2c30c6617dc30b876d0e6a0efa1c2c0170cbe03e42fb80e30002184c3cf8385026e185c00087670dfa1d0422086830af62c447fc8b2e8d072c347fc8b2a8af71d94791876d0c861a0a220d06d08ee1014427929725d90e162fb86330586185c3b38765070a1d0479189fd15fe2bec57b884f22e64ccc13a8af108821b721c2c6330ece1db43b287410c863c8c427857b115e0e14341c5770d064cca1c2ca0d16560e145a448af965e2d5c9be8b4c909f44ec8368b5f277e3f7a3cfc01701c600042fb863326562d145a086170aee1db479286430d071184977465f802e03e40718f950bee00049a392c924d2050c18794b70c663bdc7248a328af71d9c3a08f95109e1e7a1c2c4ab07f24c4a092cb65026d005e4b485f7000218543b787230ece1bf43788bb9040a15ec07180d7268e3514a5b925b287604949228017082104969a394b724b60f04309865f02da4d1c071861305823ae434193b725a63acc6c48363024a22ba00bc641078250ec1c2812b002d197e31a865f282a295c0fa8dd9a672172c87f4d45977217dc00086150eda1cd42bd861305862d941df4cb393fa0b7c5564c19a602280a5dccbb90af5005e0a580169773184c5b8c6351437520409b479f961249dc588457b92d203e42fb80e300021e7c2bd8143273a49122bdc0d70bee18543b787230eda190c08f926916621ecc3d88b0715ea281c53d8a1b1682316466383c5257e0e942bd4a1b8bee18543b787230ece1d0437e86b7081a02945dc8b2514362d12206d303081a3e440d283f50bb22c9442a911d269a12041b086db1a8a15823cfc0e301f23e543cf4b65858242da52cc66120e2089a4bec54f14ad21ce0f28f58901f02bc4c1465d815e21ca07cc0f9000219744be43bf94b20b9c1df8a0c8cbb197440780f900020c3ca5b83110bee185c3b68643268e2b069648ef7146715dc8b149c387fe2b7232ec633146603e407180d700022b044e18a05140227ec50683cb0cba28424e1c5f70c2a1d9435f8275222a18543b787230eda190ca5b82e724b222b43c389c311712b06000897d158200042fb861516ca281450089fb110e1dbc39187670e1e0b8c60c89ef14062dc42308641062227f25b2c0010bee18543b78723296e0b9c92c9241115a2d9418888a896cb00041e086411ef611845b888ae958300042fb86150ece1caca5b932f0285296643688b9196a22d22ccc5f70b3128ce07c8001101e0c3c4bec5f70c2a1d9c4be8a010c8a27fa4bed243217a3daa439c28103ea493a407c0f90f3f17dc00085998c2a1d9c395919102850efe4768cb51411078e0c088f7062903e60f180e30bee000430b87670eca1adc37e87411e460efc2cc879f101e060409d86fd01f2223468d8dd881f3440c30980f8901f17dc0528fb48f3f06043098873014a43c450082df26062ac40d293dd1642421458c4599898a17dc30b876d0e6a184c5808599026e1e7c58640f9a87a00dc07c479f93fe27a416f8aaf16224e7c230846f24f62c0a2ccc4c514b227a2262c181015e0c3c09d9103273613121dfc1e301c6060400085f70c2e1d9c395870f077e166409d91030c26203a2ccc5f70c2e1d9c37e872b014a1e7a1dfc1811f2602bc86083f5028204ec0829191164a3cb42238af508c20e349d741e383c617dc00086150ece1bf41df8b051eee2c521dfcac112fa00042fb81e30c2a1dbc39187650d7e1db4321811f01c6035c3098b65026e28cc2ee83f7222a1ea456d8b1d077e0f2c65985b48af715ec2cc4cb38b7615ec24c8599810216625b2c11f0c262c043d387a515b204dc4e18b0c9583078c5608b05162a00046594ac192fa0c344be81e3158200042fb86150ede1c8c3b386fd12d22d946598a0105be2ac45dc8dd9a30e102a659c5f7238618525b2c76f0e461d9c3878b0113fe0b7c5578bb91606118c6ec4ac1800217dc30a876d0e6a02944b48fb514b3520452b8b0d122e14dc65a8b0892fb17dc0f1800126562c1c8e28b168f3f25f482a91548f3b100c98591f883c7038c05785f70002184c30a87670eca1c3c35f8f9321824cac52c879f026e0c444b4879d0362281413a82df03c62ad23cfc0e30bee000430a87670e1e02bc860932b14b21e7c5984a5986160c3c57a8b31162e4574592479f8c26514c07185f7000218543b78723015e1e7c4c58b1712662d1423490f48f3f17dc00086150ede1c8c3b3870f015e1e7c4c58b17168a49cc57a479f95b62b5c57584692182453c56e479d8bee18543b787230eda190c3b386f1023e035c3ce879f0f462bbc3d08afb13870efc1e586c70b6a16ec24c846b13851e7e057943b260a05b40a0804507091e763ce879f15ce2b5c9828cc718b248a42dd814b074a270e2bd8fcc91270b945004797940219d6172899683c717ac79781f5036a4c1c16b40e381c62a3c071883303c6038c91f41e38f2e038c30982c70cea2cfc50580010bee18543b386131fea078c5858ea71f6e2ca489d863483c700042fb86150eca1c1c3098ad11386078c5a98b1b16ca2ca23cbc0e30002184c163867522562cfa33ac0e3000217dc30a8a0b12461d9c00082af8356)) (q (ReplayFast.packedGroup 6 0x43727bdc205211e12e419d835706b60b0421a8df71c4a3ae40d78c869d5f0a047574f17820603fc0ad80d48e7f1cfc62c83611e2d3de60cc81c129853d860fb89be9eb33cfc8544f178ae642a2789c24304dd3bfea0981409d9744d409b4eafa11e10d461f4ead83324e326fac509211e0002105c20b1be93a9e6298f711a053a6e2c8863b25c6066479f850092bb149c28f895c9c37075470d4e6da5621154a0c4e6183ee0d9a4d2c9a5124d394e81d8f710445392e42c92b09c933d84801856c8a0f12cc28349a5934a2d52715c36d00dd38a68ca839f0ad937fe57e8b5106c62cb26ccc53b0ba136262ba83631f85352648f907f122d35161b18d44934b09644d246778a6e19da6a2d173297a32d26a1c435024d331e187854e9703105418785e729451d663ac8cc6957f2e0487748bb91760b8c55f4cf78c7a0e3a617c251185d33c62f085e3290e30ba461c3cb0786230a611ccf1184533d60fb8b64993b0dcc2b64c2f94be2f2c22c4c0f87724092429c85316752fee2c88bf589664a22562cac50b0a36643be4b6196c226925f1c4b706c92d4e41b8b5311752f7e25781a29773277486b816705b12e7e0c98b9585ae231c18248fb91f63c4a3dbcf61200615a235bc7b70d6e309a5becb7d13492026404818a970b2ecc9684b8191de016c031811c96fb0b8455f4b7582ba46b25b8c06d23112db626984d11c552dae03280670b4d0bbe5908a8505de2ac25b2d40904412d8ea088b108daf3c5c36b4b6185d222ea5a9c16f16712b065508e9c94df3b54647833f1d9926ae19b89b520ad262e274856a93073ff45ef443d8bca17ac0b5843c925b0ec42b6458f8aea163a486c90d17ea2f8c2318bd691d3118c5ca48df9d1a39040e58e04915f10a415b4885a0063db2427c3f90d651dde4da83350eee10da1f5c09907d5203e2218c9c8f6f350c06f80dd19e91e7e7b0900321511e161b990248eef01ac06646d797062d6c1e28b6a8d6f37fc61746ad8b224b8c4d5863a886b06645188eb681f310d407c468d91d2238446f877311d51a1e31d8eb70a991a0e75491d1190d1a069f6856a8cef3d7c27390a88cb712dc2b5464f9ba6329c06e8d6a8b7716ec3278c5703a237c22ddce1b17f6377a2d9c5b303a240422d9cd0f01b635222bdd43f16c22d8c5b64435a40a10d22acc5e70bc64d0a2aacf131cda156477f44418eee1102262c57719ed11de18883e888cf16cc7888e910b623c0a220cc8b1d7a0cfc7564435a5462e121e3c3c1173d0e8e03686ac870b025c1f74263838a4f220f1ceaf1c521354765412588d21aba072c4990cee039207ccb751701038e25883a280eb016c86489bb0945017e858906d09ea11dc21a8d0d1109013605781e2802f005c5478017025a005c131812501c6124406b818101f201541be811f040a184c1608db519ca01d4026865b0d0e017a07cc01708ce03e40008385058629fc30d876d0c862a045488a3315290e1600b8467024a0e140008a4f0c2e1d9c3a08441078e4e5a233c63302490f1e5408363150d0e161c28125002e038c00082630c264e4c30b87670dfa260c0528a8321e22a121dfcf9509890e962f8932a870b038c00b812504c6184c7ca880e824b005c13180f90c262dc44b440f9802e038c0008a8b13c6491c83f8a831f2a4e4c995401781f2005c9e540f981f2005c91f40f9802e03e409280e31f2a2c2c2fb80011416185c3b38ff50dfa44ec7fc8b2885e71d9c178c72b295e3e2a07cc0f915a108c61e28c59198e48a42dd83a50462052c7e64125802e2c6c0928b3501c6000430982f1098a2c2c5a98b7d014a260a178c0171636049459a85f701c600043098b3f101e4e745854125802e03e45a787b90f6e047c2fb80e301ae000430a876d0ede190c391812515f2470c585801701f22d3c00085f70c2a1dbc39180e3015e0c2c47b8ae502da24b2092ccc7078a48a462c814b0b76119c1188fcc81f317dc00b86130002038c07c8f9516164e740928b3e81f3005c58d8633002e17dc0718001166a185407c8af905e2470c58542f18bee000430a876f0e4602bc47b8b5302da42ca07cc01700022cd43dc87b7023e038c06b8b530bee18543b787230eca3c8c2348fed11964d5424b82f305e20e941e38680802f005c86e8017070a038c341868c802f03e400b8385077e0c442aa8ad10bee000430b87651e461db432187670e821bf477b9245259215dc99990d90cd6424c2da82f305e202141cb857b1ff210322bdc491082e10fc23a878505ce1e422aac0e301f2005c1df838500021a3402a81810282029418885f70c2e1adc2bd913b0aa915ee2fb86170ece1bf436b857b1f222cba36bcf9116551ade586857b16211a3630983850c6916660bf943c877f0e1400083bf0bee050c77b86170eda3534964455596be15ec98643bf81c603e400085f7077e15542cc932b23da2c922ccc2811e6115562fb932b14f50efe7ca934f160d0e161c2863312d10e16319838501f2005c2fb80010622184c7eb925b248a18543b387651e4627c41df92c9081a3e341fc933d1ca6155436b440da552280a1dfc40525920efc79284610aae115a1dfc58514de13ba1c2c00101c603e400b85990bee3e541c2932b164a47b4583438590aa1a3436d949b034a17dc30b87670e561adc37e874122aa281c5838a7b181e) (q (ReplayFast.packedGroup 6 0x2fc41e38b82a2bb44fc5b250a7a14e0dbc6075135a13213fa899c5f1262d29c625c8a70a1cb42642b54ff5a542282a7c7c65b0ade0ecc6154f8b8c1a0cbc25a81c50a05174e2e990e49cc30c2ca364697815e0f347c985e70d2e39824aed3f31fea15ba2ccc0af0b3123be036825128ed1d160578f951f1511e63a284790432005c25c86910b8a50ba348c0550d22526a356c4b30d591d1600b8479111a1d1425985911d9d1d1625c81b3002e42f414091e316b9133e140914a86ff133c172837e88f32b4400b82190c2611e402a8745058e3e3c1ed941922f20c2c1b789b1016623ba3a2c017043211e456886130972035c0c082c11f1e1d14a1783db09463b0c2b9846122662572477d13511dd3e3e30984b90aa24b2c76144798c2611e4163826b09723e3c761855106b606cc6fb901f288115a61c9864888f3184c25c8479061615a223ccad10c2612e423c83db0ad31544965942288f3086400b8ad10302128c23c861309720b040d98f8f1d8637dc30d85490ece12cc37e856905fe477c74e80a516c63e449e3514b84022e522b4d0bd246a3b3a23dc38f0ad215bc028922a88f30dbc23c847b071e014403784b72919303e6078568a27707dca56513583f24b6c89692508e8b0154102837d0aa20cec1ad8ce50e8a321a6cfce310bce367a7c7c5270a3e184c25c8f8f099d38ae2598e2aa25708043404ecf840215aa715d0991c5538c61b7934c9c5715ac2b48f151c55367e1b791bf267e044c08a94a48d2f4f8c477821b27bd08c63b787230eda190c3b386f1211208c213bcecf09ae38c210cc277043227c400b869704ee14342774277802e09dc6cf89f0981b07e48cd8c5d050249445b88c0c9b3f4b2486e8ef7222a367c1769126a22b43742b9857d1d0613ba13bd0dd0c6609dc88a89f124b2005c89382ed2592473423292a8a24f0a048465115a476185c3b28f2313e24b245028017140633344f14277802e09dc86e89f913e143a60fc8b94a17b08049284e5d8ae63a0a6d8d33d1cba45d24fcc36f289e2b3c2f390e8917b07e4741859d172921de8798db10e5109de43b82e713f221dc1739115142108ee13b823a90ef22f41d281a510ee000485e4877874a06947f491150a3e149c43b88b521ba518c4f85115874a069485ecff1216f33cc3b34f8d85022d721d2c263074a050a6fdc46f1bf50e964f890dd1f1a000ca07923f074a4b2274bc4b308a130fe2be83a097d7129c5f54bfb877a3a5a1d0c51107412d7625b8c3e955312d45ae48978a762fea337c417155113962f3866e884317ec210415182a2225a041c08309c92f661ad8bd89e4317ec7904e9788c22102606c08b284927568c891b7181925764ae89d499a708442464ccd99a64cf417685731a510da6a3d8368970315f48b149d5980e14b44a5437f86fe147c9d4437f91c614b44ea43698c820f04997846508d20dfc1b4834490e306ac4b847f18fe20ba443843bf86e2255a131c613077e06bc5c084ad27ba4c24666827f04c642dc7f090bd0c6a02bc74b50bd877e06bc5c090b713e1098e30684ad0592098a4ddc26f1376482285bc4ad03ea2d727fec4ad1fc23ff2666c1af27ba0c4a5c0cccd077e06bc5c0861305921834256827f04c53336666888c9fc3100c2284ccd877e06bc2568b81199a3d84306827d06ca43744b480af1f17060485e4f619f2a4372666c3bf035e12b413f81c5187e2232663c067199a52fa5c0c1af077e37d430d87670dfa44541fa8a6904fa22320d7c613035e18d45c094810c2606bc31a81af1702464c4b44b818c2606bca298f8a835f06bc18786131f1618cc0d78b810c2637d485b4b81815e2e020d7cfe10c2618cc18983bf198e49e4102833b09720d6c1ab82c91bee321c75c81af1ef23892663cfe114ae3e2c663863306263d846fa8357275e11845af930d273e095a7f0c88d1ec3331c1df8df50c663d8413e876389623de43b14f6184fa292c30d87651e461d9c3a093cb27063502663c4af211e3e2c3098ecb198e3e2c7b0888d0c263e2c2578ecb1bea0efc91791270c361d9c37e8fe0a24f48bc13e861b0ece1bf4257860f0bda0fd488ac40b13d143d68b191671cbb15cc72e4fe1949627a44f28d411ff23ddc96a8fe1162542f603a8140a16f153c1648ec2a16b473496450559ff608827c5c3bf1f1637d430d87670eca1d04791923f259227c428c84ee9f7752542b44f7b80da3eea757c5e72745302e5ed810296bb09fc60541c183821a0221ac60f16ba42d21dfc01720223abc30986ab2022184c7578633077e10d44814eaf802e184c8088eaf216e18d2757c4350c2618cc7bd89028d57415431a44359d5e404421a8017245e0bfc30982c112521aac74e4eaf802e22342578eae9c2338440e58e4ea16f12bc7654435886a005a82ac30f026d10d68088613216e42f431a83bfa11e0c3c21a83bf20aa3d8413550bda16e184c7bdd0bd1ef60c4a85ec2c1211e10d413588cea16f184c2578ecb20211cfe3b686430ece1bc439f489d85ce2272849c957285542161ad906d816a040a82ac2c500720e4a43ac2e710e9407e6fb8c8703ae39ca80ec3c11189404600b8f8d095e437480881f723fd404600b90dd095e27c41b3c1f906cd3ff60fb942f207a3fd62cd83729f9b0bbc37683211bd53ede3309071043d3e3600b8f8b99ea) (ReplayFast.packedGroup 6 0x408c7ae8f650a9e11442c48d39002e035455082c113d6082c0398e9f1ab633846a98c7f001a3882811d4192046115a957cfd725ee18e4a6581b103ea526c954d22302394a960d8913a8c733f5c0d886389faf18bc7eb4e2fa45e38ba87fcbad21fd48c64479230a5473f5c4e952a18b8a52e294dc1f5040208220f8c1f104454a465b58f4121fd4a362fe8465222546162608703230949fe2fd8577259949561c38314a2c3023c8b05217a07210ea8d8ce3d1d12074464f486788d246c2424c84910ce0f14430519d875653328b9c24d0532066c5ca82fea297281c2858a0ca25b216460a4f338c0e10047dc4f15887e1212765c1931d953c4e60784569dc700041804ead86c215cc8548a0a9d0f18149c04e558ae63c7a71dc1991d6d38be4fc81f9050249248554e1787fe11bc82f4cb7895e48bc0fc836723fe503a648c5fd051a502c7d047778802181c3bb904e90ef161443b4c5f84fa3ab4a694b6985da379a5aec60d23392b1e2ed915093e7000479948ef80024ed244fd3391e25166620e8d6a89e70934477417d82fa26cc4f8417d8c6205f431785c30802100c2f585e3113e0af431181b928ce166407f81b313e62b1c27983e90d06511462f44f38bce13cc7674ac7836609ac242857b1cea37e446e8e1493e7457c0168ef31766485a44fc17d0c62100420185eb0bce227c4f9868502b20464563806d03ea2e52563d2fd16d23c5465b49f393e6227c31884010bd6179c0168bb31e9a2da40cc8b9493e7227c2f38ece913f18c431784030bd6227c648877513e6435c92892550059227e2ce914a89e7100419d9371080617ac44f92e909e60e3a44fc33b0b3a166c7a292d125b63db40d984e916b9133e97e90dc82fb05f4318818887a317ac2f18ac682fb133c29e85390b8617ac0be901504d6493489682d7299105f6267853d0a72170c20085eb062a385c1e88387240205f431e83d3113e070c90b43d1899e100420185eb0bce18c4a0383d09c2f064c8b881b287a314e431c8e1709d206642b583d09c2f2da40d1824b286e24ba70acb41123e09644ce44cf8802100c2f38631280e062431789b3027e043c0c68cc500ca38542678373040215ba267c5e30802179c1859373038a133a70ac5a5005a525c5b445c38bc610042f3830f0a6a4dcc0c891d88acb3a747618e251ce6074c14942698b8609a42e885651caa494426581b111193266a0a89f098ef0afc30482c898eb505486e4269a4f2064c2e28eb706ea06c41344c658362016a37bce2f191e3b3476e8edf0dee39fa631cc6318ea32640e98c6498eb07740e88e3a98c73a1c63b81d51c2d170e68685c31b7524de49b8c6303ba075470a4c6398ea074c6314dbba11e12bc5d4407b80fe01ec6dd41bb845a072c0dd41bd8c1e3b8a03bc077039606f24a7c5af09a6074c4a74a7194e2510450381a713391b3621c843b080a1b32860c35b007122e645c816f166d3a6e6448509000218ec8b98c89000218cc31d85e30bca182c74d8bdd03ee223274dcc890002142400184791d352afe8608abe9913322430d87670e56130c93bd191228f282c0d58922925f00b410148dd925e2372644cc890b2218ec8bc81991d2e14ec93b4c899912184c23c8e9b079a451a644c4b9191149de2f184010a0d322629d8c8388f20c52619cc831912110c61949838a763a6a444c98311122f22275c42509d538c685585e9289d11ee1b78e31267e04542f3849b08f53cb62548f2d025e1c4438987250de612ec2d693ce98d711a41fb8c6a94fb02bc0c0814093d729f416f89eaa4eb144425384dc885f109c2178f62a4e710ac2128f62a4d31d9c3b2870f1e4636c20e0c1990381496605b8cfea49f0b4c08e4855811206240c6813310aa057c8ca845a930722244c15235a46a203291dd40716d649fc2d3522380d2488a91ac2591069488e031826ea44324648a2d1451639485e25a81a3247a2da280ac06d20294856a038760a37305048dc813ea41f33140348f44a40b074c63c46858d0a0b62900d40725a134fe6808c4701b634fa690cd211a2947f61998ea8a3bf05048e8c13f02b246b28e2c3ad0b4d06be18881ae938b178c4e250278772409a78fc00306011ffe3fd87ff0afa1fda2eac5d51e3d375e84d8ffb044536a66d48dcd1bae16c46d74eaf8bc23aba69bc1f5155133e605a8d36997f048c6bb8123197e33e245fc8bf118623524e8c9d121fd3e7e2328f9f1f21470e185840322bb3d8c8ae51b982b233128d7c6e50ea52e0628a8b80a34712bc340519f8c1a14cc8cec1c51105464e25791bea313150c9c850e788d21254609d0e7257519962be8664931712cc0cc898a980715f4601474586160f343a2495f92be14446095137a26e3ffa6b7cd6f0871461e1fc8de0a2f3183431d9173833231827dfd41906c2473a497c1ab0352258a3aac30b0d2d166631786090c46152c25a8755082a17ac69b80c5038a0c5415988ef060607d4821859904de45c247ecb1d21c62d5a438c4011bc51d562018de28daf1b5c43888e68daf06a40d688fc8563182449782b089b3142c3aa912e88db148436b42398a1643cc2be84d900961ca439582391e461d4495d85b50b6e11b47df516f8266088a4dbc9b70c5527162f589c48ab7156c5245167880651628b1c3cb1e412e0e27b88ca8daf0f2c82543c78dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c67341fb83f64d72014c633005221bc86e41e392de252c4eb81a714c50456159900f059100a615b811503ea120c36d8221036207d415b863317b6045401484830db6088402a836b20e653ac533862f0c6627e40fa82b717b6014c08a8029090601bc9ae801716961b6c110805506d641cca75818b058206447128195085e49cc81481e30a9a0c2c1ad9085016a33ac41b4483856e2f6c014806d03ea015408a862f090609fc16b82ed08c2159400192de8acb42d496f42ad855a3ee2241c30528290dae22e85eb27310ade1b5802908a60dbc31785650b8a1b6c2e5816b0422120c8d282db13ce0b040cc8017232a0adc71245658052114c7ba8980805327e44ab9233022a116c22b90950bce17ac202863317b6014ca0a91d7250e15942e282650db6173c2e5821d102a0eec5ca917310263bcc1a782890676207c05a8d551b6a348c0148c868acb48cc22d845717b6505494382ed0c66014c8eb9095080a04544fc862f044202d40d88c0b062e159463485d10ae64b7c77192c898d316f41a683ba8acb0c24160801701aa03f42b24c0b97b648cc8ee4bdb822a0e3c5e681f107c12a9e089857723564c7c0f28361154b529c16e4aa39d06282a50bc4812239194650b865094db115408c49cb8c2651cc1314955861a098a468c00d002e29b47ee48af89222b42440c00d13c9215609a80b0886731b42194709954e2a8c2ba8aa48dd721544aa45a9991a074473c437f869a0cda106c26b036629c44f2820d05ca37c4118c25911d9083653889e5266e4cec1bf86eb0b52035c7f4899f12c225a4259888d05ce273c4cd878d0c36083411885d91326367c4cc9269149516a653881b30b511bae53881b30b521bac99d837f13ca4cdc53886491fd225842eb89cf014a22346a089e90302346c0a0899907f222bc4688709110123461608479181522be538837f03661544705470984fa269c7f8867f04f61c248a2488194e206cc3afc26b1be11bae0d9933b13ca4cdc53885a912c2273c7ca9133224116a61648df686ff0dfc99d42b783c62d2a041c9cb110216a42138e25056e020c0018b4b09aa1d7c46886eb115e338a468c08313963894213888100062d2c26a83590b52075446846eb939616a41ac88810106000c2138e251696135437588d1915e3202375c08313963894213888100062d2c26a85a905120cec3758e59115f183c0ca88af1ec5020e15b89cb1c4a0a241ac833b1916020c3af8ce70dd6397a15bc359139616a43078a5704fe3d8c15b84291e9e0d7a3afc1930b51020e2d4819311a2032c06489cb06b2206c2d48e25003e0cec72f804104662f6c2d5827f0ebe090c83186cb1b6e3af4041842f1d8d2f6e52b89cb06b209ac40d48d19396183c46846eb8dd635ca4e5c1910b5118de6848d1503ae30822d4c427061a098c52b933a86b30d6493c45658ffa348a1acc56509620d3c0c9830d06b2064444084270c6e16a44e5892b13a518de2b284b1069e065418683590322220421380330c6616a44958f8125b916a60c98195058216a47ba832705ad16a617f826911ca195400b43598aca064444084270962295c0ca819306b20d3c2b585d101223dc4829900f24a2005c16088e48acb131c1868bdb0322220421381b10aca064c2b58031069e06542d4819118d2403c96e82ed08c222e452545a98ad6016c0c885a9032218dc0a08b608b5303dc2d4463781ea16a631b8c688acb06445ed830d0362064c0ca84c7069e220421385a90c7e4f44495856491cb2d2c55088e48acb0b041d98d6104d649442b245a998d2403c2d492dc98d309ac00b82c1169626947128e7709aa39c25edc42700660b241a78093032222045b589e100663dc45b58467169127860f18e2491d7390478584d71dd5239e72184d51dd9078e7cd81e291cb40c475048558afa15dc4a64427861e41ac213878514ae063c1868bdb29f11e1607a80b2884f1e14303830f20d618bc318835f061a109c21d88e510aa03ac05948e581da4ef242ac7850c5e18c43038855084f0c341af83ab07de1b3425884271ec6132a42ac78506be0c3496c92b30876132c52b85eb080a43240a092d31ee61e141af830d2192050442547858c0e1e14202885491c731a49028ca68f0b0cbc195862f0c621e1452b89688f0b12bc186878490ab3d8c79c420f90aa083c18780b2841f0d34835862f08561094216834b069e4a3c1da831d08c23d8c713830b1e6644fc15f827f28ca0aec94b816b241a4d34a0e8dd71ff6313c10788eb11ca239c4f088e29c4f02cc42ac34d0c5e10ac212842d06960d3c9478415143a05948f793c11ec6389c79c831928320e3c1358855189e27244004f3989624ca279bc065048a4fda2d4c3b90b513a7e2b38f369cdb10fc1bd4e21887e3ce26f9d17b094510ce79f84329ab7411c0804d5380aa45dc1de903e8a83150409b414f8a6a053a670c22f0b6d27ae08981f9246122e600191cc90df367c01648058c124fea31cd35114ad162627f8503076e48f22a7c1b304d637ca0a7c609061a12b413f85ed024e053a053c86f11e2029c40242b9917220d211fc27f0571003697b81b11fae18e4a65949b001a07d4954400da93608fc31c94cb001a3f5c736913e801b3f5c31c94cb254a01542f185e50bc24bdc0d8949b24f208fc30e9071061a07d40cc92af0222) (ReplayFast.packedGroup 6 0x44fca56831523b2162a162c401216204d416286071ec62faa162d0b1026a1004162860b096a50d40ca8bea858b0b1437c80310a8e1be4018897c858b3e5407182c48df342c409a8f950062038c20089f504ce0994345803b0c5e04dc2e285cb0df250bc00b46f9857e249c62982171ec606543058b950df20bfc5508ea093eb42c409a8984931b3ee45524595984634fa217cf630441090e5f481b7153d08fe90382248063038c01889f5047e0c3c121859502860c3c18580e3085e2d0a2cac243047e00c407184010b2a1054987828103ea04545ca885503e1165618580e3043210be00b81f7285e16540fd85c525262632121c23f061e10bc9878a7b04861a24504442f81c60c3c11f83a306160a0479881fb002e2d445a58b5515fa2d0c59685750a1643321d1d2df060f08640a14243a61e29ec3448ab8847f00c407184010c0e413c1a682bf0c4507ee25b81fa806300c47ca830b01c608fc31784b703ee50bc9ef8b650b7a16542e291c3032a088c87482c123f64b9c2158a14847f00c425b80311f2a0c2c0fb942f0ade4f7c1b891c30c164a42107c19703f707dc9ef4031806250547ca89f0822b0a049cc40319f2a0c2c0718115121600c40fd83a3041d07ee11f80318802299c018830f1f2a0c2c07184011ec6064c3038dd90a9100c6858811512163e54185819303f600c48fd902108764bec183824304450c1e071830700de41e432e41fb822a07ec7ca835f1a1a10bc6ad843a885f045448580e3085e30a20fdc4011ec6181c07182c0822b0c2c0719297069e04540fd830b252e038c9398c29a38e4f620fdc0e306163e5419581fb041e08fe1858f9503ea2d92107cf2921f60164886821e83f70c2c1a7929701c604560ae816b02ce425407d865d05fd038e30780e308023d8a071c08b022a3e54071811501920c2c0fd41158802183c7dc808b04fe183c99a820f080242c4045827f0c1e032c89f860f022a415416e81350449083e05890b083f7183c20084391f5a21c44da40e3874a4b7a045c0e304fe183c200808b01920af4614408b8c5e08fc200860f21623d8c13f80b1227e52b418a9197033a18c411082250c42022c8268e4b241e0d7c0fd820f262a30ec9f5423f84fe183c8cb90b10802065c89f819d047e08841128de904862154065904499ff2ddc29182b896a700344f847fd83121ff45a98cfe9caf50540164bd7865e14dc0a64a9d8bd6413a337ca9d0cde2f5a713cca11c7e07447454e19869a404a6fcc9c91b351c5e0e4806d06711c160cc921904411aee05b903b0ed626c235cc065200d180e2ff860312111a8e20281188d3b088402b428783560a1c35c86bb0e5e46122bfc1ab0e09078619b8f6c82a709d430086bf0e2e4c4c14884dd07ea02e43514007836e09d430084a70356454439487330d7e1c5c34e86bd051a0a4426d927503be07849818153047a15fc12e80db000d37c67738f0509ae38f2343c1b70095154630685068a9b15442a685910d0d143e285850f15cd16ce2d98c789a9b09644d04aa5896a409a46fcdef1c32073c46f4a1b92262b9c12c899092df12bc2b591a316d643fa431c1131549211625b9251064e15aa421c29b20f520862fc83cb0cc9202e1e5918322fd0b866f882e10aa61cac000919085c30b842a984911042210c016880a9087395c410c811105e210c3098a1b1041210e17387f29043208441788430aa600047f8876d10220b7c2488d4d12dd210e41088110be2218c2548a65100120862a98001092220447f8876d0eca190c79188350aee3f449c488a3267a0b7c23082e712de1fcc0068845104244744214df18be2154c000924a85c30b842a98205092225ba405d1431015375e285921b22da4ee26d8c71724e92f0e40881ab10011dde58689170a463fc43b387650e561c3c79189ff250649148a889eb094a17646d88b02814f029c05480ab10d516361e590e68b170c3c0718776814717d430a876f0e461d9479190b326da4eac2348bc30b1a162c05184949b6f11bc95d877d14931cac524488f8c5e2492437c2e711d9201e2019149213e044c40392fb111e43ba0fdc1f503f609bc1104807a17221ba1f2c3e5100d367e2fb91e697b318c442948d19b322342477c55311dd28de5ec93dc8dbf17d436f43bf896628da1d8c3b1077d357628a8d5c829b12d4a68410b829a042a6ccc47b1b3d362e0b1924e9ae7166c9f04d158bf63e72684c3111ff929661ad8a5899cf0d6c7db43cd894e1b8203ac2c9041a0f340c08f9514fa0c4403a46f38956454a25dc6430de61cbc25d84a521e90e861d086a699c70c246f346ad8a661ab265ac0030c3532362008e9683e309940f84c8b836232da642c2591251320691a880098db08045544c6986123212620d0152019302e29181ab098645641434beba27e08925f0c2910d7e1ca2353ca490e561d443948f230afa497c66c92bb0d4e16da5edc0ab18823932289c57d0a264de2531c69b110d29463658d98948b15dc433481594a2291440a8a2693cf2f847c149d78622098a4b7c81105ca202c0168e56929714842be8beb268a16d2213c543084d22465d694c087430e8487691b6903f4d1465a4815a29e282a338c891202d159621d84e720c1150629f85408907100c189436b8ce237e215bce791bfa075c64640479d42362c6db8e5f1cee)) (q (ReplayFast.packedGroup 6 0x45548659086890f1ebc1bd8787007a121c3d9832703521e3c3c982df0f3609f44f5908d0f7e1eb417684651171121e3c9837b0f0e0b7c3cd922f244911fe0d5878a870300f478e861b00061e6201ec03d0f0e0dee1738792841f39743da403d8f7a18c401e411182264f94526403d807a48943c940fd8c0a49ba01ec3f301fa04441078381007e00f4020847f1976532c09f81f9007e00f465e837b01e6501a23fc0fd007a0104a0a82d519b50e06021803d0701083e1078043007a03f41c0c04103ea335a10dd4070281083e08880fd06f2083c62e411181fa0fcc089803f008200f40fa8cba820f088c05991b881fb18bc02a81070f76044407e87af008600f410d86ef0701044601f80430fce1f843e781112112151c37792850fa503f607e81070f76013c02a87af007e010423f90ab1c6207e42f483890cb635ec16d8f8f1eb635c42498d7c88ff010c35287c9231a1f32083c7af0f76015408383f38f360b7c3c9410793d61e8c3dc83f30f7d03f631780fd020e1ebc23f811300aa143223fc4b72989041e3178055008600f408387af04361bbc3dd838187021e8a10dc7ad0e1a00fc021909d0f29041e07e862f00aa010c0878135020e118424583b9090a151c10d87a3090e182c35287eb0fbe1f44884931108fe1ed429e92888d4b00fc021803d07020fcc37789d90fb9182e01f8043007a1fbc3f087d30702422c8914487807e010425a84b10f6a121c3f787e10fda15d43b8448780864c443f587e9078a4c8210dc03f0f961f8c3f287e721be1f6a09ac4b7289d041e07e862f007e010c02081070fc61f943f387db0abe15dc3a38f850e2a1f546af85471609041e02a803f008600f43d181070a8e04d43f787e10fa60e048458d5e826b04d43ee83f30fbd04d6021804108ca07d47324111807e010c01e87ef0fc21f641c0908b1ffd03f6317805501fa121a083c7bf0f76010c01e838107e61bbc38687d681fb182c10d91ef0c5e0e240998135009e01544df87af0d4a044c088845506e212dc32d81951ec6426488b861d0c12187c3da8e292206210407e894726fe041a352c60b043626fc02a87b304361a943da84b312b91a960d287a3008600f4253932c8cbb0154320c9eb03f5182e305862f03ee0884027805503f650bc088837121323d02305c62f00aa121e3d787a3090e044c1bc450d8f46121e3dd87b907e61e5223fc7c30f8e1f043e283f315cd11ae2d88924883f029c40043f3808600f402090a507010c9e0f4847909720c5217bc1f9159e38c4193856c846b100c0fd41e9847a07a423f81a9272a1d9c17b82350c8a265211ac70f002e0864322831f155e27ac11a8b02863f0b7c4ff42f783d2515c23f41e9847a4e543b286bf0ece1c3c23f8479002e08640d481e913362a2434b882d017628146cf82df05da2ad456794a903f20d84591926107fe4a620f4c7650e0e086423f80170352107c1eb81e912f2266484183f31f0604140b68f99101907a610c801707ae1d9c387876508fe11e434b8235150e07a44154235a1060c7c78d41e98432184c00b84790d2e0b1c11e80d103f20f5c16587070d7e11fc9c985530352498405d8f831a96280c13a8d9f05220bb411a81e9159e34a435284870ae61b3c6ab877308d60bda20fc47f083e27bc3b28f2313c62b2c986441f843211fc11e8479002e184c16f8ddb083e29e223fc23d002e08640d4899708fe2c4c4f58bd089370b7c500447f847a2c5454281a9132e005c78e8a010eca0b7c7918ab1199a2c8220fc697058e2ff46cd431f820a0d84718423d843206a411e803b14321a244cf423d802e08f4588907f0a1a147c5a6889716ad08f600b81a9047a2c144ca8777047a17c400b88971612129c28684b913fe29946a4423d8be2005c34494b11f4e1d9c7da872b0dfa4bfc1428a0d112e2822084cff10ede1c8c23486410eca1c1c9b691cd047a17c420f86df283e1b1c18f810887af044c151c20124c106a615189ad030e0f5c102802d03520a0410090bd096e5194a028b948857149c28f892487af0b941eb851f0a1a06a41028a0d1d3635021ebc1a9040a293430982e5147a473417683d708560b6413e847914820b1a215c1a905ca281452681051402420c50143d783520b945268a3d090a3b020d4c1a905ca0814500864513d106a60d48003040a0f5a0d4c42b0352081452589e924ae4d2a215c2050856147c1ebd07f13d106a600b889709720f5c2868fe9035235221ebc4b916120f5c83f442b924a149c83f8b0c830f081486e410785fe1bb474e40cda53e1be202fc03b058a0c4402f81b119e9017e31990b1007600c40718401002e017c08380cd094637cc81b843712fa182c0c38b71076e19740608aa11dc1033608380e3058a0c44018805f002e18cc858803b2636499440c8119019a03ac21589f51f0e2b02215c31100761004218915c820f0b1407183110062017c319803b0802118423f849b0232041c215915c820f005c08389f51f0e22ea083c01723f64f647c38aa114de2b0c5ad8b6715ce23045c38b7f020e437a4facb712672242c8869111044525f621d8f69086d1be63418822858b038c1d1803ba162038c0188f95058a151c01d86f9058e25f4376881d190e0094149497d85fe0b1c74e46f9858a045201dc0350076021c09e45479f2a100430380311ec6) (q (ReplayFast.packedGroup 6 0x13fa003c51b161a001c1088b0f16220ebc2b985770afa2c2c58484af1d6e066407e43af84222c3c00384271602150c5888631160a11a428d8917161a232c3c08643075e2c24302830d15da0f1462c85b903ba4a0c2568a37202e0a042f68559065a0d2c6698ca0875f146c586851718b20c345764211800e059600b89ff05be2abc3cd89e8800f2c1c0038b0f01a7005c58880d3161212cc10c847913fe0b944ca82df155e27ac9f140d38a362c3428f8a830bee185c3b68735187e245a003ca83162217f4583851b161a245c2918007161218c429e860501a627fc18f81ab155e27a49228165065e222c46b925325360b5a0b2cb110a362c342918b05160211a44d78b0b09660ebc84889eb0b3a4bf42b9848510820ef47bf40d3962218c4582853d1506209c0b28b0108d202ec78680d31ad5059629e8631065e059410882ff1dbd08463028a9d177246ec63e843b080a4ab41088fe482cb18141768b63153a2ee416c82d718fa10ec366816524564ab2003cb0706762a0c28d8b0d13fe245c13a850b0c0206dc00381ab097e3f1c2af8729083636c23c5ce831615146e4f4863316222c1428d846108ca2c0c4ff82df155e49ec921451b8c5e2c3c588878b1612245c28d8f25239a15cc9ac82ed1a524a0a3d1d2830f3748bc922478b93fe1e2c585928328c64c8a3c5c9e90aa62c444ff928b160e12a4317878b13e62c3a3c5c1ab122d1b3e36788e28eef12ac097473f8c6608321e7c075196a1d9c37e87a7196a1d9c00193370e560b9426191651226078c92b88f080eb0f3c172878b0f321cfc3c5879b233e1e8c86e861300ea1dda3cdc79b196a1d9c37e87a7932a3ddc4cb47a38e7e467c5684777838a1dda3cdc78b0f3306c469b479583f2522ca278e2f12b60dca3c5c3cf0f1632d43b386fd05be4a0c7bb8ab08f1722340d889d68e7f0c3c39f8955079e223413e8a69080e3dcc08989ce8e7f06c44aa43cf879e0c3c1e783110e7e28343c589fb13fa0f0c90888ec8f1728444b0878b141634241e7478b879e1cfc50689d7196a1db432180030362259451989628e7f12b41e780030c6614cc5028fe114a61214786450796a622321e7c3cf0a0e19de3099454879f0f3c1868b5c8aa3064c31d43cf800632d42838a050ece1bf43ca8551141a12b4299860d079e1dcc322c57312790f3e65a87670dfa28ac20583f5079d15463b787230eda190c3228a210aa23f44505464588d248a43228a1e8aa31cfc5104507895a183465a876d0c861d9c37e80030c66141c1768a0d0f1614dc3cc86770f36262c2a8479b8f36151a3ccc79914191e6e3198507141a0bb4001879b001a1e8c505926d25911e8e0068e2f13e11e6e28382ed0c661e2c29b81c5141a12b43068cb50eda190c001879b0cee15462a88f2b0ae624049dc89748f3728349d28a0a8f17141c256860d00061e2c9b982991d851e66505926d0f291e2e28382ed095a183465a87670dfa000c3c5829909fe15cc18087948a0f141c52585070f3243747ee888c8f3318cc5068cb50eca3c8c3b3870f14062804237937b24fe3ab478c4795948e3ddc51c45078a8e141c0068c988a0f141c3c9d0dd11a22232283c50727e22842283ca11061a18cc506860d196a1d94791800327123c945058573038a141a3c7c6130419028e3688666807b00f405146a7807a1a9a37bc03d0ded08e601e8238834300f40d0401d807a007223ac03d08e91d6e01e875a8cc700f4331400f807a003a030c03d00c11b5601e86d48ccf00f4333478ba80214dc0018f5527ba06c499d47778c1a09f415982ed000612b413587770a6e39dc27f8e550f0d1dde13e934114d212b43068777235213fca6e93708eef4d2c306826b04fa0acc17684ad268229a4264826313ae1ddc1c9878b08520ccc70c83251ebe47a4033923328f91e2e492826b1e561e1c7388c73067e351a3c3cb57190a269a3bbc27d0c1a00dc8608fb31552080466342cf9afe39441678e6e838f18345d381c709f90fb65b5859f238a0eb41f6948c8ee34a746d545dd94262892143c1ab050e176c2ee84c125d6103a382c1910e091d1ea498b568e6f2dc4a2846f9896a476a371c81f1ab90d26012852906920abc37146ef94aa3dda376cf3d13311b7e835862f0a951b3e36781d103ba391a367ce1b1d211afe19d8fc88d4b0a5c81c465f8492463ca6b424b8c5e092c32f8b0c849718bc20286090d4a0cbc29e93311eaa120414f850119f6092c9ae92828d4b18bc5868405084e0c7c30d8aaf08c2427c922465f880a109c8158fad08c2186e5838b110d5e2c222afd237036e2f82286c3ab1755121e1e28a4488ff432c95c43f3a18a40021d0c03d07410e06950917086f70b2405b87fc841f148c6a941a78a2e288a021c65f0e6e1cd43a08781270501068e98fbf0e3a425a01fc1f91c5e25ba01ec793244a00fc0d387bb007a010c02083810ece1d943a08f230f7e157c3dc83f31bce0bb478f925f041d00fe3c99225007a005c01f87b306f60b9c3c3437ba45e489a01fc03d0f3217dc00b81a70f7600fc02182190a3e185c3b3870f07e627ac3d68d5f08961e9c1ff803b0f51069e3198487034e1ecc23f8792834f06941bd8787007a098c3c9800d0f16069c3c74487807a121c3dc80010a1a1ecc1f9803d06f61e1c016860b801a151e0d882628a1b) (ReplayFast.packedGroup 6 0x84408884d9029e0c4a108d4b515c2244c4fd860115ce2bac453934b145a27ac333847f15c90446a5b84d9089a18144fd840904220444570853505be2aac4c481271105044651684d90812084453f89fb04ea2bac2fe8adf089a18bc573811115ca00b4254857700762b6c23488a323161df41b0875d2292270a088c4d9081208444fd8a7f15be12cc0888add26ce00ec45e944f15b617ac1b08f9313ce208a204c9fb14fe2b7c57584d9145a1024570936704ea17f433284a50e86199c56e83f90d661ca491c84c08ccf113431789eb15ce2a9c57246658bfa4d9c25287250e7248e48c044a5894a12a457289eb1d06513c56e857306c24bca2f9cd5315c9102620489fb26ce0034189450fa4722b8226ccae301f352dc30084d901f2143c57240f9889a18c407c454195ca2b7456f938515ad03e630083e915ce17cc22684d9099a180407c859f1d7e188478586010a822b9a287cae715d64d2c0068ae10a1e354a26cc4d915d5186e917803e89b31804573857d2696186c92f877d145a52dc395922f15c248dc62884d88c374d2c176912714591806317844c8be72b5c1e28ade8b73148c48945418a2e244a1b5c36b1bf91136574844d196a1d9479187670e564d2c57594b70b722ba451681f9245e2b842268de7009e0bb462e869f034a000c25e444da96e16e49a58a2d245e2ba42a0844c809f013c6f383090bbb12dca4545b995d216e400b8cb50ece1cac000919115c9176e2ee8a048b7327ec5709367296e182c574459d8aee157a1c0c1f90701157e3a1877f12f51506570853f8c660c9a28dc1931395137e53d800320fe4a0a26dc6fb1edd029e05b89251002029c690427784ee23aa262cefd1e1a110c6cb44bb8bee17cc44e886886f73b2c951408596f22c640428e32863f057488842e199e209a213bc8e709a6134471a425b9cb620020b2ca570992059210ac029042a255a125c7651e461d9c3a084ef25924e0c91f416582ca003418880b5049605941408a59062214fc12d8cb7001a18cc11b827705920dec6f28d230ff236d472d88271d320b843fa42778c660594006824b04b60a0411b8a59005209dc96980fa84ef045412542379e9a2ecc92e818b046e1a1212dc26727e9092e5a981658a7e098c2a092de810b2db413b400793fe146c5868007020e2c3c65a876d0c86000c14487a505be4a0c588816526f216d478f8f25045e02141cb8157014505964f481651612146c58685730aee1e2a083d245000e27a448b81651612096c318851b161a092c186831f155e2c1c291853d272201545888d53161607e4083424b95da2c4428d8b0d04b618c458283c5122e001c25d8b0b148a4e14580824b160512ee0b28b0904b614f47aa800713d212cc25d8b0123b60a5414c831f211a2aba25dcb110a362c340b28b090c622c141e289e90abe219a12dc917000e146c5868ad90a5e096c15e8827004a00e41d7c621194d096e0b28b09000e2c4494181c50c62001c0b28b090c1a487c176827d15b227a428d8b0d160a458c5808fb304b62c1c1a4c53514ad096e56c88270a362c341e589ff0692245a0b2c9e90a362c3412d8575161605943d18b0684b74a0c4f4800704fa096c58786091622146c0b28b07161a0ebc897877d0efe1d0439684db1616131425d44db895e1e52262c25302ca2c1c12d8b0f1622146c2668007161a154c77c859f03ca088c48b851719ba07442628661195113168c485431ca632ba1d7c00704fa0bb48468b0b098a08bc1d744c58a362c34003827d162212ee0d38916875f001c14482cb0a362c34588827d05da423458584ab05ae07942ae873b0f024aec0ab82f50da21d043a887a5052216d428b8916852302141cb866684b72c4400382890a362c343d28cb51e3e1db4176864325060b2c13e825b132a423416b88731615096e93181570a264ddc117825b072e028e05182f482cb2c4428d8b0d0972133414881650c36245a148c51b161a17e42be912f1a66245a0b2c51b161a15f42858165052216d20b2c51b161a15f428581650b6e0a463a8872b13fe12fc48b4165872e055c00382890f4a08bc04286670da20c7c17a400781a62c3c318851b161a2a0c1088b090c02001c56c8b0507964a0c0b28b01052211843328b1082cb001c56c851b161a2c141e58165160e0844584894b16210a46922800715b2146c5868b05079605945838211161244745818b1108ca4c820b2c21116122a0c0b281b7122d05960b28aed04222c240038ad90a362c345888b810ea61cb43618a830c020f0c33284610afa145469a84db09be2c042ed831d259e0a420b2c9e9001a4912069c0d302ca2c1a108c51b161a0ebc583800715b20844587852b150617dc23c8aed0c2e1db425d8016875f08440b28b0e842327a41088b070c622c1458883af16162a0c2fe800715b2146c58683cb0a421674262831a8b3b08445838631160a2c441d78b0b150617f40038ad90a362c341e58521160611947bf855f8ae63a0c94144c593f251e45b18e22875f2a0c2fe800715b2146c58683cb0a4212a43858577251a3f0c230846916060d8483b8b008423001c56c851b161a18c458283cb122e14bc29a8a83162217f41088b0b22261314946846108d22d8c5818b0114ae447442e4211800e0c4c4ff82e5132a003471788ab05c62aba07ec4ad1c76)))) (q (q (ReplayFast.packedGroup 6 0x472434642e1a5ca3adc847863f073a120c7b184af0f6e114c7ba82e101160fb61f68b6b006e11021cec4af211e064c8ff422f99d6366a039c801052601ca019cf55211e00cc0b8c193207900ce0b883710c6200cc84784af220e0c343178193045d00ce0b883710c5e188c2f292e5291e2dac6b0803305ae09e2117d12d0d0105c63188f55011618bc25787b702e208bc01b8f6c845f18bc84780650326468a0b8c4af07d20fb48c94107845e11d4206839d092205c4117862f020e0fa400693cc820f05c4045822f073a18bc59583cb020e2a1c48d852f1e0614d459386e3036e2ca46a18e3c873b0e741178171011614fc59583cb08e90e76117839d164a11b45938b2f02e2022c290903f165212cc2d5891b140606ac16f851326b62acc9f1850e8a27246c59781710116148481f8b290b5610340d582df26b62acc1298a3b0a1d11b666c8b2e820f11b45938a03045e246c289882b0c022c8c2b281070afe2c942af8b2e8acb144c2368a03081a159448d8171011620ac0128b270a3a2c4c1908039192a0dfc6534565807642022afc22f0c5e2cac0b8808b0a3a10341728999001a2bc45c091af2249144e117863116460af42368b2702e2022c3178b2b0796157c28980c9165e20842be8eb908c215947624513845e18c4591862f165611b459381710a26022a2afc171011608bc83585138abe2c4a236c22f08da2c9429a9391045e144c083846d164a18bc59581710116246c2978535140620ac01280ab007202cc6134513845e11b4592862f165605c4045891b0a5e14d4188863127220fa45cb882b004a00e4651446d845e0e74117846d08eb18c4591446d845e2cbc248846d0bde121423a82bd1d8111d648d8171011620ac0128039194911b648d822f165e05c4501808b035611b45948475191a041a23ac17101162cbc50181ab08da2ca429085ab081a202c16f82530a1e2acc1cbc04f25b505c611781710cce0e5c593853d1f150f260598d30872f08bc0b8862f16561994592891b0a462cbc3d584170bf215f43578d33225e055c2898af1236e3364395839707920f143a88ce108e9144e206822f0cca2c94333891b165e18bc5958c6f133215f42fc8d33225e0bb42918d530a262ca2333c22f0c5e2cac3328b25165e1eac54393cd040a199c593857d0a160e82333d3cd081a199c11781710cca2c94597862f165614f448d85231aa62ca4259913b0322476a333c22f0c5e2cac3328b250cce148c48d4667845e18bc5958665164a18045918af1078a2cbc9e6903f03f62ca2332c22f084e05c61178171061e2cbc58981070c022c8c5c1822f0c5e2cac59785730afa15dc5938b29061a3d6496241718c0205c21cec62f165505c65928b2f02e20e745894171965e1214117862f1656246c29186af1e1a14f4593401d85ea05c4368801c8c0318c411745f383f20b5c5ca8b7104a2327227bc4f71fd914fe317822e897b1454045437b809e3172117cb2f0a7e10341178b2d097a005c1bd8b248a7f2cb425e853f045d12f6426822f1332059425e45b980aa16ce5e68984897b2c9425e8b2d0b1f32d43b3872b0a83000c8c844bd897a244420684bd165a08bc319837b133206a459244bd897a2cb4117840d00762ca45898633164649ac17685139406379c98044bd897a2cb40018b2520fe001a25ec165045f12f45948b2f16562cb425e8017196a1d94791876d0c860a2400085f1276a4e2486c8d7914060b7c11781570f560bd43688290897b163c5958b250a26143c59684bd08f2147ca308617165e1db439a8a87123630fc2a085b3096615cc6f693e31565144e5968b250a3e2cb4a30866b0ae6083459785130b672c9c7418c18897b12f4592858f881a4f349178c18897b12e410684bd081a069489d81fa897b280c25c820d165a32d43b28f230ece1cac0019301097a07e46f38e95165d163625793de86f712bc1bd43c38786022a2bdd19b03f23174606935d2981157e2c68b2e8a832a1c61f8b268a1f1bb459544d98aee4554392855e894b145c021447f896e080414082a323fe4922226c289060d10266a9820884232c143fa8a0483d71a0c04541df8d32077a0bac0950315044608885850aea301a0a7cbf70b1e2fe2088cc0317fd03e60f98bad0445022e226863113f603e45718913022211340ba840908fe053c045860115ce1294108408b95be04442268aeb15ba11940a782e51322022c56d862f03d505d656f814f0222113429c891315d6136456e846503d605d49a544d9889a0444204814f26961296a5b8a2d01165162204c14f089a10042018adb0af6129429c891303d711fc5708ae70812044457585fb135e2b949a594b703d628b2252c14f0802179c22681110c124dd223fc14f089a044425685c308a1102622681a523b2143a0bac08b15b5053e56f8aeb029e2b74a5b81750c022b9c9a5840912250106232804088131024570814f0a4617cc2a04175889a18bca5b8465269613640ba85731d0628b20bac40915c204445168ae70b7207e46f3804f04460bb40ba41eb896642440fc804f1bce088c573857312260bb4129852303d5102607c8ae3089a044429a9391089a044429a814f0c1219c422681111226476401c88230a6a18bc059827f19aa064452b94dd143609ac2d9421195c2237448985ab0a46286c2a7414f889a) (ReplayFast.packedGroup 6 0x4cdca458a7a818b102465a87670dfa3e540c08b0504d2103450b80c484d306040bf8269262910360c0931488133e5400383a3168a05b47ca8007074632d43b78723000646f423090c3020e447453d43eda23a041a1f2c2c107ca0c4a1cecd1b020d0da610a85b886cf4d74a61434984fa06c43b1430188260c5a179c62f07d107a67c990dc815b25c405689b8835303d401c405d81f62724640404d8726029a023c0330c5e3f3c50082df1562011c58b805d16362c740268aef1232148c95c87290e322c842bb8aa7219a041a02ec797009a126c3208ab0808f1e5c0238fcf245e2f42023cfcf0f2e00cc023854314ad011e5e8804d15de2c740238b15078a2c6c3cb803301160d2458c84ab0a2a35742ba8d890ea23f0c083874106c215740f28862809b1e5c0268b17001a3f3a026c91914022c8401982df05ca0b9c02e8ab1132e22b43a880550c6218bc58a8b1d0a46354c1ce8b1b0bde07e496d86af04a62c642db857327e5011e318803394023dac5008033008e2c5c0068674808f2c7c899803305e61d9c37e81e9011628040d488290a4a0b944cb805505be4cac5588b1b0702011c77f80af000d00ce5778b21163e07a41808033000606a441480af05e61dbc391876d0dce1d9c378872b01160d9c58b932f06d22c540268b1a86cf2c7c0f4803305e61db4321808b026e01d458e8b8116310c060f4808b14022c7c0038b2124ae0b9458b899706022462179c87d163d07a658f81a910520d9c58b8fcf05e60c2c0f48767196a005c19386970e8907a658f81a910523f3c179830b06ce2c5c0f48a010e560b948c889970d2e2c6a179cb1f06ce2c5c0f48a01000e2c841798ff086cf2c8448c8893132e0c065008b1f05be0b9c55888ad02ca48bc58e8b1b002e0b3403a8b1880bb1cac02e84bf163106a61808367162e06a41dcc007074732d43b38003217d0e760148d99163a102458d4047a23e3fe40238b1a83530d9c0d48b1686cf0c045008fcf05be2ac403a8b19140232d43b28f230ece1d041728997245e0e8c58d430186ce2c5c1808a0086cf00cc9c981e903524e7400341a98c2606a2180c03312aa0694542830f17b6001a0d4ca01163e3f3c06b836703520c9c4cb8cb500061d9c1808b1b073a315416f80a5156207e402791b904450c0658f8367064e32d43b3872b00060c048aa43a38a322c821b3cb1f06ce005c0008b1b196a1d9c395839d22a90d9e1d18b1f1f9e0b944cb85ab06ce179c11a840300aa261407c89ba86cf3f3c1728997082a02942eb82df096e069455889eb06cd07a6001851f03d20e8e3198b1c86030e74500405d86022c7c02e85230c5e2c7202ec3a3162a06ac16f8ab10e1e1cac8aa82e51636265ca3181f909662c742b78b2122a20d842ec82e722ea017445643a3860218c458f430183560b7c558872b0a4e45541728b1b132e07e47418b210ae60c041769250873b06ac48c439985fe021417788531bd6118c71c42e1852a484a167cde703f2338c7ad892c84d30c244e341e789923b0a0d7c08b0bb60b9c461901d11a900ce05d8171099200cc309808b284614c479a419f814a4c0a0b8c017033e041c05d826313ae05c40068df523da27a20cfc0bb095e275c847826302e200346fa80331b3247fc0cf81af07ea10149c986170ece42ec4b341afa37e13848534171a02202ea019c0170176059405d8033035e14cc30981370a1212ec30a87670dfa05c40838ff910b905c605d81710c2604dc014884a835f02ec35680bb02e200cc6dd8573149e18cc1ce8619020e1d9c3b286fd1e463fe4582933d245905c61898033817600cc26489d681ff064c9ef4033817600cc3568016806702ec30981af002e0c440c989d3058200ca062cff9020d02ee641805a809b3e4c53e8181009a179c9038f4f027615bc251820103cd020e11a841480b7016c545844d01062c5c01d933681072a2c2fb808b01062cc430c87650e0e1d9c387844d00b6005c05d882f015e0314083880714f5031623183ff1e363eac3638361167a4b8c5a040bb882e184c06b82c717f9020e99b805b15161134309808b007601343198b1701a20b1c4178b41017614ac6ac405b8c26005c58383a3266e29ec4f5805b23d6041a02ec9eb020d016e7d38878808f36640834033895e423c5d48033095e016c6b093fd008e0b84789405b80b6423c0c8803304a218cc2c9945100ba0b8452f8c8b05a62f7486e405d88b2254417f8679138a03147e5405b80660174847840501060e646174033873a423c019826902e100ce02e830f211e0644019834f073e0edc2028f411efa206c928805b08b23d8c21880ff016641a408040ff99d603fc400405b873e49cc847404786e20ee422d403387da2dac02e830f073a00cc31a913d102e169c7be8069008e26fc02d90ef27f204f2023d08f095e0644019805d061e18d427a8f87073a01644b78dad016a011c70980d511ca0b3c9f7945f22d225da167d1410d51011e31a84f508b217b424f8611008e196400189a5059e22921f6d08f095e2dac1ce82e11e260dc42b385a724a2319407c888c85c3115431f405d873a12bc04587b725ca18fc75b805d04d20fb202ec39d09060b8422c92e51d6e15cc52b863f06e2049c25787b7011600cc0b18d6104a218cc09b85c5060a01744958e251d86000c5a584d50a3a)) (q (ReplayFast.packedGroup 6 0x79c00b40d381460314309853702e20b040698b5e82e3000464580c50c260b044f280d38a5a3b0a051c0010aa24c2200bd3dd02e1000600b800101a605944b4401795a2000600b80a30002034c0abc00d2591028e06982630362005e52580018002028c86e4001814627c400b80d3014600047f8827d0f32092a051c15701a6028c2a3415781a618cc062827b02ae08f447f8573002e0954793807484ab509c95588fe847b26840ab827b01a600047f8876d0c8603141668d79077a005c4cf80750a6e0d649474157814609ec0008ff10eda190c062808b02ae268451989928147031411e80a302af509c69340a3847a034c0068157018a00047f887651e46028c9c493ca81470a4400b8289020e11cc238872711de1e344b0825d04aa0b7c051429180023fc43b28f230be24364393423d81a618cc44041578f26034e104803d168a17c40698017196a1d94791876d0c860a2401e8001018a2cfc3d88b4111de35e486c938904aa055c14886d105ea00f451740d38c66034a10cc03d266d034e00b823d01a608641938cb504fa1d94791836906ce041c7ee811305da42bc51a4369807a2d121b3c769007a119433f92c70ac60d9c01d8b8f06c62f1a1b3cbb106c62e22193c01704fa0da211ec03d1265086601e8b30841300f40a140d3807a29ea062c649018a059445780d283f7044c7ba41a18eae041a069c86f01a621b2084cc6d1395034e01e891f123a18cc49280d30c9208149f5922f196a1d94791876d0c86000c3c489290342248a069c017018a192447693eb05ce48bc43640c5923e00f608481a503f60824069803d018a100c2f5823506f2086400184010bce088408481a315523de431985cb0b8a121411e8a0b147a155211ec21903f6000c1fa81ab0506248436e8922807b0794084803d043232d406981fb0806041c10480c5046a1d9c3a0876508020fd411e84a9228d08f68a68a0b0506011c2fa86b28213042410cc0d303f603141048235002d07ee06980c5041212e411e80bb002e0c9c10c80310c664e4c0fd81f7096e0f5c1b381a522422d7a1b3c2211122089211ec23d021232d43b3872b000649da11ec0d3082a0424104823d018a0e941bd80d3196a1db43218003007a12e430980af05921a24761836721824c5464393eb1fbe06ac0eb8e9b28d628321b3c6331bc61522163c3c516bd08f665a87670e56000c2194109800642dc65a403d8776031401e8109002e32d413e8769047a0d9c57f423d818a2be4084c0c501a612e43098209058a00f457785f50412031432080c5047a0e9201ec0d3018a08241dd803d04320e940018cb501c606943b3872b22aa2bec3198aff15de2be457994cf1bcd00f60628afb01a6082401d83bb018a18cc74d832715e6011c1638aff15ee09f43b983a30b0a2bcc3d08107021200f21d1c40317b90b1e06280d30972184c10482c50002000c19382190c661a5c16380d10745034e1dc80d3077241fc193863308550eee0628cb286cf17c42ce4119a09a40ec11340c584120d9c23c80c5023232d43b3872b000646441578cf3034a21d40fa94ac86db09f49ae88c70c7a0f8431a4367818a046423c8cb50ece000c1b3858f08f10d9e16f843119e5031623c8cb50ece000c1ed820922760824062857b13e10316062847904120d9c133913b13e2518c0fc8ce3059e39241b6859307aa0eea1b3c2092936466c4f8418183f20d9a062c479000632d43b3811919e641941e98479196a1d9c00182090c2603140c083db834a33ca0c0c05525ae3bfa062c2090616046423c8cb50ece0b7c1e987410dfa000c25c8613014a31540d294ad018a060431a8055027a0f6c251838f1eba159ca174181834a52b40f2949b00aa2f343a48361285e4a6c7f58430818b0604062804721e2001a1e9c30b08f208242208453016609f41858055196a1d9c38788f7027e42e4082810f020e11b404a800718d206346af83d3276511b602a898488a70c2c08c8479196a1d9c0018d9b08a6315422bc0ab000d114e23c80030412110408c82df08a617c499581a5295a07dc2184453823211e465a876704120b7c6cd830b0dfa000c56480ab28ba3e449958107089a2b52220c30b02321a6c05b86130592348a218c1ab121d04662208431023211e2226c1f71b49046608c89f0888310c423c8cb50ece1cac0018209227610ce0d284c2886311e465a87670e5615045054119841207e413e902f05ba27e408c440d88ae041a204d1f9020d0e8e4238a99257a2e42104c209097209a6309873e841308244f483a3064d082644684b904d202ec20484b904d243744468209081a11ec18a4269a1ba22341858269020e0f5c86a440d84d2041a204c96904fa4fa419390dd111a09a48b3810684d3292c13484091fe2437413484090972184c3b3872b236e3504644820c8813147c13dc63313c909a686e888d064e44040168cb504fa119433f827b0f2e0fd430794a0847b069489040c5847a03141348cb50ece000c0a190bf24890c1e34e822684d308f4064860f018a4284200815f278221c4a6a8e61074908f618380c58c26031405d8181047a005c1348635266e0e0453d4269818a02ec0c0823d002e09a42f4933714f627ac2f94269818a02ec00b8181047a05ec134933714f627aca2785f3091617942194269818a02ec0c0823d002e) (q (ReplayFast.packedGroup 6 0x18cc176806f02ca053c31d83690002129c0d285f9098208cc39489eb1e460954315406f846607ec01481a5030a05940008107022a041419381fd07f2296a019c10704f609741bc905a805300a40fa8633006608cca6591711b16173c078403382ba020c88881e702ba020c132826706ce01bc824825305da18cc0ba81650002177407f817f0a12053c10c80f9000e13dc29485110066022c154836882ff0594000818501fe08542dc814f043203e400384f70356077c0198877036a285c1b4824b0b2e23ca041c36701060b24041817f04460b54887823282ff05fc17c823302ba04cc0fa904482ff0b04041c367046609240ff863302ba020c0c6808925b6088c168816501fe03c418c4083a5fa2dc41cb863303fe05740bf816525fa2dc413e80f101060bb40c280ff042a0bd4919810706360ca413d8eb506c6098c10481f3084204da194c32b25b90bd600084611eb61744284831b14a20da4562814e842b44a42ab408383fe18cc0ae91ad25fa2dc413e808301e30e0410a94188107057431991ad02ca03c418c808301fd07fe0ae8633012e062c0ff82f5049309240f8822102663dd217ac15d0c66025c0c581ff02ca0ca436583e11fb60c6c07f81f90ad907fe0ff815d060609342e48283903603e20ffc15d0c66025c0c583290606426c7bd824d22e208843b08f5306ba0d4c4f08368830708cc07fc03b01fe01541b38029090a255c2d940ff86ce00ec07f8379030a059400084a9029e079c0c1804704ea07fc08382f51c2d07fe089879c81ff0d9c0b28185000212a41dc803b04fa0e8c083827b07fe03fc0a781fd05ea17ec8a7905f0e220a0c39284c081ff041c0c2836d01fe07fc38987150bf60d8c39d87830c5643e42b043b9807600ca000c00116850e96000883686f30004337436d800220521b4c00116950d9e000930e86cb00044af435980022df2193c001161d0c8e0008b6085eb00046ff42cd80020f1a148c001131d09ee000890c84db00044d240c180020302134c0011541098e00089da84bb0004530425580025032125c0011f6108f6000933a8467000496f421980022ce2106c00116a908260008b8a83ff000451341fd80022bf20f9c0011731079e0008a0e830b00045a8418380022a4a0b8c00117e1053e0008b58826f00045d1411180022eda07fc00114ed03e6000892681a700045da40c5901241b201fc2d514e500f6088814e8007100c083400180060004305803e800300f40008a7a80b7015425b942f03ee03e49f64003911a000601f800100b6000c4aa81fb061a064c2c640bb8332478c9284003843202ec01f800103f2000c0628265172a27ac1c085e927c503160fc91710c81000e3098003007a152405d8705018a0b0459e916b151502ee0008003007e08640fc804f26ba40bc96d80bb0db6164ca5c40c388ca2c1205dc4b70d01016e00084b700023b3c000805b017615cc06182ed2179030e01e8f1f1689016e01f80030002184c09b851b23463adc1289250807f000c00090dd041200fc920805a814719847a4900480b7016c01e8a0680b727c400090dd000600fe0b2803e802f267c12c8b488007000c06182690186000c01e801700b6000405188970f1d028e06180030366000c01e80c301a6005c02d8001074a028c31d8591130614ec0cc8c6128fe178c5ee88988147030c05140d3807a000c06980c31131034e00080d31ae6030c001803d002e016c062861303660b04106863b0b2214ec1ee81990ba21a4c62940d38966019403481ff21c9030e000801701fe01d614088bc802f005c13e80fe802f000c03a878f00ea005c00180010c66183425985ed25c60d841fa8cb50ece1c3c01e80d306ca030a069d1790a760f3a061c0d3020d028e001878e80eb000c000807502e2030c0514171800212cc30680ff0213522ca27818306e503fe01e800314f501d60008017096618342f683f5196a000c03a810901fe060c0b893148307513c0fc895a82e3005c001803d02e211a451f4171800600f456940ff800201d40018cb5096618342f683f5002e00f408480ff08aa42ac53d40ff8ede1c8c3b28f23007a03fa084c76f0e461d9479187670e1e00f40838889088a0d8407fd2e320fa15cc8e08be7173a48a460340d39112111203ac001002e000c3098d7300ea0c2c19981f70a9a053203ac4b30c1a17b42268406802f000403a80c3002e07dc00086130c7618d2061c4b300ca01a40f990e4802f000400b80750006028e6b9803d0c2629ec0a18e831bce07e40278183000a0db42514075800212cc0018bbb0c1a17b41fa861300ea1cfc01e89cc80eb00042598107196a000c01e92691689005e00b80030431005e00084b3177650d400084b327c6137c001c0010966005c03a800304c6028c5dd80fe814709fc00b40038c26000400b80750006030c6b98bd7014603140e280d3021209fc74b8bdf03fa05c4a22842909d642a41e8838727fe128a0b8c27f28ea07f45eb84b30646159c0b880c9019600e467b826d0b7505c61e88bcb0875034e26480c39ae63a5c31f81c5127a0534a6e91e5070e10947e584a3030a0b22001c001002e01d465a87670e1e105c00182890966133433b908f1d2e24ac31f8193038a0fd4a6e810706c235ac7358e47089608cc061409b84d6026a00bc61305820314069808b0a62) (ReplayFast.packedGroup 6 0xd6407180010645034e000836681834bec083405f896e00a2027c46503c100a6100865b0ade00161d98ed0800308f40148633022a043ca0a8001030a017c17c804f25b63d1413794b9000a482202fc7752971000608a8029282a00fc1768113021e0414060800101a644448b8812f0222017c1bc81fd06c6053c2bb90d91f8a4c7a088c4a9022104be01486330419034e2a98115282a00a401f8113021e18cc17c817100be0b0c0ef80d307f204ba161c63300aa45c467b90151cd9077e014817100be030400084a9022a044c0828111822215dc0fe836327aa0c9a0b8c047282a0bb408a8113020a2e6c0a7412f8182000425481150226043c08280290c660c9c1a3812f27aa07f41b0863d283104de32e8c5c822304dc17a811082cb16d42b994b8805300a431a40c1a45e00340b2833d03be1aac0a7818502e20da406080c303f905c60fe8185064e0d8c1618a57059a14241a1833b08ca05c20efc33d02ca48bc0c2800d068a077a1a3c20d0aee053a1a2c1fd041a053c161898707860cea0efc33d02ca48bc0c2800d06d203040fe84ab029e37ec0ef804700be001a138c2dd05b605ac1384343a0ba422c9e740c386c6077c061931084db09b4758433d82260452014c62f0052449c72b433ba79e1bd46bc432984321032190ccab101e30e2175c2eb1b8237341648c4685d70bac16882d318990bae62182cf1b8d09b675d84431b0d079e2e18605061e14240f38269a162234c80b41e78c0a14247dc888281f303e431881e70c5e0cea0f3c33d04d2079c07c860504fe47d20f3c26d01f2079c1348f930a120c94160c2bf20d509b619e84b501f209a4284833d0c0a15e2134c33d01f2181428485e70802000c31783251c4213f42818199075a093c82041e78a1203e419e86050c62079c185834b0c5e216413485e7000613f42818e2103320eb4820426983ce0cf407c834b0a12181425a857883cf079c1d580f9067a1814318862f14ba4954246903308022fbc08b41e78a1203e419e863103ce0c9483584010c5e42c42448a5d1bc641ba0f3c0f90c62079c3178b8483cf09b407c8be503ce142407c833d0c0a3cec31893910c5e235c52e80d523ea104c07d41e781f218c40f3826884db03e45f28f3b04da495420482c105d60b246df84431ae90bae6188443188909b607c863103ce2974940826c8583312c1648dc484db03e431881e714ba252492a85bf081909a65bb82830571079e31780f9867a03e4256830f0a12079c160860d04fe0714175937283cf03e418781e7062231042848a5704da39ca07cc00104d2148c07c4269841a079e119833d06420d2c1f383d907c63cec28481e7029a235c16089f7074a034494f818d13be49740ae82d904d23a72190c32100020ab407c432181f218cc19e830f06224c2479d850903220c841f583e510350c8628085c7095a2e9c98c401986520c8419d8018867b0ca41b4833d058a03e219ec30f06520da4000851101f10cee187847686530cec317833d06522494187851116810cf619d862f16910cee19d833c8683142c490433d86820c3c19e43418b560c8414883e90622301219fc0a50657000c20a40dd9baa35b406e8ca886430c8418783e306562d0419ecb3d0a2e247a195c32b0677142c291892086572d242888924864318c41904329897a0b14492432186d212f4162863312490bee0af8ff685ef097413242f587f23cb2017c33b005d022e1a3808a85ab0d1404542d3867a022a168c33f01150b3e1a1808a85930d040454025804a022a162c51d01150ab6294808a85530f2c045429d8642022a148c52f01150a0e290808a84f710fc2474267887e122a08ec43f0239046e21f811a820f1164083426588b6041a131c45d020d09761b7810684ab1154083424b889e041a124c481020d044e089810684331014083421580d23cda104c2ad23c507fe076884283f7317ca5d41f3a22a27c20f8d2d72271079e7c58a1883c30f1462c8f7f0ba61d420efc4ab0bf21bcc1b183f90e864f5496093528307118423283ec82eb33240ba84d10b3105fe71c8b1882eb38dc2698ef081ff39ec6c084431d0103c62f38fba80df07840454045910a022a019cdaf1a76368426a8b18805300a40198633030500ce014803302ca0b12019c63303ea18ec1b4804505f609f416e8c8b020a0004253803325b6317413386db032206941678fe70ada38a41b08371020e09ec2248e390e22142490e403383ea00a4019804504fa0be417d804f281e47ec10e806f17c6196c0c8944d0b7a0a0a037c1f5008a013c17c82fb20850116319803316e24ce439b804500b227ac1b982f6808b00a45b881f5006607c45ca85e905a615bc8fc837280670e041194029808a08cc4f581f5008a18ec1b4806f196e0004253822104ca00a431982ed06f619545ca91111e7e10f4019404583ea01bc1108225008a09941338029030a03c407f810702ea0bec8228105064e07f41b183f282eb0a045ca40ff81fe2e5488882d302d6424a078c1f500de088413282670c6603c407f8b950e6e17ac169895708bd03fe18482330762218a078c291020e18cc13d81f505da05940148185000212a401982dd020a111c38a878300de08841328b95090a0ddc2e285cb1d92155414c829d29c626dc1b2403384e609f4019814e81070f04045406f83ea))))) (q (q (q (ReplayFast.packedGroup 6 0x34b478285ed007e02040a3809d077e198c2c38a0a807f034c0b18eb9057a0c14128824d05fe444401f86070d46109c31782cd1ec6082c2178ff514e2381a05fc2ed01420d9c05f810b1e42034c2488eb9057a4ce4a4180d31d720af417f82ed11da278c0238887197e03ec330862f141a05dc504888b27b1042e05f80a106ce12440c4810a821b05bc0548d00821720442ca84911d3240ec6808d770246298a05fc2ed01420d9c24880bf10223c8408580e1021a2874083410d84322802070c49108ca053c070410ba80e04e42ca40e19a5e359406c80db1b962dd465040bf81a6047c17680a106ce124475c80d7057a0bfc5b882cb017e11940a78d651b2a3c8488540bf81a60af417f93a121ae17ac083816b27b1028606980e11d72042c40882bd05fe0b2c0798fe305da02941b38f2106e6358c6e481470142364c08980b4814302fc050810c82173ae407080d7057e0a241b382ed1e4202dc08f8fe3014a358c0038f9f06f2364c612810a81c302941b3837306da0ddc1bc80d7016e0a2408f80a506ce124476a8d9306f605b4a0384990e3e19cc07080a1021619ec336868f082e11a4a018f0086f7035c60080b686f3035c05b83670922215409889b086ef0db406b82bf1d710dce7cf800686db034c05283671d72204415e80eb06da3b540038d631f3e278c1458e3d033202d408982da86e342f472b436f9fde044a1b6c0d31d720af49dd8ed4839f188406941cd9d72073472081db03b2319c82688de839b3ae40e781cd0396328c8268e8c86d303646964367845e28120f9c1f310d50d967bc87048147028c0d9436396760fa400083631e2a03421b1c36300023c04068846316410d8e1548ba086c3034c14882ad0c5e301a068c0d12591087e89f8f63043d03461958a4b01a6000c1b0822f0c5e3e4c069800112520d74302860918ee1c140688ea70326394c40d9015241e3d0419c929f13c221921aec00306b90d86069861d01a6000c117862f1f260d760008f63227e530c11281df10aa041a1acc1051ffe044a174c1b303c61e1c3af42e387d2176c6e441f381a618c4000804705e60b8c5028a0d0552291443381f314150b8e06982e305d210541ac853d272202c21acc0d30c5e0c3c0008047141a23b45038a09024a43da174c0d305c618bc187800100060ba40238a0d11da281c504846f0d5d0ba606986310a7a281478a939103123a6415a804685c70c2c000804713fa278c1798a0d05d2282417189ef06b217ac0019369141622f486e435981a618145f742e9941a0c3c5038791229615f417483a086a720c4092882c868f034c21382bd019233e2191c7fb06450d169e183c5022646d48be432188c2119401842d3820a044c7ff8f9708de2fca097c321068a0b4c0974345992e324c2218c34868730841688d1e867b034c0e48fb90bce4ab2097c12f186d0cee15483c312710cc608982d8864f2b1c867432383120ae492c4307855a2d040f3c1e701a50be658c8a9b17822f140bb893e85870b0c42d8860858711bc16142f78dd625644a940ff84d62de491080fe826304c40c442f58d46435a179c62f01a50b36069853d10fd0b0e232885685834a542888292856b118c6e842b3808e2cc448e8a891a3a2cca136c08305522bea134c0d3061e0bca11fcdbd1f9a3aa208cc0f5023108f60d4806e846727b4535890114ea3514514422f8c62034a106c5eb0569082e14094a083fb000c22841e9899201ba0f0c0030819077e0348fa8830b12542ea91b282f30fdc2fd86b282e3097417b82630bce303a069c0d3046505461b091cf04b9053e0b582668207118423281a080f70fdc1e64073800214e430286310c4201cc20a913f1ec6378c6738221295a02c4911874d24f901ce31085390c62000429a853d0c0a179c2f58301022201ec0d181f114b23cbc0f7807302063c5c9ff880480e7108c0c480d105fe4a7c039881d041501ee29c85eb0a7a14d418080030bce000430280a300f60194036927109e60ccc1f88e6d0566506478b80d10312033203dc1930a7a028c00080030bd618140a781031e2e20140be93ff00aa01ea0a7c001084603445ca822e822306440cc81c3298503a61368c3305a23aac6c284431d49038e58c846f17d903066828d070b5e33f201dc0c104c500c60898106800300c4119803100760d64018800080f70a047ba8193118e4a02018d0b101c6181c03d896b0c5e00c40888401057e00e48358f630a96138c27680b1050200ec17f826b07260a4c74e40e782be099a03dc6310c5e3d842008f9300620444303814f00f64bb48dd80c71ec626340739033240e2faa073c60708022fbc83a407b829e10047c9860700f610dc0738bef23ed039e200860700f610dc0888f61029e0cc47c980311ec644fc073823f2065039e0319223060d01ee0888f61029e0cc425a84011f2600c430380e3082e414406380e701d210b48358f4b227e139c27681950502045c21794c327e60bfc0aa82291e8601ec63f817917b101ee00d82ff28720a4c76e8dbd1b1a3b4c03d8150829f10047c980310222181c61690510dbd04be64d84431941045676a8df11bd500c6200803103d2181c071896b069a0b02088c1150222162a08ac6070a6a09a2088c4011f260c44303915d1ec1038e07181110c1e1004446896904fa5282088c63101c6) (ReplayFast.packedGroup 6 0x10ec736806d022a086c15f92170b422e5407582eb0282046c6608d8f10a21bda10dc1630166501c175814118b60ae474c8007183a0aa43fa411580da09dc05f80a5022a058c10d87f6822b16845ca811483cf156402240d385fe214c5bc82f8817f08bc00ac0151a5a3ae417981cf017e034c75c81a9062e295c093826b2361034e75c8001047a3c0c1488306817f34b400a80bf01663ae40e78001047a3c0c17981e7124902fe1798925002a3ae40e78d2d017e000411e80d303cf0a0c0f3891e81a73ae40e78f02817f24a40038d2d1d7203ac0a7891d1f3e104437e871d092a302423080bf008d005600a8c9f01a634b43c28eb881a7098469680d3045e3ae433e8001069e13c47738f01083a011a130cd2d01a600047f98d6284bf0ed4128c0010671034e00a8c9e80e701cc06942299f5e034a10bc3af01a5082e21380d283ff18e406941f38b86034a0bec17d01a507b640280d283b73a1c06941d58562034a0e8d10701a507366d980d2837306e406941c3a722034a0dfd1d901a506ee83580d2836b4b1406941ada55a034a0cdd2b301a505be13c80d282d73d540694163857a034a0a7c61f01a5051630e80d282731824069412b8c0e034a091c60501a504862a280d2822314d4069402b8a7a034a011c54301a5006e31180d2802b34b475c80230102006c00a802b0222048c09080d3016a187c469412183620482091c1cd1bba0754702412181a60bcc9118eb90c62187c09080010632506405982bd01d603cc88894cb23de50548f884368243405460a8121015e104c6f182be8243034c80a8c150c3e18c491183192832047c907902c823f034c15e80f32222532c25a94e3282a08542d2811d04b9044600a82f304d500ae00a80811a5a00ac06986091d720af4011835f0c5e127480a827f0bda02cc00084b5067100ae75c82bf01a600546968eb90c5e187c135802b061602bc017c41322b900ae0698081002a008c1af862f202a34b40178007005608bc19c8ed501a62494135892905260a0402385fb07ee103c37d86ff0e1a0b5c7c3821703f202d41ac91d9123e16744a1402f81a6444431792228057034c0408d2d1d7203cc07580d7002a006c31782cd244644440158e411b9a359c6e78ed88057034c3178925084e0d0448f4015802a3a2200dc0151d12006c06b8eb9057e006c06b8081004634b475c82950222127427d835e8037034c04080151a5a3ae400d802b057a00bc088c49d182d00be040801500360714015c0d3243218bc088826a80373a34015801b01a60664317819b038604445ca888c803706d40c891e3003639f40ed80bb052500ae0698e8d1d720af440081db032237ba00dcddd243237ba00ac12103a2048c00d8929007e074403e80150056194c35882e5023d006e0918d2d0036034c75c82bd0165006e06981230242074403e8eb912520afc06b802f0c96223c75c8d2d007e0afc07980eb01ae0744116807d0036358c6e48505028e1a5436a85fd2606160435a41238246380c03e812103a234b4091812b005e194c3588801015e0c3c0e88929123e07cc0d6811e82573ae406b8e030ef6074403e80150d7e06ea091cd2d1d72048c06b8c7711a5048e18781b3040a04840e8822d00fa47840174121824204ac09182530102034c00080231a5a0d7c20981390c1218bc492827f0bda12d41cf8466827324a4696841300023ae409c8717067241641cf8b711c7e390c3128e2c8273034c1858605057e02bc8ae86488247094c091812b1c7a066411086488257075c70141239a5a048c129812b03621922095c1b30632064c8b880b48247034c75c81dd032218847204121832238f208fc07d045a097a086ccff18b5042e264831681c3034c7a38065039214d418b40a180020c5a04fc2050cd1002e80193710002002a01fc367007e0284069809f0c5e034c2488047141a11a443390e71e0215cc50481df09e214f413784668143034c75c803f013e18bc21388ed141a281c29186211e05027e0698eb9057a204447680250072327a04ec27d05b20186082893b022500fe01f8061013a001c05080e10e3a1c7c39086fd0dca1cb432180d32776278c085862f141a109c476809f140e30fc504410b81a6278c0858a070c5e28344768d6305220a2c6bc8e3d1a86282a085c0d30c0e102c1fa88ed08720ab418e82d481c3034c050860706ce018424a846108ca02fe10c843681430d9c00390a3008d027e06982cd065e14f446b9360813b00fc76a408181a6188475c40619d7240e4030803f01420d9c00380811daa4eec9d6839c81031184232839d277636f2030c0a106ce221c75c849128de37240958d2c807f02841b38eb9007e0a6c0b385a12222093403089dd01de46c447640619d720a6c99c81ff05fe0b2c2d08251049a08a45b88167221a444405c82ed00c20274040846121ae09cc7b389e2813b06fc16e40818432041a030c49108ca099c6ca8dcb1a5e3a2c71f8e691e1205140408121206a027c00f81ed1fa6161c030403f86ce028405f803f000e034c08282ed1d72027415e82ff02263fbc4f1409d8922204404e940707060384089409d902237241b48d62807f02fc17680a106ce12444ff8f21007e20440c4810d110d00fe069826102c6124475c80d7057a4ce41829111290608a41288a010c0e1a8c7448d631b92)) (q (ReplayFast.packedGroup 6 0x20c04283350b4e072418988130326196c99c8067045e053c1c786cd1ec639b41258050810b020c02f800b0072058c99c80150f0a024c043804500ce018c1178141022e02141998089262a36f49398812811305046608850810b073418b408380be002c01c8163050200540328b9f1025017e00a800b01260114033806300ca06ec117816b00360ccc24685e50272035418b92e5172a017a00ac00b0122024c033806300ca00041178015065602942468083081202c408b80f5050202fc04281c302d607245cf8d0303590216031800b002a0cac041800100ce08bc2468409022e0a0405880f503c2000c032808509624e2c0ed912a810b152c25a8f4a8107005419580af0072002a028c0851bd60bbc0ba8e38802b002c028877900a202940058093002a0c4411781af017d017e46481d5047e034a028c00b010e024c00a831100ce0114117806300023fdc1998065082a07cc0a089491982014475c81cf0b4e4b940938039041a017a028c8bf01060aa44624015801600540d4805080bf070c077839880a3002c0438045028202444c290dc802b019c0058093062a021c1c78e6d096e01141178001066602440328051002a10540a0898508fe017c32d868109d2028c8d3405f80ce0ccc0cc8e9f1141014625b806700c63fdc032816b0036169c34081391d9e066406a8398802b104c033800b01260c54043838f1cda12dc03280150502080404d84e10d010056005804500c604740438091130a04f486e400b85e600540288201096e002c032868080a30bcc00a80c1282a08a402f80c1002a50540288089008a08bc050405f8016152c02f40c180be002c179854b05e6005499c834905e601440448015008a08bc01680a186220fa454b409b896e3b3a028c2f300be002c2a584b100be022400a800b008a019c0328313099201441ef8387039e26042d39025005a02d4836825b056e1ffc31b405180be0c4c033800b066a011402880b5045e02660e7808d9d7241b4191834305520842044c2f30016017c00a854b04d60d2499c941480bf02341798a5704d6002c17980890626000402f806e81130234188801514ae12c4005806700ca0bcc2d38ecf045202d493c8191050201141178b9f03861b3c044408d80160054022806700c60c5c18a800100de08bc04c808d01f20e1c24681e1130a023c09c81c3003606cc7ea80cf189e193c400408f8502018c03290d7172a4a04100892e802b0bcc005801500ce01942d3808f00de0264464833500c6026c0e180d5039208bc246808505263f34631409b80160054047806f1192011403180cf01360c5c00c864f1b35026e050813904fe3442047c00101360c5a044c92518b6107c060401580160054179809b0a950056117801500160bcc188854a802b0bcc000801504fe04e418a84b101122dbc195408980ce002c19a83e9062a12c413f8139008a018c08e8ff71da203a411e816316de033c4e482c2802b0bcc031806505fa019c0058335008a08bc08d808f01aa123405080fb01a608f4052801509260222047c08f0002026e283831280a30bcc00680510135046e047822f05e6141c1f440eb94164eec11940cd8b760a4a050c2bf1d3a4a7c40e408f8016086a02fc22f07d1002e02f81c504fe002c08884b50246011404785ed060202844b981ec8143073c4e2408f80160444050405f80160444033805f01420cca02fc05f00160444179804500ce018c18b83010002035400180fb13924d7c11780cd04f60b0c04c808d130a017473a408998920b446e1405f896a048c2f6828113e212d409185ed050244fc7b1888d00ce018c0328fd90449002e25a812300be3ee47b1800a80bf0bcc033806500be0224047814d127a0ccc21485a507a20a8c464400b8a06002ca71408f8246023c000805f02d612d402280eb0a0610a405a935e81d7023c00080ea811f048c179805f096a019c032833326e615640cc94c321b9022625a812300ce018c03286a314da0ccc9b984fd0332410202fc5eb024612d4179804500ce018c032808900be0ccc9b984fd029a06648208b9523e1017e0228123096a022410c8063023a08bc179808f0402017c42280510386025624e8140811f048c033806300ca169401694e31fb21a2a044c5eb027604f40288b6e808b022404a8067008a046c8f98985066a13e404786cf0c91087e4c2888c835b2494154891c8237019c022833300020cd408d8111062d046e0338045066600047b4833529c603ae0938316808b023c04b8089023606b402280ea835b06b408d816b029a0afa0d6c11b012e023c044806700ca0bcc07585a70b4a048c0b588d7294203cc0e6817d062d03ae075800100de12d40d640eb85e60c5c4098313024e03ac1c7411b812e023c04a806700ca046c10f82f30b4e0c5c17984c9039e098675c901f04573a4c492404d83920afc026421f8236087c188822f05e6000404b808f00ce0194a018363047a08ac195840903c241a41ba8201234508f67808ca505a23bba115c1b508ca2c5210fc11b04370bcc2a541b588c6456a08dc097011e022404a812305e6044418b811b082a378c89f8f631f722fbc052821f267216ec05f892505260aa4115822f11c1046e180817c822b0aa449240eb8992131c0da81e9000204ac0dd822f218e06c47b18195032609ac10c84e50ad6) (q (ReplayFast.packedGroup 6 0x44f476280710b5a3b0c0118085169a0d340b9407185e62d5a010c01b12520044179822f0376055459d8eb9055229d403881db180e06ac0108df680e308bc59d82f30036055475c82a9202a44f40288c11066a472c0b9401b9252006c0b5802b045e2cec03882a91d723cec03e4071803605ac01581db05e624a4038807c80372d3400d894105e61e1c739401b925238940db8073003604e454a407380e60d6c3308077044e292a03bc2f30992152a008c22f002101ce4de892880af0cec1f48eb880430c5403981b28023015c17981db02d600ac00880211ce601dc75c8a5d07d23cec2df8ec100fa2494494808f00e701cc18b407d937a064480f407782d600ac0ed82f31d262494038805f137a13b475440719ce619840518df7044e1b5c70a402180ae05ac01582f3202a055475c8f4900be47f2008c05702d600ac2738ea9002217342e08eb90122017a008c05702d6139c754802109d2389401581db05e61334739822d00e2321c4de805f00fa24944948eb9075a29741f492d124aa16fc1be838d1b6a3acc7608ce502960e6c0478011013d01c633080a319ca01dc6fb405785e6015c76084f103be01c41378ec5010e399c5ab80571d8213c40ef826f00e23b140438e671e2a2d242c28b4f13ca2d7c77b81f9022609c2043c4f103be3c542df86d9233a14340b4817103aa07243a594330e11015e02b8b19166611a45a6406d806e26f202bc06d1d86015c040913d16d6021c0368ec300ae022402384691239023e910846925c102260408b6b227a24a4043cf47137902060cc824f033a4fb202bc4611d8a0204754817300ae15f44d4858523c60aac0ce8d55083a07045e7405783323b140368ec3010a3adc011829d00ae2f52042c2e9010706441b2408180da0dfc761406d80da020476284d106723aa2040c509003604e4868839f1cc501b6284801b027201b480a81c91ce638944a784d51d8a0e7c754407183be434a02fc2d1190d017609584390876039c10c40578aea2f4a028cc8705a20cd4754404da672419a024ca5d0b7e0fc41d3840c808b0bfc99c8b71231e0c7c342916f046d005617f8050801708bc0058045136a012414081951356005419a806d00d60c140e482f3202a002401b80cd262a36f43528eb9119e0452024c0150016011419a806d00d60c1419b812b05e640540048037096217b43698049282a08bc1b880b5031603ec02e82bf1ce501260248015008a002c19a806d0392400c17990150f3e0cdc0048037045e073c02b81b103fe003405a80c50099015e25882030992068a024c0150016011419a806d200601ac18281c905e640543cf8009006e08bc367892905261bac0d68eda808b0054004803709620bcc0918111045e295c135812709964b94a718195008a0b5c3678293035a3b52022d48905fd00560058009006e12c409c827f008a070c059822f024e17b400a893d26e653741db82bb20ce0c246fc4015808a049c13f800b09620cdc00a8048808b09fc09c800b001200dc25882f302220cd43cf833700d640541178015009217b40c8883b085201140b180b3031a37e200ac2f300160cd419b822f00d61e7c09c80091ef64e1c1a4801508521a8c1a38057006e02cc0c689c919821fca024c139057610a42f6401585e60d24016400b802a017c024800a80bf048c08891a880930bcc024826b002a002401b84b1027209fc02f88130bda079c36784671249017e00a82f3009209ac0048037099216ec3244049802a002401b84b105e6295c0d88111001609fc0d1947503de167c13785bb009208ac75c4049839e295a00ac313002a141a022c59f04c100560048037024e044400584b105e607041a48229016a0114117808d29060052022c12702223f54005c00b0502002418b803709620bcc117801519862dc46b08ecf008a01bc0f481cf1006068ca1c8069244607d4497865f014d01165b88281096204ac4859387100625fc17a4015801200dc179822f1f0e49441b891d725ca02d404c400b862e002401b82ff00160a4c179801514ae049c13586ce802b002418b803705fe002c26480450029002e0058ed4808b0bcc0408293243206640228c5718e231e41038365201101161688e8503ae380200ac3170992002401b81cf1d720bfca1c82930017323c1688ecc80130bcc00580910012017c0228087130a09fc00a8067007201248828fb30665012611780870122019c0318049091a39cc3c392211d8211a44cd831709922e4a024c13901921b32022c1630071002600580930012020402f400980ca018c022800b010e020c00a804900e200240418281045e017c03383350666138c10c9339282a023a038c28101aa04ac0a082f5227e2e52024c22f016a4ce41b84009810a0224031800b01060a04117805f002a021c048807100ce019418b8313099212e4258811106fa00e407080d71f1a068c2d181f5005a02d4024809b19d2002470040499a2e39fc66f8d4f0252012469c80bd1b05026e1ca809b19da333c6688cb909ae051c3ad409b801238346ef8d0b09ae16c49054009842600244cd81cb10f60aa40568d0e8113017c00a800b010e02440228dab19960c5c18984c901c212e41be8d9d1b46072c004408581060bb4117837118e9020e00580870122087a02fc05f002a002c043809300ce019401c816301de) (ReplayFast.packedGroup 6 0x13fc2818589252e0edc61582db206609941c2808900024c54659808d05260b1c043408d926e4faa044c12305e612d42c4822103620c62043c9371c4e118c1774085801201e40bd812301da03cc9cd801b05e6088c0cc80830b1212b488c801a8107048c259913480f3002415f804d8012006c11782f302c6483c0c4846d009a2ebc00d404d801208bc0b1940703120bcc907801b009a11b417984b5000201e4042841480f3000411a8333038d0136004801b02460bcc1178163096a501c4ef830b04fe17b411a85a51279006e091822f05e6006c0308189096a013403c830b04fe020c24e85ec80f30134043801a80bb0cac0988408809b0024179801b00c20afa00dc9e9045e023400d808900f220f4096804d280e0624525888d001205b404782d90bd61a94190805d280635a4023408f820a461c0894079845e440200dc22f22020024179822f01ee023400d928f06be0c74047832d280601e2047c787244217ec2348f89000d01e6179826b00f224a4179826b05d21b3c0c881be80f3011c2348e8e80370bcc1178097003601a47a6885900f2223202ec32f00b901e6715802c80370234044801b065a133a00dc2f30246006c09181cd05e6066419e84b500f20c641c3856e811b0224091822f05e6023496886b9075a0ea419e8500811b0bcc004826b22c20234047822f0122249413586cf01260b3c0ec819118ad024e004821703225082048c2a925c1023e135808d1e06327c0ee86488113002411781630312005c0448648811b31e474482cf1d2102260048163045e0bcc90781c50d9d021e0048163045e501c000833302990216004813916de0ccc1704083882a43bc099817c810300240b1807b8152298a03bc3c51965014e02989fc80eb16ec3b8846b01b901ce15f800880c7221c00388a9116621b40368063045e22c2031c8b310da13bc03188b722361cac3a882f31dee148c7e8406d84ea17f428884bf094e06dc03d8729008e04ac0a94063801227c486e816300e90186117806122010126000832b0006012405280be80c34374248806300c20a8c01640618012018c248806100023e4c0018f15015e27940b1900905fe04ec076806d00e60c2c18882a905d2119476b4073815e2afa036c3251c4203fa031c009092201840008f9300063c5405781632206018c80482ff174a05ec07d8f3b1b79018e00484911f26179c0b1802d021e42f41828d392809018600084911f26000c78a89e504d6011c2318e8f04b21922029c3c51419014602390fd000d012e09782d1059e3b9477a84431b2100ee089803a805720b415488348047055c5254021833224c412081912985006e2808cfb0b3601e200bd03b0d76477a008c0171241002e2ad8920801300441798021004606640048931202a406c345400980420bcc1358199001206442ef4009837600840048a311d8a0bcc1358e730332006c46d89a30afa15dc4cf93f31a990026011802105e608bc000812b003600ac00481b903a202047dc81910bce17ac10c81c10096457c98a90ad086a047423280b306d64e3c3f88d24801301440308023004206ec11782f30002006c0cc80810a96002400591a31ea2012c4d44051838a0082015c061004206ec179808300560144901949880a30bcc02880230042014c80a901903d5014e028800105e600840dd810b06ca076c18d8023045e089ca4d8053016a0e340c5808c80c30084120824712620084123935d1119014601082f30376006c276808100a20aac21689a880a306ec01084ed00460bcc75781c103aa012e0cc824d04120a940c8830304320d9416e82292501008e01082f30376488c025802300a2064488281d5203e01b2028c023009604ac4858d6e804701a401081bb0002008c0e4404b804206ec00080c701964754011c1db00560c5a010c02100c606ec7a3804b05e6008491181bb045e01440158a5d00463ae2028c06100a23892030c02100d60bcc03485a700da01cc03b81d500c2057c0ac905705b20a4c7514077845e0004063815b02c220046008c1f1b7101ce025801b0afa2482036c15d02ce018694f810110010146010806b05e601a42d3804b2446006c02883930b5207440d980578afa15dca178b4680970bcc0109223124a26f401082f3124a01440dc8e2503760d54025890b019606f2028c2f30042488c031806c8097015c4924021837601441ad8021137a012a02fcb3d036e2a2a02bca91036e2d22025c05103722484179892500ae081402881d1004206ec284822f0036247c02f891d034a012c00f823880bf25b4a4d8a49123a15f43a88c591229015e02881d1004206cc2b4405180a200de004803680a306ec11780010042042c1c982f3124a008c02b8eb9071a089c32440238376017c75494451d25008611782f30002405401081551d723d2402881db062d0086042807700e6008c71281b703a20bcc117800100362d045488007141a12fc0108729241e0c8c6008b5f0e1a0182042c07705e601f61178b3680ef008c17981b9227a006c2be8ec480e7008c12981bb0a120bcc117801b124a15f42db874f1e464fac4b6891d03064aea011c2f303722d2417981b9227a09ac00d8fdf1d8a15dca5c8b468043505c41f8ffa8037004400d802105e6488c80a80231d7240640dc913d03760d440b98b4c80470084179801b0372)))) (q (q (ReplayFast.packedGroup 6 0x4464048822f05e64b842a74011845e281429180a90122027c000801105be193c55a8099016a534a049c093045e0bcc00086d91e2a0cfc05f4093810a148c074808d0bf601fc048822f013628140d5904b166a024c2378db71efe383c59993150ae63a0c0d94093813e000c049409b812211a4786408d81d20214048822f05e60004494852316762bfc1e28f030db203442318f0c811702a441c8085015220042918bc301d208bc2fd882d104a0d4c23483c51efe26bc6cd883d0ae63a0c419408580fe00040428b1680ff02a4048822f00020c3c01c826900fe4dc40a6806e810b2d141178b3115ea0f142438f21266e29ec5b48b3e80ff02a4048822f00020c3c01c8269127a01ba02ec091045e0bcc000801b28060e140c4825100ba021c1af809680f30004185833280270bcc2b98a910aee04b4a178a8e801f0244007857d00f1003e00982c5001e15f41798a91004e02a40128039194d009e54880a91069004e2c2857d0ae6004c09c822f05e62d3c5068b37004e0004187830b008e2d04234851103563c3470580f11ec5009e1178b37015220d400380ab004e082c5a085110791009e0548835015604e447e82df05da07ec55e401f8e1a0272009c00f0afa0bcc548400f801e15f41798a0c801f02e404d84b90afa13340078cef017a152c04d800f19de0b9414485850ae6248c46d808d27d5003e05c82e501360a242c2857d0ae6003c0038001008e004c04280ac801f02e40a2850905ca026c25385850afa15cc1fb8047001e135c0a98729002714248db400f8a12129c13a85f9019e14241fd83fd003e06dc05e91b70e621ba438182d501161044726807f0026009c007864c817b048449240b985ca16142be8573017a030426982e5013616142be857301a61b043be85f904ea0a3c05c84a705123e8423080db000e0374023812b01c20fd421b40e18bf202147e340dd894e09d42fc83f702f2136c7e340db9f420a3c000804708321b82069c09b0e56030426982e50b0a15f42b9828921e602160d282f3169e268c0428b5e819f137439e8647017a0a32060c2e50136129c13a85850afa15cc06780bd051217e414686c10d8a1d7439a83f509ba0c74069804708360ffc1fb80071ad6030419540d38336118464840cf813615f42888078817b0bcc057c2ed169e268c6948746815b1ca439988cd0d7a067c195409b85ca16142be8573099a026c1798b4f1346186c566409b85122d0459f899d14f60236694909103f202145b885e70bd21784521842e810b466c694909103f244442f488c680f30bcc4924045851200f606b8072806b006c000830f05e6004405480ad00c200f4a17803503ca064c0fa8199249a011458c8deb0b7624a43758945129a180c933404585e60044030830f006a07d40cc8193249a02b40548091189e24a449282930ab6247a01ac045007a00d420a82f30022018405780a90bd60cac185800100360d5c1a58f57045e008442c8b9507310116185803506561054179801100c20c3c01e942f015a02a42f583f50002006c03c801b045e1c14110804513a23c541b88091034a4c540468deb252a0bbc14980eb058217fc7e38463010a08ea03cc2f3000240540488c14807b00d420a82f3002201842f3832b0616006c00294c50b3d004601a82f306560c2c187801b013608bca038ed124760004195940705f60c2c20a85e305e617ac2f383f5003600440ae815b017a01cc15d8191033215c401e80e30586039c06e8ca91a26038201ecf0f05ee034c704401185e60004195830b277a006c06791ad06be142403c80e7198a46b420a8001019e0caca0382fb03124ef400d8011007a31ec68c8d511d16036c424403d87ea1e1c01e942f271e4ec44ea40118656277ca038657198a105400082fb0312006c0748e8f007a03b4008942f271e26cc08286c91cad03b62be80ed124900f601e82351c2903b6a4e87290e1a26cc169813e81d3000402340e781c6037423784650afa2f0206ec04708c62cea03cc0010656501c17d841507ea006c0b680dd195a32a40718d2b088601e43bb80e101ce44dc59d40e7978a2f548058bc881c30004237846517822ef449f8bbf1bae08d44e0407980f22e3206ec2c31e1d034e01e81ab14163fd45148a6b27a629d204dc0010036034a01ac0010036026c01a80d3867208bca0340358ed600d2004c11f0011033608c80088197085c00440c998ee0022063c2a10011031682880088183436c00440bd831e002205ac29f001102c60778008815f03b400440ad81ee0022054c1630011029e14c800881470a5400440a1852e002204fc14f0011026e079800881330a6c004409384fe528201ac03506160c3c0489157001203cc18582f3045e4ef2048c1cf001100d60048001003600d40498090812f08bc0da823c81270024049841301e6025c1c380f9054e527c13181cf0989024e00480f30126128490a40938012000401a801b0123073c037401b8012073c00d40899d0a52447474087a0761dac8e840859c3a23ea03cc46511d101362bb8c3c809704bc0258f0705923ba200dc009045e01e400d82f3004201343a680f70d9e25b2026c12305e6013480a8f45096a0852026c01b05e600840264083994a0774747404d801201e4079801b02460bcc0768085026612d402a817b273603dc026822f0106) (q (ReplayFast.packedGroup 6 0x3c8402340298bf6011c2fc80230bf208bc50280d708c2119410c8329006200a400d920f13be0e0c04380c7126e23e2014c001000608bc50280a511ee05041c48077007d008e0008003045e2814052802302da23dc0038053030900961058a068047281424b871b1e4618b42b985771416282400d8bf511ee0b8a00ec26b01ae00e400840158002001a002c01b1411000e00a80010006035c1178a05000a284400e83c8803f000400b8ca6803b000447680070a4634540148a06802b000c002801511da0094117800101ae281415480bf01ca0fa4900902d1d3100564f28015266e00742918648803b035c00083c8803329c47054015807a001400a822f04d6000c06b8a05055202fca21801192c223b412c8010802b0004001822f04162814003804712c22844871818705da007c4d64005941a000e117800100460064003800501ae01cc00a8ef716be09f400e801f05da0264053802b1f224384001402b822600cc85580488007000400380411f3e51c400182cd1691007e13e83311f46027200ec001000e23f446c82ed003e1bea00ac00105be00640038005008a005402380510bf611a487185830b023e9432881490039005600080230032001c00280d70056005401a89f100b6015400d89b0806b035c039827d03f242ac9ae902f006a068412e8249285900d60209280802b035c03980c9002a09f40c081970211005600082df000e00549f5402b80020b7c1738019000e00140158035009601640248015955a0a1c1e2801514f5016600082e7000e22a414383c5002a050a025c001000e3e447cf870105520f14397820b064e2bd2024c219007500d6491886d122a4fac9c283c50432044c05f92f904c500ae00082e701ae01cc0118019000e0014015886d27d609f4019402b80460b7c002802f0002035c039827d0046001c00c8005006602dc0158d3104160a42019c00101ae01040898390805f27c42838abb041e2ada015c001016e050c2918d308053082c023402393ca00040038019000a035c06480730c9222344b4827d004629c499b81b30a46382a011d08f095e18fc2f68151005209547ba4019a2020004003891d14ae0a1c5984011804a31e2002c001000a08bc06b800716ae2cec494801115fe0a1c1e28b45002b02fc10583e8802300044948023168a148c1e4400b83c6153a002c001000e2d5c023892921e21c043978327168a295c525400384da2bcc1e18b3680030044179802b002201cc00c803500320bcc0088021000a0c2c048822f000200bc001889f244644c4a0a80d5091a0d7c90182450a020052001c02f00320bcc1878011004200141858091045e00044c2885f00b20fbc7cc8f930eaa3f041af91030006306c2cf801506e20bb4019800b0096024411780610092022402e817e801724a4492800b123d018611781d30092391402ec22f01c6124c6f8404b908201261598a0480670bcc2cf8091045e36a449280331b46090c0e98840806700cc6d3402f80320bcc185801100ce01ac5b89015282a26146588f9900b1001600c830b00220bcc000800504be465412881e100ce01ac5b89015005e01244c2941500b2047401a8f9880930044039400580220bcc002802a805f0044179802b80c201ca002c01100e60064196801b06160044048809f05e600041a784b5004213fc015800500ca01a402c80d516e5001600c830b013e0bcc2d2875503ee45748208005000500ae00c830b0022027c1798001130a488c06a847d005e03ea00cc0110122027c179800100e6018400c84b500424dca00cc01905e60004008807300c202440378f490cc2261200cc2f3002201cc030822f02aa0fa41c689848023024411782f3000202a4008830b0072006400d920100dd00660008047002202a418580390622006449483610196009441c401980560bcc1178011061602a401c80910622000419584151e2a179c024806f14ba006492a838d02824a0426240498122027c9ba402b80220c4402581b314e200ac8d0800300220c2c13f80a900720244188809f0002078492a91f500dd00ae0548011061600e411782f300023c542789447009234f4015404b81520044185803901220c4411782f30002012c0ef8f1509e23d44a23901304de012434882eb00560434327404b815208bc04f82f306ba0bcc11780110616017413f809f1ec602a401c800108de012c80a815500f2025a025c0a50072024411782f32936089c062838b10aa0e34025806f017e4dc427d807500550176054849c802302a4048822f013e0bcc000807f00222494042805d010609ac911901522621234038808b08de28345a08b370356210415a8e09021a3d8c10e8094811708bc179808304d602a404f835d0655020e054808500ba020c81d82f3002226144f2408580220bcc0008b1c810700441798b57011a021404582f300222494117846f166e020c04d408d80220a24179802681170bcc00889250122027c0018f631f72313a042c2f3002224940548091045e027c0008f1500063d8ca2387710c9e076469e405d815208bca03805c802302340748091045e004448a891d078a439c43386451241004604680e9010a024411782f30002148c049801100a604941e2809b0356382c57b8f15032e07f2008c093010a148c045807f015208bc5028af303560f0c008903b1ee2) (ReplayFast.packedGroup 6 0x13c540400d80020034012826b024608bc00a800b00220b940039199001e03f400e85731706011a007c009045e005401682e710f5003600a800b0006006400682e502ee295c4cf400d803e0064004822f002a002c00180050152145c007925f0f022a2432193b918b225e4540861b001a0a0400b401985da006400280a9045e002400a82e706e2226a00fc00501522a3200cc2ed001208bc00a801905ce0dc445a40198002001c0088191001208bc00a800b0006145c00781b71c9e167c89e861b1c3e466400e8b832441002600a80111bb606c4002800b0022000c00a80a905fe069400c82df14f24fac94a80090d0e37aa004c0010632006c0028011002a0b7c9f5816f1bb64904005800300aa00bc47b8d73096a06440c989850ade488c004401985be4fac6ed81b1003e2ada00bd247247e13bc252896c802b0d9c0018011034a002c00280a9002a43744f8896d13c617f400c802109de005c314877d0e5600940a18523098500960d8801080330064176800b000a02a400a89e30bfa25b44f890dd000600440d281430a46449c91f828109b1006600a80110362437200ac001092200440058005015200544f4888d025a3dd41b882ed003100860bb89e2802b00440d88005015200549f382ff27d6000c53d801f8a463b7a00ac00b000600140548015003e0414089893b08ca1c543c192bb1412005c31385fd13c5007e7ba80108007000c5064019820a0dba001c001161a01f40018b5f1dee002c002892513ca0064054801f004204ac248806d050e2d24052801b0276043c1b8877529c5007e005801113ca006410281a50006011c27b86ef170615cc05740038006009a00ec1b3041600dc0c886ce8033295c5a040118022279477b8019003a00345a0401d800200640088ef713ca2d7c09b800b168206fc265822f169e2bec5a485e7001e030c01d40198002004477b89e516be04dc0028925161a002c054801903562a445a785fd04ea12a4036828722362d2405287290036213c1ce4019941a004600e80110972148c00c801d0022148c00580050152007c012949b2276354c44f941504ad00a69e284c2804b000400884b90631007e008801d0016001405489f1003e48fc8cd889f224d007e291857723222dec39581e50ea22252008c01d001600140548025002200ac0148143268e423c0df84cb061a48fc05d84ef0b3e17a41488577003d00ae53d8507196500a60128011003a002c00280a900522bd40f8949b227652b401080cd202a2cfc91e804c8053423c0df800d09962be457b8a810bd21292012d337111a43748478228803f38440d340118022295c53d4011803a004400f8517045e2ccc0df8b30803f00740058005015208bc5988a89211e06fc2658b35166617a4021401180020df400e800b000a0f14008801f06360014005801d00221244054802500421be459e805f001e393c720885923890096248800b008e11a478686d91e05007e002800b003a00441488517167a048c01086f929c6011c2b988668023000400390a3008e082c1488010803b192400e8a57123d00760028649040a002c05489030f120074490850b0d4d007600088ed000e4fac324800b024608bc48e801d0506008437c94e3096a011c2b9850321fa11a419682850502334c704401d800223b400393eb0c92002c00e891505e20f143a8903f02ca248a00ec64912da002c6a9913b1245005e2b985771545004609584cb0416179c49a8fb901621a82005ca110002001c5ab822f1252007c98692a71676005c291800b003a004413a802315fe302c052834480470014054805506e2227c4c2401f802e2d1200ec929002e06ac5a2400b8f0e002a00bca5711e9004600280a9152900160088a5700090046001883c800b000c41e8001002e001411780b30021005e0008003002e20444008007107220bc412852305e21d446cd883d003a08bc416401d878a3f440b28832802f000c41a401180aa46e44c240058006204417387f30007000400284570005001606b8073000200741178a050006029406b8023000a05b406f8a0d1422005c154803f07d2510c47b8010802f23b4117820b003e148c50340058002001c00e801711da283401480050056006c6e982910a460092015ca0b0aee167c78885171fbd00164768a0d005200741178a050006029400280a1014600c40158a088063000406b801b059a0aa4148803f28861ada002c017003a08bc50280230256000c0528029000a08642f684b31fbe00ae28b800f0eb200ac08189fc8057304c24b4005845e28141fc84652186378438d81051e464aec002813a80534c3400bc22f140a008c00b82ed04fa0b640478a1080470004001808113fd00760008007002e08bc502801d008e04e45068a1108d231ac2fd8573001e15dc5048a0b096613f418e8f88803b0bb49f38015141a011c5028a1118d615dc85e8a0a802309ac0084017941a000400180d7002e01ec4ff4017802e23b400e8001000608bc00b8a4b04d6281400389610462008c023820b1d22148c99b4023a5860364875401794220004001822f140a029406b80290056005c7de91b3007e08642308107081a0e240a089df1df5005e000822f0056281406b83bd0552082c00b928f140e156c011846108ca0fb47ef402b8002281406b802b00a640b4907846c8057))) (q (ReplayFast.packedGroup 3 0x4a00cc0010152145c2fc8e4f036e001c5448013248d005e0078011001a06cc001800b0ae6015a007c0010012004400681b3045e000c0d2800b000e003c2b985771d062cd459f923f0a463dd40898105005224ea007c001045e0044004800d0366003c92d80230631003e0008015002206940058003001e001c2fe801b000a003400480130286148c1738063002e11842348465008e068491f8bfb2095005e000800f002200340058003001217f400a80070026050c2918627055e1df2009cf750226041423292f11275003e00280a9001600340098009002206cc1178015000606945458a890a46491c7ba80230226) (q (ReplayFast.packedGroup 2 0x2c00880050152003c17b896d000e241c48489050bf2004a003c0010bfa001c009891c801f0034004800f0c361922007c0090022005c0d9400d8012004400681b3001e005400bc1f9285e0a0416b93fd026900560008017000a02a4008800f0322002411780150016000c2cf801909de001c5468b330bfa) (ReplayFast.packedGroup 1 0xbcc048800d12da00040068009045e002c0018011000a192400385730aee3a0c4914005800a00340548902800300040068009045e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34924 : (runProg 6 (evenMask 217) (s34924,get4 s34924 0) p34924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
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
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h66 h69 h81 h84 h90 h96 h98 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s34924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u81 Z1067 81),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u81 Z1067 81),(R u81 Z1067 81)⟩,⟨(R u121 Z2112 121),Z5858,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),(R (R Z7548 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4931,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u81 Z1279 81) 121),(R (R Z5432 u32 32) u96 96),(R u121 (R u81 Z1279 81) 121),(R u121 (R u81 Z1279 81) 121)⟩,⟨Z2438,(R Z6841 u28 28),Z2438,Z2438⟩,⟨Z3469,Z7702,Z3469,Z3469⟩⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5608 u32 32) u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2662,Z7077,Z2662,Z2662⟩,⟨Z3712,(R (R Z7843 u44 44) u108 108),Z3712,Z3712⟩⟩,⟨⟨Z797,Z5224,Z797,Z797⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5704 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2833,Z7344,Z2833,Z2833⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4815,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5364 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2212 u44 44),(R Z6738 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z3115 128),(R Z7588 u28 28),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4967,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R Z5498 u127 127),Z1376,Z1376⟩,⟨(R u128 Z2500 128),Z6875,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3519,(R Z7739 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z653,(R (R (R Z5122 u32 32) u84 84) u96 96),Z653,Z653⟩,⟨Z1773,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1773,Z1773⟩,⟨Z2678,(R Z7132 u28 28),Z2678,Z2678⟩,Z3761⟩,⟨⟨(R u81 (R u65 Z856 65) 81),(R (R Z5243 u32 32) u96 96),(R u81 (R u65 Z856 65) 81),(R u81 (R u65 Z856 65) 81)⟩,⟨(R u7 Z1995 7),(R Z5751 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2873 u127 127),Z7412,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4425 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4848 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5386 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2306,(R Z6783 u28 28),Z2306,Z2306⟩,⟨Z3333,Z7625,Z3333,Z3333⟩⟩,⟨⟨Z518,Z5000,Z518,Z518⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5520 u32 32) u96 96) u127 127),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R Z6928 u44 44) u108 108),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3574,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5164 u84 84) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1828,(R (R Z5640 u32 32) u96 96),Z1828,Z1828⟩,⟨Z2704,(R (R Z7198 u44 44) u108 108),Z2704,Z2704⟩,Z3803⟩,⟨⟨(R u81 Z954 81),Z5278,(R u81 Z954 81),(R u81 Z954 81)⟩,⟨Z2041,Z5799,Z2041,Z2041⟩,⟨Z2911,Z7469,Z2911,Z2911⟩,Z4471⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4888 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1205,(R Z5406 u90 90),Z1205,Z1205⟩,⟨Z2401,(R Z6808 u28 28),Z2401,Z2401⟩,⟨Z3384,(R (R Z7656 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5066 u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5592 u32 32) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2640,(R Z6992 u28 28),Z2640,Z2640⟩,⟨Z3651,(R (R Z7793 u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z5672,Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7279 u44 44) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3840⟩,⟨⟨(R Z994 u28 28),(R Z5312 u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2072,Z5833,Z2072,Z2072⟩,⟨(R u121 Z2955 121),Z7498,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4647 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4768 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u30 Z1078 30),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2136,(R Z5862 u127 127),Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R (R Z7561 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4940 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z5436 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2450 u127 127),(R Z6845 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3491,(R (R Z7723 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z620,(R Z5097 u84 84),Z620,Z620⟩,⟨(R u1 Z1672 1),(R (R Z5612 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,(R Z7085 u28 28),Z2666,Z2666⟩,⟨Z3719,Z7847,Z3719,Z3719⟩⟩,⟨⟨(R Z807 u96 96),Z5229,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1954,Z5711,Z1954,Z1954⟩,⟨Z2840,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2840,Z2840⟩,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z163,(R (R Z4829 u32 32) u96 96),Z163,Z163⟩,⟨Z1129,(R (R Z5372 u90 90) u127 127),Z1129,Z1129⟩,⟨Z2230,Z6752,Z2230,Z2230⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7596 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4980 u32 32) u96 96),Z453,Z453⟩,⟨Z1381,(R Z5508 u127 127),Z1381,Z1381⟩,⟨(R u57 Z2512 57),(R (R Z6880 u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z663,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),Z663,Z663⟩,⟨Z1791,(R (R Z5628 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2682,(R (R Z7141 u44 44) u108 108),Z2682,Z2682⟩,Z3775⟩,⟨⟨Z877,Z5249,Z877,Z877⟩,⟨(R u71 Z2010 71),Z5759,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2877 u127 127),Z7439,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4435 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R Z4858 u127 127),Z269,Z269⟩,⟨(R u71 Z1169 71),(R Z5390 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6789 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,(R (R Z7629 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z529,Z5017,Z529,Z529⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5550 u127 127),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u98 Z2602 98),Z6941,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3598,(R Z7767 u28 28),Z3598,Z3598⟩⟩,⟨⟨(R u7 Z713 7),(R Z5181 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1844 u34 34) u44 44),(R (R Z5644 u32 32) u96 96),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R Z2714 u84 84),(R (R Z7223 u44 44) u108 108),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3823⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5290,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2046,(R Z5806 u127 127),Z2046,Z2046⟩,⟨(R u128 Z2921 128),(R (R Z7479 u44 44) u108 108),(R u128 Z2921 128),(R u128 Z2921 128)⟩,Z4523⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4904 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5410 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2407,(R (R Z6814 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3390,Z7679,Z3390,Z3390⟩⟩,⟨⟨Z574,(R Z5071 u84 84),Z574,Z574⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5596 u32 32) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2646,(R (R Z7018 u44 44) u108 108),Z2646,Z2646⟩,⟨Z3658,Z7824,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z749 71),(R Z5199 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,(R Z5686 u127 127),Z1897,Z1897⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7287 u44 44) u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3860⟩,⟨⟨(R Z1046 u17 17),(R Z5323 u90 90),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2077,Z5844,Z2077,Z2077⟩,⟨(R u121 Z2962 121),(R (R Z7508 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z4786 u32 32) u90 90) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1087 30),(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R Z5867 u127 127),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z7566,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4947 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R (R Z5440 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,Z6854,Z2454,Z2454⟩,⟨Z3501,(R (R Z7728 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z629,(R (R Z5114 u84 84) u127 127),Z629,Z629⟩,⟨(R u98 Z1755 98),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2670,Z7105,Z2670,Z2670⟩,⟨Z3737,(R (R Z7851 u44 44) u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u81 (R u65 Z840 65) 81),(R (R Z5235 u32 32) u96 96),(R u81 (R u65 Z840 65) 81),(R u81 (R u65 Z840 65) 81)⟩,⟨Z1977,Z5722,Z1977,Z1977⟩,⟨Z2852,Z7381,Z2852,Z2852⟩,(R (R (R Z4261 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z185,(R (R Z4833 u32 32) u96 96),Z185,Z185⟩,⟨(R u7 Z1139 7),(R Z5377 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2235,Z6764,Z2235,Z2235⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7603,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R (R Z4984 u32 32) u96 96),(R (R (R Z487 u66 66) u73 73) u90 90),(R (R (R Z487 u66 66) u73 73) u90 90)⟩,⟨Z1388,(R (R Z5512 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u121 (R u81 Z2542 81) 121),(R Z6891 u28 28),(R u121 (R u81 Z2542 81) 121),(R u121 (R u81 Z2542 81) 121)⟩,⟨Z3550,(R Z7754 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z679,(R Z5133 u84 84),Z679,Z679⟩,⟨Z1808,(R (R Z5632 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2686,(R (R Z7168 u44 44) u108 108),Z2686,Z2686⟩,Z3782⟩,⟨⟨(R u81 Z897 81),Z5256,(R u81 Z897 81),(R u81 Z897 81)⟩,⟨(R u71 Z2018 71),Z5775,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z7443,Z2888,Z2888⟩,(R (R Z4445 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,Z4866,Z288,Z288⟩,⟨(R u71 Z1175 71),(R Z5395 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,Z6795,Z2334,Z2334⟩,⟨Z3355,(R Z7633 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z5022,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1484,Z5569,Z1484,Z1484⟩,⟨Z2619,(R (R Z6967 u44 44) u108 108),Z2619,Z2619⟩,⟨Z3611,Z7781,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R Z5185 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1850,(R (R Z5648 u32 32) u96 96),Z1850,Z1850⟩,⟨(R Z2718 u84 84),Z7245,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3827⟩,⟨⟨Z976,Z5296,Z976,Z976⟩,⟨Z2055,Z5812,Z2055,Z2055⟩,⟨(R Z2927 u118 118),(R (R Z7483 u44 44) u108 108),(R Z2927 u118 118),(R Z2927 u118 118)⟩,Z4579⟩⟩,⟨⟨⟨Z334,(R Z4915 u84 84),Z334,Z334⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5414 u90 90) u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2415,(R (R Z6825 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3428,(R Z7690 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z583,(R (R Z5078 u84 84) u90 90),Z583,Z583⟩,⟨Z1571,(R (R Z5600 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2652,Z7048,Z2652,Z2652⟩,⟨Z3672,(R (R Z7828 u44 44) u108 108),Z3672,Z3672⟩⟩,⟨⟨Z776,(R Z5205 u90 90),Z776,Z776⟩,⟨Z1911,Z5695,Z1911,Z1911⟩,⟨(R Z2771 u125 125),Z7295,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3864⟩,⟨⟨Z1051,(R Z5328 u90 90),Z1051,Z1051⟩,⟨Z2081,Z5850,Z2081,Z2081⟩,⟨(R u57 Z3019 57),(R (R Z7518 u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4797 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z5360 u90 90),Z1105,Z1105⟩,⟨Z2202,(R Z5872 u127 127),Z2202,Z2202⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7583,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4951 u90 90) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,Z5461,Z1372,Z1372⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6867,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3509,(R Z7735 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R (R Z5118 u32 32) u84 84) u96 96),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R (R Z5620 u32 32) u96 96),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2674,Z7125,Z2674,Z2674⟩,Z3756⟩,⟨⟨(R u81 (R u65 Z849 65) 81),(R (R Z5239 u32 32) u96 96),(R u81 (R u65 Z849 65) 81),(R u81 (R u65 Z849 65) 81)⟩,⟨(R u7 Z1987 7),Z5736,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2858,(R (R Z7394 u44 44) u108 108),Z2858,Z2858⟩,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z4837 u32 32) u96 96) u127 127),(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5381 u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2239 u108 108),Z6777,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3319,Z7615,Z3319,Z3319⟩⟩,⟨⟨Z493,(R (R Z4988 u32 32) u96 96),Z493,Z493⟩,⟨Z1392,(R (R Z5516 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2560,(R (R Z6913 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3568,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R Z699 u94 94),(R Z5141 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z5636 u32 32) u96 96),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2697,Z7185,Z2697,Z2697⟩,Z3787⟩,⟨⟨Z935,Z5274,Z935,Z935⟩,⟨(R u71 Z2023 71),Z5790,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7452 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4455 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4873,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1195,(R Z5400 u90 90),Z1195,Z1195⟩,⟨(R (R Z2344 u110 110) u125 125),Z6803,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3375,(R Z7645 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z547,Z5048,Z547,Z547⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5588 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2634,Z6977,Z2634,Z2634⟩,⟨Z3644,Z7789,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5189 u84 84) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1857 98),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2735,(R Z7255 u28 28),Z2735,Z2735⟩,Z3831⟩,⟨⟨Z983,Z5305,Z983,Z983⟩,⟨Z2062,Z5817,Z2062,Z2062⟩,⟨(R u57 Z2945 57),Z7490,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4921 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5418 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2429,(R (R Z6835 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3441,(R Z7696 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z593,(R (R Z5083 u84 84) u90 90),Z593,Z593⟩,⟨Z1590,(R (R Z5604 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2658,Z7063,Z2658,Z2658⟩,⟨Z3696,Z7834,Z3696,Z3696⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z5209 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5700,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2828,(R (R Z7303 u44 44) u108 108),Z2828,Z2828⟩,Z3880⟩,⟨⟨Z1058,(R Z5336 u90 90),Z1058,Z1058⟩,⟨(R u57 Z2089 57),Z5854,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R Z7528 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4756 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1073 u69 69),(R (R (R Z5344 u32 32) u90 90) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2115 121),(R Z5859 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),(R (R Z7557 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4932,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1293 30),(R (R Z5433 u32 32) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2440,(R Z6842 u28 28),Z2440,Z2440⟩,⟨Z3470,Z7703,Z3470,Z3470⟩⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5089 u32 32) u84 84) u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5609 u32 32) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2663,(R (R Z7078 u44 44) u108 108),Z2663,Z2663⟩,⟨Z3713,(R (R Z7844 u44 44) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z799,Z5225,Z799,Z799⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5705,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2834,(R (R Z7349 u44 44) u108 108),Z2834,Z2834⟩,Z3885⟩⟩,⟨⟨⟨Z141,(R (R Z4826 u32 32) u96 96),Z141,Z141⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5366 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2213 u44 44),Z6743,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7590 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z404 1),Z4975,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1377,(R Z5502 u127 127),Z1377,Z1377⟩,⟨(R (R Z2502 u108 108) u110 110),Z6876,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3521,(R Z7740 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z654,(R (R (R Z5123 u32 32) u84 84) u96 96),Z654,Z654⟩,⟨Z1787,(R (R Z5625 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2679,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2679,Z2679⟩,Z3762⟩,⟨⟨(R u81 Z859 81),(R (R Z5244 u32 32) u96 96),(R u81 Z859 81),(R u81 Z859 81)⟩,⟨(R u7 Z1996 7),(R Z5752 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,(R (R Z7419 u44 44) u108 108),Z2874,Z2874⟩,(R (R Z4427 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4850,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5387 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,Z6786,Z2310,Z2310⟩,⟨Z3335,Z7626,Z3335,Z3335⟩⟩,⟨⟨Z519,Z5005,Z519,Z519⟩,⟨(R (R Z1443 u90 90) u96 96),Z5530,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z6933,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨Z3575,(R (R (R Z7764 u28 28) u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z705,(R Z5174 u84 84),Z705,Z705⟩,⟨Z1837,(R (R Z5641 u32 32) u96 96),Z1837,Z1837⟩,⟨Z2706,Z7200,Z2706,Z2706⟩,Z3805⟩,⟨⟨(R u81 Z956 81),(R Z5284 u127 127),(R u81 Z956 81),(R u81 Z956 81)⟩,⟨Z2042,Z5800,Z2042,Z2042⟩,⟨(R u128 Z2912 128),(R (R Z7470 u44 44) u108 108),(R u128 Z2912 128),(R u128 Z2912 128)⟩,Z4487⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4891,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1206 u32 32),(R (R Z5407 u90 90) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2402,Z6809,Z2402,Z2402⟩,⟨Z3385,(R (R Z7674 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5067 u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5593 u32 32) u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2642,(R Z6994 u28 28),Z2642,Z2642⟩,⟨Z3653,Z7796,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z745 71),(R Z5196 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,(R Z5679 u127 127),Z1879,Z1879⟩,⟨(R Z2745 u61 61),(R (R Z7283 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3854⟩,⟨⟨(R Z995 u28 28),(R (R (R Z5314 u32 32) u90 90) u96 96),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2073,(R Z5837 u127 127),Z2073,Z2073⟩,⟨(R u121 Z2956 121),Z7499,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4659⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4770,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1079,Z1079⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z5864,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3058 121),(R (R Z7562 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4942 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R (R Z5437 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2451 u127 127),(R Z6846 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3495,Z7724,Z3495,Z3495⟩⟩,⟨⟨Z621,(R (R (R Z5102 u32 32) u84 84) u96 96),Z621,Z621⟩,⟨(R u98 Z1749 98),(R (R Z5613 u32 32) u96 96),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2667,(R (R Z7091 u44 44) u108 108),Z2667,Z2667⟩,⟨Z3722,Z7848,Z3722,Z3722⟩⟩,⟨⟨(R Z808 u96 96),Z5230,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u98 Z1957 98),Z5715,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2842,(R Z7360 u28 28),Z2842,Z2842⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z4830 u32 32) u96 96),Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z5373 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2232,Z6759,Z2232,Z2232⟩,⟨(R (R Z3234 u61 61) u64 64),Z7598,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4981 u32 32) u96 96),Z456,Z456⟩,⟨Z1384,(R (R Z5509 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u57 Z2518 57),Z6881,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R Z7751 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u30 Z664 30),(R Z5128 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1796,(R (R Z5629 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2683,(R (R Z7159 u44 44) u108 108),Z2683,Z2683⟩,Z3776⟩,⟨⟨Z879,Z5251,Z879,Z879⟩,⟨(R u71 Z2012 71),Z5761,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,(R (R Z7440 u44 44) u108 108),Z2878,Z2878⟩,(R (R Z4437 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,Z4863,Z270,Z270⟩,⟨(R u71 Z1171 71),(R Z5391 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6790,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z7630,Z3351,Z3351⟩⟩,⟨⟨Z538,Z5018,Z538,Z538⟩,⟨Z1447,Z5553,Z1447,Z1447⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z6942 u44 44) u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3603,(R Z7768 u28 28),Z3603,Z3603⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5182 u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1845 98),(R (R Z5645 u32 32) u96 96),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2715 u84 84),(R Z7228 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3824⟩,⟨⟨Z971,(R Z5291 u127 127),Z971,Z971⟩,⟨Z2047,Z5809,Z2047,Z2047⟩,⟨(R u128 Z2922 128),Z7480,(R u128 Z2922 128),(R u128 Z2922 128)⟩,Z4527⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4905 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5411 u90 90) u127 127),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2408,Z6815,Z2408,Z2408⟩,⟨Z3422,(R (R Z7683 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z575,(R (R Z5072 u84 84) u127 127),Z575,Z575⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R (R Z5597 u32 32) u96 96) u127 127),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2647,(R (R Z7032 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3663,Z7825,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z751 71),(R Z5202 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1899,Z5691,Z1899,Z1899⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7288 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3861⟩,⟨⟨(R Z1048 u17 17),(R Z5325 u90 90),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2078,Z5845,Z2078,Z2078⟩,⟨(R u121 Z2963 121),(R Z7512 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4711⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4794 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5352 u90 90),Z1088,Z1088⟩,⟨(R u98 Z2171 98),(R Z5868 u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3071,(R Z7578 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),(R Z4948 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1368,(R (R Z5441 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2463,Z6863,Z2463,Z2463⟩,⟨Z3503,(R (R Z7729 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z635,(R (R (R Z5115 u32 32) u84 84) u96 96),Z635,Z635⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z5617 u32 32) u96 96),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2671,(R (R Z7114 u44 44) u108 108),Z2671,Z2671⟩,⟨Z3738,Z7852,Z3738,Z3738⟩⟩,⟨⟨(R u81 (R u65 Z843 65) 81),(R (R Z5236 u32 32) u96 96),(R u81 (R u65 Z843 65) 81),(R u81 (R u65 Z843 65) 81)⟩,⟨(R u7 Z1981 7),Z5723,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2854,(R (R Z7388 u44 44) u108 108),Z2854,Z2854⟩,(R (R (R Z4263 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R (R Z4834 u32 32) u96 96),(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5378 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2236 u108 108),(R Z6769 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7604,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R (R Z4985 u32 32) u96 96),(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z490 u66 66) u73 73) u90 90)⟩,⟨Z1389,(R (R Z5513 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u121 Z2544 121),(R (R Z6897 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3560,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3560,Z3560⟩⟩,⟨⟨Z680,(R Z5135 u84 84),Z680,Z680⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z5633 u32 32) u96 96),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2693,(R (R Z7169 u44 44) u108 108),Z2693,Z2693⟩,Z3783⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5257 u127 127),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R Z5778 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2897,(R Z7444 u28 28),Z2897,Z2897⟩,(R (R Z4447 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,(R Z4867 u127 127),Z289,Z289⟩,⟨Z1182,(R (R Z5396 u90 90) u127 127),Z1182,Z1182⟩,⟨Z2336,(R Z6796 u28 28),Z2336,Z2336⟩,⟨Z3357,Z7634,Z3357,Z3357⟩⟩,⟨⟨(R Z544 u67 67),Z5029,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1485,(R Z5576 u127 127),Z1485,Z1485⟩,⟨Z2620,Z6973,Z2620,Z2620⟩,⟨Z3613,(R (R Z7783 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5186 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1851,(R (R (R Z5649 u32 32) u96 96) u127 127),Z1851,Z1851⟩,⟨Z2719,(R Z7248 u28 28),Z2719,Z2719⟩,Z3828⟩,⟨⟨Z977,(R Z5297 u127 127),Z977,Z977⟩,⟨Z2058,(R Z5813 u127 127),Z2058,Z2058⟩,⟨(R u57 Z2939 57),(R (R Z7484 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4916 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5415 u90 90),Z1235,Z1235⟩,⟨Z2417,(R Z6829 u28 28),Z2417,Z2417⟩,⟨Z3434,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z584,(R (R Z5080 u84 84) u90 90),Z584,Z584⟩,⟨Z1572,(R (R Z5601 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2655,(R (R Z7049 u44 44) u108 108),Z2655,Z2655⟩,⟨Z3675,(R (R Z7829 u44 44) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R Z779 u32 32),(R Z5206 u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5696,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2825,(R Z7297 u28 28),Z2825,Z2825⟩,Z3866⟩,⟨⟨Z1053,(R Z5330 u90 90),Z1053,Z1053⟩,⟨Z2082,(R Z5851 u127 127),Z2082,Z2082⟩,⟨(R u57 Z3020 57),Z7520,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4738 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4798 u90 90) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z5361 u90 90),Z1108,Z1108⟩,⟨Z2204,Z6719,Z2204,Z2204⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7584 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4953 u32 32) u96 96),Z386,Z386⟩,⟨Z1373,Z5474,Z1373,Z1373⟩,⟨(R u128 Z2488 128),Z6869,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3512,(R Z7736 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R (R Z5119 u32 32) u84 84) u96 96),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R Z5621 u32 32) u96 96),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2675,Z7126,Z2675,Z2675⟩,Z3758⟩,⟨⟨(R u81 (R u65 Z851 65) 81),(R (R Z5240 u32 32) u96 96),(R u81 (R u65 Z851 65) 81),(R u81 (R u65 Z851 65) 81)⟩,⟨(R u7 Z1990 7),(R Z5737 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,Z7398,Z2863,Z2863⟩,(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4844,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5382 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2240 u108 108),Z6779,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3322,Z7616,Z3322,Z3322⟩⟩,⟨⟨Z503,(R (R Z4989 u32 32) u96 96),Z503,Z503⟩,⟨Z1393,(R (R Z5517 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z6920,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3569,(R Z7760 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5152 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1818,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1818,Z1818⟩,⟨Z2698,Z7191,Z2698,Z2698⟩,Z3789⟩,⟨⟨(R Z938 u17 17),Z5275,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2024,Z5794,Z2024,Z2024⟩,⟨(R (R Z2904 u54 54) u64 64),Z7456,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4875 u127 127),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1198,(R Z5401 u90 90),Z1198,Z1198⟩,⟨(R (R Z2345 u110 110) u125 125),Z6804,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3376,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z548,(R (R (R Z5060 u32 32) u84 84) u96 96),Z548,Z548⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5589 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2635,(R (R Z6978 u44 44) u108 108),Z2635,Z2635⟩,⟨Z3645,Z7790,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z736 71),(R Z5190 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1860 98),Z5661,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7258,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3833⟩,⟨⟨Z986,(R Z5306 u127 127),Z986,Z986⟩,⟨Z2067,Z5821,Z2067,Z2067⟩,⟨(R u57 Z2946 57),(R Z7491 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4623⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4924 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1256 u17 17),Z5428,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2431,Z6836,Z2431,Z2431⟩,⟨Z3445,Z7699,Z3445,Z3445⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z5084 u84 84) u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1591,(R (R Z5605 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2659,(R (R Z7064 u44 44) u108 108),Z2659,Z2659⟩,⟨Z3707,(R (R Z7837 u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨Z785,(R Z5221 u127 127),Z785,Z785⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z5701 u127 127),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2829,Z7338,Z2829,Z2829⟩,Z3881⟩,⟨⟨(R u81 Z1060 81),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u81 Z1060 81),(R u81 Z1060 81)⟩,⟨(R u57 Z2091 57),Z5855,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3030 57),(R Z7529 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4758 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z5860,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),Z7559,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4936 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u30 Z1305 30),(R (R Z5434 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2448 u127 127),(R Z6843 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3471,(R (R Z7714 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z599,(R Z5092 u84 84),Z599,Z599⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5610 u32 32) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2664,Z7080,Z2664,Z2664⟩,⟨Z3715,(R (R Z7845 u44 44) u108 108),Z3715,Z3715⟩⟩,⟨⟨Z802,Z5226,Z802,Z802⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z5706 u127 127),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z2836,(R Z7355 u28 28),Z2836,Z2836⟩,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨⟨Z161,(R (R Z4827 u32 32) u96 96),Z161,Z161⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5370 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2226,(R (R Z6744 u44 44) u108 108),Z2226,Z2226⟩,⟨Z3231,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨Z440,Z4977,Z440,Z440⟩,⟨Z1378,(R Z5505 u127 127),Z1378,Z1378⟩,⟨Z2507,(R (R Z6878 u44 44) u108 108),Z2507,Z2507⟩,⟨Z3522,(R Z7748 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u30 Z655 30),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1788,(R (R Z5626 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2680,(R Z7134 u28 28),Z2680,Z2680⟩,Z3763⟩,⟨⟨Z864,(R (R Z5245 u32 32) u96 96),Z864,Z864⟩,⟨(R u7 Z1997 7),Z5753,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2875 u127 127),Z7421,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4429 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,Z4851,Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5388 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6787,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,(R (R Z7627 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z525,Z5009,Z525,Z525⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5531 u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u98 Z2589 98),Z6934,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3577,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z707 7),(R Z5178 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1839 u34 34) u44 44),(R (R (R Z5642 u32 32) u96 96) u127 127),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z2709,(R (R Z7211 u44 44) u108 108),Z2709,Z2709⟩,Z3806⟩,⟨⟨(R u81 Z958 81),Z5285,(R u81 Z958 81),(R u81 Z958 81)⟩,⟨Z2044,(R Z5801 u127 127),Z2044,Z2044⟩,⟨(R u128 Z2913 128),Z7471,(R u128 Z2913 128),(R u128 Z2913 128)⟩,Z4499⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4897 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,(R Z5408 u90 90),Z1212,Z1212⟩,⟨Z2404,Z6811,Z2404,Z2404⟩,⟨Z3386,Z7675,Z3386,Z3386⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5068 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5594 u32 32) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2644,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2644,Z2644⟩,⟨Z3654,Z7821,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z746 71),(R Z5197 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1885,Z5680,Z1885,Z1885⟩,⟨Z2757,Z7284,Z2757,Z2757⟩,Z3858⟩,⟨⟨Z1023,(R Z5318 u90 90),Z1023,Z1023⟩,⟨Z2074,Z5841,Z2074,Z2074⟩,⟨(R u121 Z2957 121),Z7500,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4771 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u30 Z1081 30),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5865 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R (R Z7563 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4943 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R (R Z5438 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2452 u127 127),(R Z6847 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3498,Z7725,Z3498,Z3498⟩⟩,⟨⟨Z625,(R Z5104 u84 84),Z625,Z625⟩,⟨(R u98 Z1750 98),(R (R Z5614 u32 32) u96 96),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2668,Z7096,Z2668,Z2668⟩,⟨Z3733,(R (R Z7849 u44 44) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R Z809 u96 96),Z5233,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u98 Z1963 98),Z5718,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2843,(R (R Z7366 u44 44) u108 108),Z2843,Z2843⟩,(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨Z165,(R (R Z4831 u32 32) u96 96),Z165,Z165⟩,⟨(R u7 Z1135 7),(R Z5374 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,(R (R Z6760 u44 44) u108 108),Z2233,Z2233⟩,⟨(R (R Z3235 u61 61) u64 64),Z7600,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4982 u32 32) u96 96),Z459,Z459⟩,⟨Z1385,(R (R Z5510 u32 32) u96 96),Z1385,Z1385⟩,⟨(R u121 Z2535 121),Z6882,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,(R Z7752 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u30 Z666 30),(R Z5130 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1797,(R (R Z5630 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2684,(R (R Z7163 u44 44) u108 108),Z2684,Z2684⟩,Z3778⟩,⟨⟨Z882,Z5253,Z882,Z882⟩,⟨(R u71 Z2013 71),Z5766,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2884,Z7441,Z2884,Z2884⟩,(R (R Z4439 u32 32) u96 96)⟩⟩,⟨⟨⟨Z271,Z4864,Z271,Z271⟩,⟨(R u71 Z1172 71),(R Z5393 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2321 u61 61),Z6791,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z7631,Z3352,Z3352⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5019,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u30 Z1449 30),Z5562,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2613,Z6950,Z2613,Z2613⟩,⟨Z3606,(R (R Z7778 u44 44) u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z716 7),(R Z5183 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1847 98),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2716 u84 84),(R (R Z7234 u44 44) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3825⟩,⟨⟨Z973,Z5292,Z973,Z973⟩,⟨Z2053,(R Z5810 u127 127),Z2053,Z2053⟩,⟨Z2923,Z7481,Z2923,Z2923⟩,Z4539⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1231 u84 84),(R Z5412 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2411,Z6816,Z2411,Z2411⟩,⟨Z3425,Z7685,Z3425,Z3425⟩⟩,⟨⟨Z578,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z578,Z578⟩,⟨Z1553,(R (R Z5598 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2649,(R (R Z7033 u44 44) u108 108),Z2649,Z2649⟩,⟨Z3668,Z7826,Z3668,Z3668⟩⟩,⟨⟨Z758,(R Z5203 u90 90),Z758,Z758⟩,⟨Z1900,(R Z5692 u127 127),Z1900,Z1900⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7289 u44 44) u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3862⟩,⟨⟨(R Z1049 u17 17),(R (R Z5326 u90 90) u127 127),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2079,(R Z5846 u127 127),Z2079,Z2079⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7513,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4719 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4795 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1090 30),(R Z5355 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5869,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7579,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4949 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1369,Z1369⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6865 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3505,Z7730,Z3505,Z3505⟩⟩,⟨⟨Z641,(R (R (R Z5116 u32 32) u84 84) u96 96),Z641,Z641⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z5618 u32 32) u96 96),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2672,(R Z7118 u28 28),Z2672,Z2672⟩,Z3739⟩,⟨⟨(R u81 (R u65 Z845 65) 81),(R (R Z5237 u32 32) u96 96),(R u81 (R u65 Z845 65) 81),(R u81 (R u65 Z845 65) 81)⟩,⟨(R u7 Z1984 7),(R Z5724 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2855,Z7389,Z2855,Z2855⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z4835 u32 32) u96 96),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u7 Z1143 7),(R Z5379 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2237 u108 108),Z6772,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7613,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),(R (R Z4986 u32 32) u96 96),(R (R (R Z491 u66 66) u73 73) u90 90),(R (R (R Z491 u66 66) u73 73) u90 90)⟩,⟨Z1390,(R (R Z5514 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u121 (R u81 Z2548 81) 121),Z6904,(R u121 (R u81 Z2548 81) 121),(R u121 (R u81 Z2548 81) 121)⟩,⟨Z3563,(R Z7756 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z683,(R Z5136 u84 84),Z683,Z683⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z5634 u32 32) u96 96),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2694,Z7171,Z2694,Z2694⟩,Z3784⟩,⟨⟨Z917,(R Z5267 u127 127),Z917,Z917⟩,⟨(R u71 Z2021 71),Z5786,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,Z4868,Z293,Z293⟩,⟨Z1189,(R Z5397 u90 90),Z1189,Z1189⟩,⟨Z2339,Z6801,Z2339,Z2339⟩,⟨Z3372,(R (R Z7639 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z5039,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨Z1487,(R Z5583 u127 127),Z1487,Z1487⟩,⟨Z2623,Z6975,Z2623,Z2623⟩,⟨Z3620,(R (R Z7787 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R Z5187 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1854,(R (R Z5650 u32 32) u96 96),Z1854,Z1854⟩,⟨Z2731,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2731,Z2731⟩,Z3829⟩,⟨⟨Z980,Z5300,Z980,Z980⟩,⟨Z2059,(R Z5815 u127 127),Z2059,Z2059⟩,⟨(R u57 Z2940 57),(R (R Z7485 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4595⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4917 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R (R Z5416 u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2423,Z6830,Z2423,Z2423⟩,⟨Z3437,(R Z7694 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z586,(R (R Z5081 u84 84) u90 90),Z586,Z586⟩,⟨(R Z1574 u32 32),(R (R Z5602 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2656,Z7051,Z2656,Z2656⟩,⟨Z3677,Z7830,Z3677,Z3677⟩⟩,⟨⟨Z780,(R (R Z5207 u90 90) u127 127),Z780,Z780⟩,⟨(R (R Z1920 u69 69) u97 97),Z5698,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2826,Z7300,Z2826,Z2826⟩,Z3868⟩,⟨⟨(R u81 Z1054 81),(R Z5334 u90 90),(R u81 Z1054 81),(R u81 Z1054 81)⟩,⟨Z2083,(R Z5852 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z7522 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4800 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5362 u90 90) u127 127),Z1114,Z1114⟩,⟨Z2207,Z6735,Z2207,Z2207⟩,⟨(R u128 Z3102 128),Z7585,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4961,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,Z5479,Z1374,Z1374⟩,⟨Z2489,Z6872,Z2489,Z2489⟩,⟨Z3515,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R (R Z5120 u32 32) u84 84) u96 96),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1765,(R (R Z5622 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2676,(R Z7128 u28 28),Z2676,Z2676⟩,Z3759⟩,⟨⟨(R u81 (R u65 Z853 65) 81),(R (R Z5241 u32 32) u96 96),(R u81 (R u65 Z853 65) 81),(R u81 (R u65 Z853 65) 81)⟩,⟨(R u7 Z1992 7),(R Z5742 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,(R (R Z7407 u44 44) u108 108),Z2864,Z2864⟩,(R (R Z4421 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4846,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5383 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2241,Z6780,Z2241,Z2241⟩,⟨Z3326,(R (R Z7623 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z514,(R (R (R Z4990 u32 32) u96 96) u127 127),Z514,Z514⟩,⟨Z1430,(R (R Z5518 u32 32) u96 96),Z1430,Z1430⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6922 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3570,(R Z7761 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5156 u84 84) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1824,(R (R Z5638 u32 32) u96 96),Z1824,Z1824⟩,⟨Z2700,(R Z7192 u28 28),Z2700,Z2700⟩,Z3792⟩,⟨⟨(R Z940 u17 17),(R Z5276 u127 127),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2030,Z5796,Z2030,Z2030⟩,⟨(R u128 Z2909 128),(R (R Z7457 u44 44) u108 108),(R u128 Z2909 128),(R u128 Z2909 128)⟩,(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4876,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1201,(R (R Z5402 u90 90) u127 127),Z1201,Z1201⟩,⟨(R (R Z2346 u110 110) u125 125),Z6805,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3378,(R Z7649 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z551,(R Z5061 u84 84),Z551,Z551⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5590 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2637,Z6983,Z2637,Z2637⟩,⟨Z3647,(R (R Z7791 u44 44) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5191 u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1863,Z5667,Z1863,Z1863⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7261 u44 44) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3835⟩,⟨⟨Z989,Z5308,Z989,Z989⟩,⟨Z2068,Z5826,Z2068,Z2068⟩,⟨(R u57 Z2947 57),Z7496,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4635⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4927,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z5429,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2432,Z6837,Z2432,Z2432⟩,⟨Z3446,Z7700,Z3446,Z3446⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5085 u84 84) u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1600 u96 96),(R (R Z5606 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2660,Z7071,Z2660,Z2660⟩,⟨Z3708,(R (R Z7838 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨Z788,(R (R Z5222 u32 32) u96 96),Z788,Z788⟩,⟨Z1924,Z5702,Z1924,Z1924⟩,⟨Z2830,Z7340,Z2830,Z2830⟩,Z3882⟩,⟨⟨(R u81 Z1062 81),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u81 Z1062 81),(R u81 Z1062 81)⟩,⟨(R u57 Z2093 57),(R Z5856 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3031 57),(R Z7530 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4759 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1077,Z1077⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5861 u127 127),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u121 Z3047 121),Z7560,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5435 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2449,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2449,Z2449⟩,⟨Z3472,Z7716,Z3472,Z3472⟩⟩,⟨⟨Z609,(R Z5095 u84 84),Z609,Z609⟩,⟨(R Z1605 u127 127),(R (R Z5611 u32 32) u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2665,Z7081,Z2665,Z2665⟩,⟨Z3716,Z7846,Z3716,Z3716⟩⟩,⟨⟨(R Z805 u96 96),Z5228,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u98 Z1951 98),(R Z5707 u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2839,(R Z7357 u28 28),Z2839,Z2839⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R Z4828 u32 32) u96 96),Z162,Z162⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5371 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2228,Z6746,Z2228,Z2228⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7595 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4979 u32 32) u96 96),Z452,Z452⟩,⟨Z1379,(R Z5507 u127 127),Z1379,Z1379⟩,⟨(R u57 Z2509 57),(R (R Z6879 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7749 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z657,(R (R (R Z5125 u32 32) u84 84) u96 96),Z657,Z657⟩,⟨Z1790,(R (R Z5627 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2681,(R Z7136 u28 28),Z2681,Z2681⟩,Z3764⟩,⟨⟨Z875,(R (R (R Z5246 u32 32) u96 96) u127 127),Z875,Z875⟩,⟨(R u71 Z2007 71),Z5754,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u127 127),Z7437,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4431 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,Z4856,Z268,Z268⟩,⟨(R u71 Z1167 71),(R (R Z5389 u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6788,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,(R (R Z7628 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z526,Z5016,Z526,Z526⟩,⟨(R (R Z1445 u84 84) u96 96),Z5544,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u98 Z2596 98),(R Z6936 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3579,(R Z7766 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z710 7),(R Z5180 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1842 u34 34) u44 44),(R (R Z5643 u32 32) u96 96),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨Z2713,Z7212,Z2713,Z2713⟩,Z3808⟩,⟨⟨Z961,Z5288,Z961,Z961⟩,⟨Z2045,Z5803,Z2045,Z2045⟩,⟨Z2914,Z7472,Z2914,Z2914⟩,(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4902 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,(R Z5409 u90 90),Z1224,Z1224⟩,⟨Z2406,Z6813,Z2406,Z2406⟩,⟨Z3388,(R (R Z7678 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z573,(R Z5070 u84 84),Z573,Z573⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5595 u32 32) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2645,(R Z6999 u28 28),Z2645,Z2645⟩,⟨Z3656,(R (R Z7823 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z748 71),(R Z5198 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,Z5685,Z1894,Z1894⟩,⟨Z2761,Z7285,Z2761,Z2761⟩,Z3859⟩,⟨⟨(R Z1044 u17 17),(R Z5322 u90 90),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2075,(R Z5842 u127 127),Z2075,Z2075⟩,⟨(R u121 Z2961 121),Z7503,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4671 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4774,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1082,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1082,Z1082⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z5866,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z7564,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4946 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),(R (R Z5439 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2453 u127 127),(R (R Z6852 u44 44) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3500,(R (R Z7727 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z628,(R Z5111 u84 84),Z628,Z628⟩,⟨(R u98 Z1752 98),(R (R Z5615 u32 32) u96 96),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2669,(R (R Z7103 u44 44) u108 108),Z2669,Z2669⟩,⟨Z3735,(R (R Z7850 u44 44) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R Z810 u96 96),(R Z5234 u127 127),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5719,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2848,Z7367,Z2848,Z2848⟩,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨Z166,(R (R Z4832 u32 32) u96 96),Z166,Z166⟩,⟨(R u7 Z1137 7),(R Z5375 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2234,Z6762,Z2234,Z2234⟩,⟨(R u128 (R u126 Z3301 126) 128),(R (R Z7601 u44 44) u108 108),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z479,(R (R Z4983 u32 32) u96 96),Z479,Z479⟩,⟨Z1386,(R (R Z5511 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u121 Z2538 121),Z6883,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3547,(R Z7753 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u30 Z669 30),(R Z5132 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1799,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1799,Z1799⟩,⟨Z2685,Z7164,Z2685,Z2685⟩,Z3780⟩,⟨⟨(R Z887 u17 17),Z5254,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R u71 Z2016 71),(R Z5767 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2885,Z7442,Z2885,Z2885⟩,(R (R Z4443 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,Z4865,Z287,Z287⟩,⟨(R u71 Z1174 71),(R Z5394 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2332,Z6793,Z2332,Z2332⟩,⟨Z3353,Z7632,Z3353,Z3353⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z5020 u127 127),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨Z1461,(R Z5565 u127 127),Z1461,Z1461⟩,⟨Z2616,(R (R Z6955 u44 44) u108 108),Z2616,Z2616⟩,⟨Z3610,Z7780,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R Z5184 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1848 98),(R (R Z5647 u32 32) u96 96),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2717 u84 84),(R (R Z7244 u44 44) u108 108),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3826⟩,⟨⟨Z974,Z5293,Z974,Z974⟩,⟨Z2054,Z5811,Z2054,Z2054⟩,⟨(R u128 Z2924 128),Z7482,(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4911 u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5413 u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2413,Z6817,Z2413,Z2413⟩,⟨Z3427,(R Z7688 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z580,(R (R Z5076 u84 84) u90 90),Z580,Z580⟩,⟨Z1566,(R (R Z5599 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2651,(R Z7043 u28 28),Z2651,Z2651⟩,⟨Z3671,(R (R Z7827 u44 44) u108 108),Z3671,Z3671⟩⟩,⟨⟨Z771,(R Z5204 u90 90),Z771,Z771⟩,⟨Z1905,Z5693,Z1905,Z1905⟩,⟨(R (R Z2770 u118 118) u125 125),Z7291,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3863⟩,⟨⟨(R u81 Z1050 81),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u81 Z1050 81),(R u81 Z1050 81)⟩,⟨Z2080,Z5848,Z2080,Z2080⟩,⟨Z3018,Z7517,Z3018,Z3018⟩,(R Z4727 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4796 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R Z5358 u90 90),Z1103,Z1103⟩,⟨Z2189,(R Z5871 u127 127),Z2189,Z2189⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7581,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4950 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1370,(R Z5453 u127 127),Z1370,Z1370⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6866,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3506,(R Z7734 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R (R Z5117 u32 32) u84 84) u96 96),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R (R Z5619 u32 32) u96 96),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2673,(R (R Z7124 u44 44) u108 108),Z2673,Z2673⟩,Z3754⟩,⟨⟨(R u81 (R u65 Z847 65) 81),(R (R Z5238 u32 32) u96 96),(R u81 (R u65 Z847 65) 81),(R u81 (R u65 Z847 65) 81)⟩,⟨(R u7 Z1986 7),Z5725,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2857,(R (R Z7393 u44 44) u108 108),Z2857,Z2857⟩,(R (R Z4317 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R (R Z4836 u32 32) u96 96),(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5380 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2238 u108 108),Z6774,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,(R (R Z7614 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z4987 u32 32) u96 96),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1391,(R (R Z5515 u32 32) u96 96),Z1391,Z1391⟩,⟨(R u121 (R u81 Z2551 81) 121),Z6905,(R u121 (R u81 Z2551 81) 121),(R u121 (R u81 Z2551 81) 121)⟩,⟨Z3564,(R Z7757 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z689,(R (R Z5137 u84 84) u127 127),Z689,Z689⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z5635 u32 32) u96 96),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2695,Z7179,Z2695,Z2695⟩,Z3786⟩,⟨⟨Z926,Z5269,Z926,Z926⟩,⟨(R u71 Z2022 71),(R Z5788 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7451 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4453 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4869,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1194,(R Z5399 u90 90),Z1194,Z1194⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6802 u44 44) u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3373,(R Z7643 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z546,(R Z5041 u127 127),Z546,Z546⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5587 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2632,Z6976,Z2632,Z2632⟩,⟨Z3642,Z7788,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z725 7),(R Z5188 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1856 98),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2732,(R Z7254 u28 28),Z2732,Z2732⟩,Z3830⟩,⟨⟨Z982,(R Z5302 u127 127),Z982,Z982⟩,⟨Z2061,(R Z5816 u127 127),Z2061,Z2061⟩,⟨(R u57 Z2941 57),Z7488,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4607⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4918 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5417 u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2428,Z6832,Z2428,Z2428⟩,⟨Z3439,(R Z7695 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z589,(R (R Z5082 u84 84) u90 90),Z589,Z589⟩,⟨(R Z1577 u32 32),(R (R Z5603 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2657,(R Z7058 u28 28),Z2657,Z2657⟩,⟨Z3689,Z7831,Z3689,Z3689⟩⟩,⟨⟨(R Z781 u32 32),Z5208,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1921 u69 69),Z5699,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2827,Z7302,Z2827,Z2827⟩,Z3875⟩,⟨⟨(R u81 Z1056 81),(R Z5335 u90 90),(R u81 Z1056 81),(R u81 Z1056 81)⟩,⟨(R u57 Z2086 57),Z5853,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4813 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5363 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2210 u44 44),Z6737,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 Z3104 128),Z7586,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4966 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5491,Z1375,Z1375⟩,⟨(R u128 Z2490 128),(R (R Z6874 u44 44) u108 108),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3517,(R Z7738 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z652,(R (R (R Z5121 u32 32) u84 84) u96 96),Z652,Z652⟩,⟨Z1767,(R (R Z5623 u32 32) u96 96),Z1767,Z1767⟩,⟨Z2677,(R Z7130 u28 28),Z2677,Z2677⟩,Z3760⟩,⟨⟨(R u81 (R u65 Z854 65) 81),(R (R Z5242 u32 32) u96 96),(R u81 (R u65 Z854 65) 81),(R u81 (R u65 Z854 65) 81)⟩,⟨(R u7 Z1993 7),Z5750,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2872 u127 127),Z7409,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4423 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4847,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5384 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,Z6781,Z2295,Z2295⟩,⟨Z3328,Z7624,Z3328,Z3328⟩⟩,⟨⟨Z515,Z4995,Z515,Z515⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5519 u32 32) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2584 u34 34) u58 58),Z6927,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3572,(R Z7762 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5158 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1825,(R (R Z5639 u32 32) u96 96),Z1825,Z1825⟩,⟨Z2703,Z7197,Z2703,Z2703⟩,Z3801⟩,⟨⟨(R Z943 u17 17),Z5277,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2036,Z5798,Z2036,Z2036⟩,⟨Z2910,Z7468,Z2910,Z2910⟩,(R (R (R Z4467 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4882 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u32 32),(R Z5405 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2347 u125 125),Z6807,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,(R Z7650 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z557,(R Z5064 u84 84),Z557,Z557⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5591 u32 32) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2638,(R (R Z6988 u44 44) u108 108),Z2638,Z2638⟩,⟨Z3649,(R (R Z7792 u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5192 u84 84) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1869 u108 108),Z5669,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7262,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3837⟩,⟨⟨(R Z992 u28 28),(R Z5309 u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2071,(R Z5827 u127 127),Z2071,Z2071⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7497 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4639⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4928,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u81 Z1276 81) 121),(R (R Z5431 u32 32) u96 96),(R u121 (R u81 Z1276 81) 121),(R u121 (R u81 Z1276 81) 121)⟩,⟨Z2434,(R Z6839 u28 28),Z2434,Z2434⟩,⟨Z3447,(R (R Z7701 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5086 u84 84) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R (R Z5607 u32 32) u96 96) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2661,(R Z7072 u28 28),Z2661,Z2661⟩,⟨Z3710,Z7840,Z3710,Z3710⟩⟩,⟨⟨Z795,Z5223,Z795,Z795⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5703,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2831,(R Z7343 u28 28),Z2831,Z2831⟩,Z3883⟩,⟨⟨Z1064,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1064,Z1064⟩,⟨(R u57 Z2095 57),Z5857,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R (R Z7535 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4750 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34924 ok34924)
