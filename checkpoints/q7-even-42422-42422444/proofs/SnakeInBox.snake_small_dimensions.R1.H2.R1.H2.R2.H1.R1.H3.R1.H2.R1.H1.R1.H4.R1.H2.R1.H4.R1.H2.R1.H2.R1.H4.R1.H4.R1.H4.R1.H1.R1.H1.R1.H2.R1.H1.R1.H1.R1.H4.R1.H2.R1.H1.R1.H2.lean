import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s22617 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 9150404801462079504412) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 123152819290202) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 8191246178216592326704) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 7526974222789667537028) (lf 109962706092076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819292319) (lf 7305586267904576503816) (lf 12819292319) (lf 12819292319)) (lf 123160269340830) (lf 3359067)) (node (node (lf 963870385950048390) (lf 8486403099391829803072) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023060679) (lf 8781623031379431981064) (lf 127008023060679) (lf 127008023060679)) (lf 1908841) (lf 196619)) (node (node (lf 2885984291) (lf 954875278705459276) (lf 2885984291) (lf 2885984291)) (node (lf 14966972615) (lf 8560036935707285307424) (lf 14966972615) (lf 14966972615)) (lf 1657386792527921200) (lf 954857684640038936))) (node (node (node (lf 7158066364012550996100) (lf 8412634117704157593628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719405) (lf 1117015860944175200) (lf 3288719405) (lf 3288719405)) (node (lf 66526963769369) (lf 8560199086184591867974) (lf 66526963769369) (lf 66526963769369)) (lf 3522841)) (node (node (lf 1433759) (lf 963864885371519020) (lf 1433759) (lf 1433759)) (node (lf 5570617411) (lf 8560009900915381501960) (lf 5570617411) (lf 5570617411)) (lf 15101272225) (lf 3539301)) (node (node (lf 1286173) (lf 1008911876761583680) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 8560081960708442816524) (lf 48933166948361) (lf 48933166948361)) (lf 66528037642313) (lf 12214919222)) (node (node (lf 127005875364007) (lf 9150611993433217990732) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 8781695102167609573408) (lf 1728595) (lf 1728595)) (lf 958549) (lf 1116998268757737496))) (node (node (node (lf 581639) (lf 85769423896604) (lf 581639) (lf 581639)) (node (lf 105564995944592) (lf 136347495825514) (lf 105564995944592) (lf 105564995944592)) (lf 1117012018962530504) (lf 3359031)) (node (node (lf 11879587985) (lf 94565517049900) (lf 11879587985) (lf 11879587985)) (node (lf 55531042086981) (lf 7453232278088559411208) (lf 55531042086981) (lf 55531042086981)) (lf 107598678076771388835266596) (lf 3539313)) (node (node (lf 6375596059) (lf 7896161336625625464904) (lf 6375596059) (lf 6375596059)) (node (lf 15638012041) (lf 972859988789985302) (lf 15638012041) (lf 15638012041)) (lf 109412288176133265261609002) (lf 14228217940)) (node (node (lf 1333122666856742920) (lf 117661971955796) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 12544308436063486623812) (lf 972886377069330468) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1693419988264583272) (lf 1117009263874179096))) (node (node (node (lf 221195) (lf 136349911810076) (lf 221195) (lf 221195)) (node (lf 2039991) (lf 1071978764957499486) (lf 2039991) (lf 2039991)) (lf 6241820701) (lf 3408201)) (node (node (lf 14295474309) (lf 8486466144289054965814) (lf 14295474309) (lf 14295474309)) (node (lf 8412670172896167502018) (lf 8560081958509419560968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 108203214755541699262988326) (lf 3441021)) (node (node (lf 53328528777241) (lf 1026930673720262728) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758931085) (lf 7969876227838769135638) (lf 13758931085) (lf 13758931085)) (lf 130307430383788) (lf 1117019160485757030)) (node (node (lf 33538393350181) (lf 116555749605460) (lf 33538393350181) (lf 33538393350181)) (node (lf 103367511432038939215151174) (lf 8191246172719034187814) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 761917) (lf 126451354222616)))) (node (node (node (node (lf 1204357) (lf 7896071240443822080028) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 15301640282) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348761) (lf 8781695110963702595632) (lf 53332287348761) (lf 53332287348761)) (lf 3162383)) (node (node (lf 81605370723245044590002182) (lf 8412634126500250615852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1441187619047702560) (lf 693629111821877256) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1843297) (lf 3490139)) (node (node (lf 48929945346057) (lf 7896161332227578953792) (lf 48929945346057) (lf 48929945346057)) (node (lf 8486430125394151096454) (lf 6272568601973985820684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047274597) (lf 85770967400476)) (node (node (lf 15235080355) (lf 963882477960216652) (lf 15235080355) (lf 15235080355)) (node (lf 15101190349) (lf 8560081971703559094304) (lf 15101190349) (lf 15101190349)) (lf 974899) (lf 94565113888792))) (node (node (node (lf 4630618117) (lf 112160655638556) (lf 4630618117) (lf 4630618117)) (node (lf 7583703085) (lf 9150621013826612281444) (lf 7583703085) (lf 7583703085)) (node (lf 123709622509781) (lf 8781650087062056714310) (lf 123709622509781) (lf 123709622509781)) (lf 3522845)) (node (node (lf 1140957193) (lf 1008900880974168108) (lf 1140957193) (lf 1140957193)) (node (lf 15235326147) (lf 882780298319003656) (lf 15235326147) (lf 15235326147)) (lf 6913040483) (lf 3359083)) (node (node (lf 10478164998020239958028) (lf 125357211287616) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 99135754527523827993837576) (lf 8781650055176219508748) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 136904835916005) (lf 1026930675263766600)) (node (node (lf 1035927981531652230) (lf 126457528238156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107619411) (lf 972868784883023908) (lf 6107619411) (lf 6107619411)) (lf 8121147447) (lf 1008916274136809496))) (node (node (node (lf 1630343) (lf 8486511165991677591580) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 747672313188892680) (lf 34638307581975) (lf 34638307581975)) (lf 104576584825608357357961290) (lf 3350935)) (node (node (lf 5570224147) (lf 11543642156) (lf 5570224147) (lf 5570224147)) (node (lf 125907571876035) (lf 8781397851398063046664) (lf 125907571876035) (lf 125907571876035)) (lf 130307766132933) (lf 3375481)) (node (node (lf 10805829783) (lf 9150539933640156676168) (lf 10805829783) (lf 10805829783)) (node (lf 58829979623499) (lf 7305658333195195957270) (lf 58829979623499) (lf 58829979623499)) (lf 7315742821) (lf 14362402902)) (node (node (lf 10994466657705893576714) (lf 14227816532) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14832804051) (lf 1044953867785797668) (lf 14832804051) (lf 14832804051)) (lf 16712130793) (lf 1117010363385823256))) (node (node (node (lf 1269899) (lf 100067101294636) (lf 1269899) (lf 1269899)) (node (lf 1556650) (lf 6124949611188743929864) (lf 1556650) (lf 1556650)) (lf 15101304989) (lf 3391821)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (node (lf 8412670172895966150788) (lf 7969876220142187741192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805726957799) (lf 3383707)) (node (node (lf 106113677910173) (lf 9150620998433449492552) (lf 106113677910173) (lf 106113677910173)) (node (lf 8707854107422429315212) (lf 8191327228716233981974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856929839) (lf 1106032)) (node (node (lf 90673421238057828838834188) (lf 14227996756) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609976631495) (lf 8560289140584953397286) (lf 122609976631495) (lf 122609976631495)) (lf 1941725) (lf 868376)))) (node (node (node (node (lf 1335431) (lf 9150449837458353291292) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 868442) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332425) (lf 8191246189211708604484) (lf 53332287332425) (lf 53332287332425)) (lf 3293455)) (node (node (lf 1433745) (lf 112161729380396) (lf 1433745) (lf 1433745)) (node (lf 12953575585) (lf 720650709586149384) (lf 12953575585) (lf 12953575585)) (lf 1585320401323098144) (lf 3440993)) (node (node (lf 10330573015638421454856) (lf 116561118134336) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1646665) (lf 7453178237092054122508) (lf 1646665) (lf 1646665)) (lf 66527500755017) (lf 963864887317676076)) (node (node (lf 6778363941) (lf 112157300310092) (lf 6778363941) (lf 6778363941)) (node (lf 15101173905) (lf 8191237162221244547104) (lf 15101173905) (lf 15101173905)) (lf 811059) (lf 12214255640))) (node (node (node (lf 13221568645) (lf 9150539909450900865052) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 1117018059967430756) (lf 7583703057) (lf 7583703057)) (node (lf 136904298930391) (lf 8781695136252470034526) (lf 136904298930391) (lf 136904298930391)) (lf 3309861)) (node (node (lf 3288473609) (lf 1008900881645305900) (lf 3288473609) (lf 3288473609)) (node (lf 14161633475) (lf 999873890375467016) (lf 14161633475) (lf 14161633475)) (lf 15369789635) (lf 3506539)) (node (node (lf 10805813389) (lf 1116998268758130752) (lf 10805813389) (lf 10805813389)) (node (lf 128106595147973) (lf 7010483406417541988374) (lf 128106595147973) (lf 128106595147973)) (lf 1117020816129425608) (lf 963882479503720524)) (node (node (lf 3288653833) (lf 1117004865827897420) (lf 3288653833) (lf 3288653833)) (node (lf 14295916739) (lf 1044928579017981988) (lf 14295916739) (lf 14295916739)) (lf 16712130775) (lf 1117004865827602456))) (node (node (node (lf 4899151881) (lf 123155772080156) (lf 4899151881) (lf 4899151881)) (node (lf 11437512784544503480342) (lf 1044912087619141644) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6510321755) (lf 3522881)) (node (node (lf 1728659) (lf 900819988146356278) (lf 1728659) (lf 1728659)) (node (lf 117111747322053) (lf 8191120055436793167880) (lf 117111747322053) (lf 117111747322053)) (lf 129757741859012) (lf 3473785)) (node (node (lf 12819095707) (lf 9150548940839411433544) (lf 12819095707) (lf 12819095707)) (node (lf 113263322349706) (lf 6494019608349008805910) (lf 113263322349706) (lf 113263322349706)) (lf 7584194637) (lf 1106010)) (node (node (lf 11745452195) (lf 1008922872280514644) (lf 11745452195) (lf 11745452195)) (node (lf 14832804037) (lf 7305703377987562766374) (lf 14832804037) (lf 14832804037)) (lf 16712016089) (lf 1026943867054456856))) (node (node (node (lf 42334217805837) (lf 864785693569187884) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575901) (lf 7969624018563054534664) (lf 4362575901) (lf 4362575901)) (lf 1826911) (lf 3391829)) (node (node (lf 47832446984211) (lf 1035927977370370102) (lf 47832446984211) (lf 47832446984211)) (node (lf 47834058006599) (lf 7969885227341442498568) (lf 47834058006599) (lf 47834058006599)) (lf 128108608413863) (lf 136348502523915)) (node (node (lf 123708011454621) (lf 13422641224) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449731147) (lf 7231871359099246788634) (lf 7449731147) (lf 7449731147)) (lf 16040706222) (lf 963856087935844376)) (node (node (lf 96768634470540) (lf 123159664394326) (lf 96768634470540) (lf 96768634470540)) (node (lf 8191327264458147414166) (lf 8560081977201117233194) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17248821441) (lf 7084324429206577840156)))) (node (node (node (node (lf 1597579) (lf 900805694495195164) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 125359358771296) (lf 12819226791) (lf 12819226791)) (node (lf 48933972287513) (lf 8191327254005001420868) (lf 48933972287513) (lf 48933972287513)) (lf 3227927)) (node (node (lf 1695883) (lf 954857686519414828) (lf 1695883) (lf 1695883)) (node (lf 1153027620231053472) (lf 7231844327605877866504) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 15101321377) (lf 3391845)) (node (node (lf 10671595675) (lf 1008911876090445888) (lf 10671595675) (lf 10671595675)) (node (lf 57730333745223) (lf 7453250294686092181516) (lf 57730333745223) (lf 57730333745223)) (lf 7584161893) (lf 11543085067)) (node (node (lf 6912663591) (lf 1008918473831350348) (lf 6912663591) (lf 6912663591)) (node (lf 113263389507728) (lf 8191327234213792120864) (lf 113263389507728) (lf 113263389507728)) (lf 1859795) (lf 1008911876090232856))) (node (node (node (lf 1105927) (lf 9150548916650155622428) (lf 1105927) (lf 1105927)) (node (lf 105564995961004) (lf 15435907174) (lf 105564995961004) (lf 105564995961004)) (lf 136903762026697) (lf 3522857)) (node (node (lf 1187981) (lf 1026915280557473836) (lf 1187981) (lf 1187981)) (node (lf 55530505150531) (lf 6494001586253917896712) (lf 55530505150531) (lf 55530505150531)) (lf 1035953273856082082) (lf 3441009)) (node (node (lf 2214846487) (lf 918844282260521032) (lf 2214846487) (lf 2214846487)) (node (lf 15638012101) (lf 747680004066017302) (lf 15638012101) (lf 15638012101)) (lf 136355080093896) (lf 1117009264881107028)) (node (node (lf 7046832165) (lf 8412679184486756958292) (lf 7046832165) (lf 7046832165)) (node (lf 963886882651390098) (lf 972874282441244708) (lf 963886882651390098) (lf 963886882651390098)) (lf 16577650871) (lf 1026937269984591896))) (node (node (node (lf 900799099506311300) (lf 85769424027676) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282290327) (lf 96765278027812) (lf 12282290327) (lf 12282290327)) (lf 6510321749) (lf 3211591)) (node (node (lf 1286291) (lf 112162400469046) (lf 1286291) (lf 1286291)) (node (lf 125907571875973) (lf 7305703361494888349704) (lf 125907571875973) (lf 125907571875973)) (lf 61029942616103) (lf 3219847)) (node (node (lf 14966841503) (lf 13422510152) (lf 14966841503) (lf 14966841503)) (node (lf 12249124504285601153036) (lf 8191147084731138834454) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7315497005) (lf 15033171979)) (node (node (lf 33538393350187) (lf 9150611997831264501844) (lf 33538393350187) (lf 33538393350187)) (node (lf 52232775720983) (lf 7305793449980110340134) (lf 52232775720983) (lf 52232775720983)) (lf 1007725) (lf 15033171992))) (node (node (node (lf 112710479126669) (lf 7896107278036934131756) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953575607) (lf 6124994647185017716744) (lf 12953575607) (lf 12953575607)) (lf 105784551419033653416149022) (lf 3539285)) (node (node (lf 118209782145171) (lf 12214730806) (lf 118209782145171) (lf 118209782145171)) (node (lf 118210990497987) (lf 8191264170624869285896) (lf 118210990497987) (lf 118210990497987)) (lf 8781695141208057757862) (lf 125353386082328)) (node (node (lf 1008911880453079196) (lf 954875277229064268) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1695943) (lf 999887084515000352) (lf 1695943) (lf 1695943)) (lf 62129722695729) (lf 1116978477548142616)) (node (node (lf 129754184654988) (lf 14362165334) (lf 129754184654988) (lf 129754184654988)) (node (lf 9076798001593970114710) (lf 7305793455477668479024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227907) (lf 774704905331245084))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100066027552796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468971) (lf 1117015860944044122) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603545) (lf 7969903263730184568880) (lf 48934106603545) (lf 48934106603545)) (lf 3227913)) (node (node (lf 7527046280383705464964) (lf 7822338316140471222316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864796144030826654) (lf 7969669054559328321544) (lf 864796144030826654) (lf 864796144030826654)) (lf 123160269275294) (lf 3391835)) (node (node (lf 963870386419851398) (lf 900825485704495168) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 127008023044291) (lf 8560289124092278980616) (lf 127008023044291) (lf 127008023044291)) (lf 62129454243941) (lf 1138712)) (node (node (lf 3422871587) (lf 9150539935839179931724) (lf 3422871587) (lf 3422871587)) (node (lf 16040714439) (lf 7305703374689027883040) (lf 16040714439) (lf 16040714439)) (lf 1007735) (lf 963864884028997656))) (node (node (node (lf 872488965) (lf 918820093004709916) (lf 872488965) (lf 872488965)) (node (lf 4362477615) (lf 15033303136) (lf 4362477615) (lf 4362477615)) (node (lf 66526426767385) (lf 8191327255104513048646) (lf 66526426767385) (lf 66526426767385)) (lf 3195163)) (node (node (lf 1695903) (lf 963864885774172204) (lf 1695903) (lf 1695903)) (node (lf 6644359235) (lf 747672307484622856) (lf 6644359235) (lf 6644359235)) (lf 17248821409) (lf 3359079)) (node (node (lf 33537319477275) (lf 1008911877164236864) (lf 33537319477275) (lf 33537319477275)) (node (lf 57729259970569) (lf 8781442889593360089100) (lf 57729259970569) (lf 57729259970569)) (lf 8121098345) (lf 963875882433953856)) (node (node (lf 819750800901554310) (lf 125358016593996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839167571) (lf 792724797103849508) (lf 5839167571) (lf 5839167571)) (lf 2023543) (lf 12885426200))) (node (node (node (lf 1122439) (lf 1116978477548650524) (lf 1122439) (lf 1122439)) (node (lf 3691405331) (lf 917610) (lf 3691405331) (lf 3691405331)) (lf 1117015867454570696) (lf 3424567)) (node (node (lf 1319057) (lf 1116987273641803820) (lf 1319057) (lf 1319057)) (node (lf 55530505150469) (lf 7969741112153366380552) (lf 55530505150469) (lf 55530505150469)) (lf 107598678076773038304034852) (lf 3359091)) (node (node (lf 4228112407) (lf 8265096218100487585864) (lf 4228112407) (lf 4228112407)) (node (lf 8560262138234951729288) (lf 1044917583901655062) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 109412288167125515646877738) (lf 1026938371845161046)) (node (node (lf 1333122667527847944) (lf 1008922871206723668) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 12544308438262509879364) (lf 999907975236206628) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1693419988264583256) (lf 14227767320))) (node (node (node (lf 352267) (lf 7822239236948668891180) (lf 352267) (lf 352267)) (node (lf 2040001) (lf 5534653800828964536328) (lf 2040001) (lf 2040001)) (lf 6241755165) (lf 3457353)) (node (node (lf 1745053) (lf 117659958689846) (lf 1745053) (lf 1745053)) (node (lf 7822338331541218279556) (lf 8781442887394336833544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407277777123) (lf 3473789)) (node (node (lf 53330676293661) (lf 9150611991234194735176) (lf 53330676293661) (lf 53330676293661)) (node (lf 14832738445) (lf 8191237156723686408214) (lf 14832738445) (lf 14832738445)) (lf 1957999) (lf 15436144742)) (node (node (lf 26941055082509) (lf 1117009263874359380) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 8560181054193896308774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020074998952721350716) (lf 15435874328)))) (node (node (node (node (lf 1335429) (lf 8412580074508629049372) (lf 1335429) (lf 1335429)) (node (lf 11879702699) (lf 15435874394) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882121) (lf 8191237178713918963774) (lf 66526426882121) (lf 66526426882121)) (lf 3211535)) (node (node (lf 1187979) (lf 918828889097732140) (lf 1187979) (lf 1187979)) (node (lf 1441187619047604256) (lf 6125012661583527231496) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1585320401457348696) (lf 3318163)) (node (node (lf 48930482233353) (lf 8265096213702441074752) (lf 48930482233353) (lf 48930482233353)) (node (lf 8486466154191170060422) (lf 6493929530858903093260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66528037642343) (lf 10469212167)) (node (node (lf 15235113123) (lf 117661435084876) (lf 15235113123) (lf 15235113123)) (node (lf 15101190345) (lf 7969849211738563002400) (lf 15101190345) (lf 15101190345)) (lf 1007715) (lf 94565516541976))) (node (node (node (lf 4630814725) (lf 8412670146501176623132) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446957) (lf 126459138850916) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441764553) (lf 8781695123058330501190) (lf 119311441764553) (lf 119311441764553)) (lf 3178785)) (node (node (lf 2214731789) (lf 94565114265644) (lf 2214731789) (lf 2214731789)) (node (lf 13624729795) (lf 891787497707962376) (lf 13624729795) (lf 13624729795)) (lf 7181475939) (lf 3391851)) (node (node (lf 10805813403) (lf 126456722931776) (lf 10805813403) (lf 10805813403)) (node (lf 12101532535098123534344) (lf 720658406167543830) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 128108608659657) (lf 13422878792)) (node (node (lf 3288653861) (lf 112157703094348) (lf 3288653861) (lf 3288653861)) (node (lf 5839151123) (lf 1044926379994693668) (lf 5839151123) (lf 5839151123)) (lf 7986798647) (lf 1117002666804314136))) (node (node (node (lf 1122313) (lf 1008892085552283676) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 1044909888193232904) (lf 65424633159703) (lf 65424633159703)) (lf 104576584825608357357961242) (lf 3408193)) (node (node (lf 10109185075051814371347) (lf 136350985551916) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 117111747289283) (lf 6494019600652427411464) (lf 117111747289283) (lf 117111747289283)) (lf 1062977070778040516) (lf 3408249)) (node (node (lf 12819112095) (lf 116561655005256) (lf 12819112095) (lf 12819112095)) (node (lf 99739700883462732043010058) (lf 7969741119849947774998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315742797) (lf 14362435670)) (node (node (lf 96218878664867) (lf 8412724220483030745172) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916741) (lf 1071975465952673828) (lf 14295916741) (lf 14295916741)) (lf 16712130777) (lf 14362001432))) (node (node (node (lf 1400971) (lf 7379562415175108132908) (lf 1400971) (lf 1400971)) (node (lf 1556634) (lf 6272523563778688778248) (lf 1556634) (lf 1556634)) (lf 14832804045) (lf 3457357)) (node (node (lf 30238247673875) (lf 1026920778115612726) (lf 30238247673875) (lf 30238247673875)) (node (lf 8412670172896167501956) (lf 8191237149027105013768) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407277777063) (lf 9059893259)) (node (node (lf 123705863954589) (lf 126457259802696) (lf 123705863954589) (lf 123705863954589)) (node (lf 1695823) (lf 8560262110191096102934) (lf 1695823) (lf 1695823)) (lf 16040902862) (lf 16644104312)) (node (node (lf 90673421238059478307602444) (lf 136353669906516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609976631447) (lf 8781650069469870669862) (lf 122609976631447) (lf 122609976631447)) (lf 17181802716) (lf 136347495825432)))) (node (node (node (node (lf 1597575) (lf 105563585773596) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 917594) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 8560181070686570725444) (lf 66526963769429) (lf 66526963769429)) (lf 3326223)) (node (node (lf 1695889) (lf 7896161321232462676012) (lf 1695889) (lf 1695889)) (node (lf 17248559295) (lf 6125039683181291503624) (lf 17248559295) (lf 17248559295)) (lf 15101321437) (lf 3490145)) (node (node (lf 1261056276323049480) (lf 963875880487796800) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 48933166964805) (lf 972854491231846412) (lf 48933166964805) (lf 48933166964805)) (lf 8121032807) (lf 94567060602924)) (node (node (lf 6778298373) (lf 112157702963276) (lf 6778298373) (lf 6778298373)) (node (lf 15101141137) (lf 8560172043696106668064) (lf 15101141137) (lf 15101141137)) (lf 111830139851395718072385586) (lf 900825483422728216))) (node (node (node (lf 1155205) (lf 116558702215196) (lf 1155205) (lf 1155205)) (node (lf 106114751783085) (lf 15301738596) (lf 106114751783085) (lf 106114751783085)) (lf 136903762043081) (lf 3309863)) (node (node (lf 3288604689) (lf 9150593961442522431532) (lf 3288604689) (lf 3288604689)) (node (lf 15235375299) (lf 1044909887320260616) (lf 15235375299) (lf 15235375299)) (lf 15369789603) (lf 3285391)) (node (node (lf 14832345229) (lf 12885819456) (lf 14832345229) (lf 14832345229)) (node (lf 14564270279) (lf 7969714098252183502870) (lf 14564270279) (lf 14564270279)) (lf 136355080093924) (lf 1026932874287022156)) (node (node (lf 7046832167) (lf 13691125836) (lf 7046832167) (lf 7046832167)) (node (lf 14295916691) (lf 882802288551657508) (lf 14295916691) (lf 14295916691)) (lf 16712130743) (lf 13690830872))) (node (node (node (lf 79791760533807327459983364) (lf 125354795368476) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819292327) (lf 792721503199559712) (lf 12819292327) (lf 12819292327)) (lf 6241869909) (lf 3547567)) (node (node (lf 10403111059) (lf 9150485880549023481910) (lf 10403111059) (lf 10403111059)) (node (lf 125907840344261) (lf 8560054936911655288840) (lf 125907840344261) (lf 125907840344261)) (lf 129757943210180) (lf 3506553)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 7231916392896497319958) (lf 1679437) (lf 1679437)) (lf 7584194605) (lf 1138778)) (node (node (lf 783720904639398026) (lf 9150593983432754987092) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990910679573217476) (lf 7453277330577507614758) (lf 990910679573217476) (lf 990910679573217476)) (lf 1153058410315186392) (lf 1035951066443415576))) (node (node (node (lf 80999653353768227677749252) (lf 9150449846254446313516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094009373) (lf 8190984947447971807240) (lf 4094009373) (lf 4094009373)) (lf 53332690034775) (lf 3424597)) (node (node (lf 84023517438318590189256710) (lf 126456051843126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 56630687899719) (lf 8191246156226359771144) (lf 56630687899719) (lf 56630687899719)) (lf 135805189808295) (lf 116557292929048)) (node (node (lf 123708011454609) (lf 1117002666804641864) (lf 123708011454609) (lf 123708011454609)) (node (lf 6375989319) (lf 747685501624156192) (lf 6375989319) (lf 6375989319)) (lf 131407076245678) (lf 1026906483658555416)) (node (node (lf 129754184655018) (lf 9150611998930776129622) (lf 129754184655018) (lf 129754184655018)) (node (lf 9076798002144061571222) (lf 7969876238833885413418) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141303889002688) (lf 7527046286976412385308)))) (node (node (node (node (lf 1335443) (lf 900805694897848348) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 126458870415456) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865689) (lf 8560262135479863541828) (lf 66526426865689) (lf 66526426865689)) (lf 3277079)) (node (node (lf 1302663) (lf 9150539918246993887276) (lf 1302663) (lf 1302663)) (node (lf 4765294659) (lf 7305631303900850290696) (lf 4765294659) (lf 4765294659)) (lf 15101305049) (lf 3424613)) (node (node (lf 10537361555) (lf 12885639232) (lf 10537361555) (lf 10537361555)) (node (lf 48933166964745) (lf 7969759128750899150860) (lf 48933166964745) (lf 48933166964745)) (lf 66527500738633) (lf 954863185621057590)) (node (node (lf 88859811120685952352403462) (lf 123158993305676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159128408208) (lf 8560262115688654241824) (lf 123159128408208) (lf 123159128408208)) (lf 16510632146) (lf 1026926274868150296))) (node (node (node (lf 73735) (lf 117658213859356) (lf 73735) (lf 73735)) (node (lf 97318457409680) (lf 1117019159479058534) (lf 97318457409680) (lf 97318457409680)) (lf 136904298930377) (lf 3244331)) (node (node (lf 10805715081) (lf 9150611975841031946284) (lf 10805715081) (lf 10805715081)) (node (lf 46734412161093) (lf 7010510420318724866056) (lf 46734412161093) (lf 46734412161093)) (lf 1876069) (lf 3457393)) (node (node (lf 4228128799) (lf 918844282663174216) (lf 4228128799) (lf 4228128799)) (node (lf 13490495625) (lf 765694402843934742) (lf 13490495625) (lf 13490495625)) (lf 136355080077512) (lf 14227767303)) (node (node (lf 7046733833) (lf 963886875604074580) (lf 7046733833) (lf 7046733833)) (node (lf 1744981) (lf 1044931877552914468) (lf 1744981) (lf 1744981)) (lf 1117028512710705334) (lf 1035944469373550616))) (node (node (node (lf 109960357789828) (lf 10469851164) (lf 109960357789828) (lf 109960357789828)) (node (lf 16577388711) (lf 909823889604427824) (lf 16577388711) (lf 16577388711)) (lf 6510321741) (lf 3227975)) (node (node (lf 14295474323) (lf 8412670160794827784246) (lf 14295474323) (lf 14295474323)) (node (lf 125908377247941) (lf 7453277314084833198088) (lf 125908377247941) (lf 125908377247941)) (lf 57731273252903) (lf 3375485)) (node (node (lf 1318945) (lf 9150593976835685220424) (lf 1318945) (lf 1318945)) (node (lf 15906480331) (lf 8560081966206000955414) (lf 15906480331) (lf 15906480331)) (lf 15906676941) (lf 125353386180708)) (node (node (lf 26941055131661) (lf 125358553464916) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 7969876236634862157862) (lf 48934106488855) (lf 48934106488855)) (lf 1007709) (lf 125351842578456))) (node (node (node (lf 112710479093893) (lf 900814490588217388) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953575599) (lf 6493929528659879837704) (lf 12953575599) (lf 12953575599)) (lf 123710025162959) (lf 3359063)) (node (node (lf 118209782210711) (lf 136351656640566) (lf 118209782210711) (lf 118209782210711)) (node (lf 127007083520195) (lf 8560199052099731406856) (lf 127007083520195) (lf 127007083520195)) (lf 9076843046387410583718) (lf 136348502523928)) (node (node (lf 1008911880453079184) (lf 8265096220299510841420) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1827023) (lf 1044923081459793952) (lf 1827023) (lf 1827023)) (lf 1657386792662171752) (lf 10469212184)) (node (node (lf 3288719403) (lf 1117010363386036310) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 7969876242132420296752) (lf 1777753) (lf 1777753)) (lf 3293443) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 1106053) (lf 7379562406379015110684) (lf 1106053) (lf 1106053)) (node (lf 4228243495) (lf 15033172058) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 8191327243009885143088) (lf 53332287348809) (lf 53332287348809)) (lf 3178765)) (node (node (lf 7527046286980976582794) (lf 918828888023990316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1581121) (lf 8191029983444245594120) (lf 1581121) (lf 1581121)) (lf 1008928926440472734) (lf 3440987)) (node (node (lf 18143619768329) (lf 109964048269376) (lf 18143619768329) (lf 18143619768329)) (node (lf 127008023109831) (lf 8781695088973470040072) (lf 127008023109831) (lf 127008023109831)) (lf 66527500755045) (lf 819740903148535836)) (node (node (lf 6644097059) (lf 116561923440716) (lf 6644097059) (lf 6644097059)) (node (lf 16040845519) (lf 7969786161343779700768) (lf 16040845519) (lf 16040845519)) (lf 974947) (lf 1008900880973791256))) (node (node (node (lf 4630585349) (lf 918820093407363100) (lf 4630585349) (lf 4630585349)) (node (lf 7583703087) (lf 136354475212896) (lf 7583703087) (lf 7583703087)) (node (lf 103972048137830297584173128) (lf 8560262136579375169606) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3440925)) (node (node (lf 1695919) (lf 9150548925446248644652) (lf 1695919) (lf 1695919)) (node (lf 13356277955) (lf 765686706262540296) (lf 13356277955) (lf 13356277955)) (lf 9445746397716005191840) (lf 3424615)) (node (node (lf 10478164998020239958042) (lf 123158187999296) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57730333745161) (lf 7969876222341210996748) (lf 57730333745161) (lf 57730333745161)) (lf 7584161865) (lf 12886007872)) (node (node (lf 1035923583015338118) (lf 1035940071595622476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 891803990382395428) (lf 6107603027) (lf 6107603027)) (lf 8121147495) (lf 954873077803057176))) (node (node (node (lf 1237127) (lf 10469720092) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 16643981418) (lf 1499191) (lf 1499191)) (lf 1117015867454554312) (lf 3178813)) (node (node (lf 1450129) (lf 11543593004) (lf 1450129) (lf 1450129)) (node (lf 97926090784102505085681668) (lf 8191102041038283653128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 130307766132963) (lf 3473779)) (node (node (lf 6375596055) (lf 954873079279550536) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 6494001593950499291158) (lf 1663051) (lf 1663051)) (lf 1941613) (lf 117656804786262)) (node (node (lf 1333122667527831560) (lf 116555346821204) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12544308438262711230532) (lf 1044943972181000228) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1693419988130267224) (lf 1008923970718318616))) (node (node (node (lf 614411) (lf 819749696221659180) (lf 614411) (lf 614411)) (node (lf 16644571318) (lf 5903588682303826657288) (lf 16644571318) (lf 16644571318)) (lf 15101305045) (lf 3490121)) (node (node (lf 1745029) (lf 12214550582) (lf 1745029) (lf 1745029)) (node (lf 8412634141899923931268) (lf 7969849198544423469064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108608643271) (lf 3506557)) (node (node (lf 53330676293657) (lf 125357748158536) (lf 53330676293657) (lf 53330676293657)) (node (lf 15906480269) (lf 8560172038198548529174) (lf 15906480269) (lf 15906480269)) (lf 62129856929895) (lf 1106026)) (node (node (lf 33538124849165) (lf 14227947604) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441748167) (lf 8191327237512327004198) (lf 119311441748167) (lf 119311441748167)) (lf 2105581) (lf 7517061144)))) (node (node (node (node (lf 1597573) (lf 8486367050803601473564) (lf 1597573) (lf 1597573)) (node (lf 11879702695) (lf 7517061210) (lf 11879702695) (lf 11879702695)) (node (lf 48934106505241) (lf 8560262132181328658494) (lf 48934106505241) (lf 48934106505241)) (lf 3244303)) (node (node (lf 1187975) (lf 918828889500385324) (lf 1187975) (lf 1187975)) (node (lf 1441187618913386528) (lf 6493947543058389352456) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 12986944728738600517664) (lf 3342687)) (node (node (lf 1261056276323049494) (lf 954868681233039424) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 8486466157489772093574) (lf 7969669056758351577100) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 62129454243913) (lf 900814492534374444)) (node (node (lf 124256223805603) (lf 1008918473160212556) (lf 124256223805603) (lf 124256223805603)) (node (lf 15101173961) (lf 7305793446681575456800) (lf 15101173961) (lf 15101173961)) (lf 1007699) (lf 1116987273641295896))) (node (node (node (lf 9463472261) (lf 954848890023739420) (lf 9463472261) (lf 9463472261)) (node (lf 4362477585) (lf 125351842627684) (lf 4362477585) (lf 4362477585)) (node (lf 136903762043093) (lf 8781650096957661364312) (lf 136903762043093) (lf 136903762043093)) (lf 3244321)) (node (node (lf 3288473613) (lf 94565516918828) (lf 3288473613) (lf 3288473613)) (node (lf 14161600707) (lf 909801896485879816) (lf 14161600707) (lf 14161600707)) (lf 7181492323) (lf 3441003)) (node (node (lf 10537361549) (lf 1116998268758081600) (lf 10537361549) (lf 10537361549)) (node (lf 12101532535098123517960) (lf 6125039690877872898070) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 136904835915977) (lf 13422911560)) (node (node (lf 2617548809) (lf 1117004865827848268) (lf 2617548809) (lf 2617548809)) (node (lf 6107586579) (lf 1071947978161569828) (lf 6107586579) (lf 6107586579)) (lf 7986667575) (lf 13422362648))) (node (node (node (lf 4899020805) (lf 1008892085954936860) (lf 4899020805) (lf 4899020805)) (node (lf 11437260579116744491030) (lf 1044909888595886088) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 104576584816600607743361050) (lf 3440961)) (node (node (lf 1237139) (lf 8265006136212335362102) (lf 1237139) (lf 1237139)) (node (lf 125907840311491) (lf 7305676339897124077576) (lf 125907840311491) (lf 125907840311491)) (lf 129757943210210) (lf 3424633)) (node (node (lf 14966595743) (lf 8265105225299742343240) (lf 14966595743) (lf 14966595743)) (node (lf 113263389532298) (lf 8191102048734865047574) (lf 113263389532298) (lf 113263389532298)) (lf 7315742765) (lf 136348502523994)) (node (node (lf 11745468587) (lf 8486511196778003169364) (lf 11745468587) (lf 11745468587)) (node (lf 14832836821) (lf 1071978764487606308) (lf 14832836821) (lf 14832836821)) (lf 17249018089) (lf 136347495645208))) (node (node (node (lf 1663115) (lf 8265006130714777223212) (lf 1663115) (lf 1663115)) (node (lf 1392794) (lf 6493884492663606050824) (lf 1392794) (lf 1392794)) (lf 14832803997) (lf 3490125)) (node (node (lf 30238650343447) (lf 9150611981338590085174) (lf 30238650343447) (lf 30238650343447)) (node (lf 1630279) (lf 8560172030501967134728) (lf 1630279) (lf 1630279)) (lf 135805324288199) (lf 125353386082315)) (node (node (lf 123708011454623) (lf 109958679838792) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302214727) (lf 8781695096670051434518) (lf 5302214727) (lf 5302214727)) (lf 16040902830) (lf 16644137080)) (node (node (lf 130304007577771) (lf 14362034262) (lf 130304007577771) (lf 130304007577771)) (node (lf 135804653068487) (lf 8781695105466144456742) (lf 135804653068487) (lf 135804653068487)) (lf 17249018081) (lf 917528)))) (node (node (node (node (lf 1204363) (lf 7527172387765978988572) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 16643981402) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332377) (lf 7969903274725300846660) (lf 53332287332377) (lf 53332287332377)) (lf 3391763)) (node (node (lf 1302667) (lf 8265096202707324796972) (lf 1302667) (lf 1302667)) (node (lf 12953460897) (lf 6493974564656153624584) (lf 12953460897) (lf 12953460897)) (lf 15101321433) (lf 3514795)) (node (node (lf 1269787) (lf 9150548936441364922432) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 1044912086343516172) (lf 57729259987013) (lf 57729259987013)) (lf 66528037642341) (lf 1116987274648551468)) (node (node (lf 10773348923200854310916) (lf 1117004865827717196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 123159128408264) (lf 8191246169420499304480) (lf 123159128408264) (lf 123159128408264)) (lf 2023651) (lf 954868679756480536))) (node (node (node (lf 13221601413) (lf 8265105201110486532124) (lf 13221601413) (lf 13221601413)) (node (lf 106114751766673) (lf 136354743648356) (lf 106114751766673) (lf 106114751766673)) (lf 123709622493385) (lf 3408169)) (node (node (lf 9731940489) (lf 123156845821996) (lf 9731940489) (lf 9731940489)) (node (lf 8338874188302428700867) (lf 1071931485487136776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504007363) (lf 3375473)) (node (node (lf 990879889489084556) (lf 136352327729216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15638012103) (lf 8191075027137100775446) (lf 15638012103) (lf 15638012103)) (lf 128108541542600) (lf 963886877550231636)) (node (node (lf 7046750217) (lf 136353133035596) (lf 7046750217) (lf 7046750217)) (node (lf 14430134467) (lf 891809487940616228) (lf 14430134467) (lf 14430134467)) (lf 16577781975) (lf 963886874261880856))) (node (node (node (lf 79174032212100) (lf 1035913683719208988) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819292311) (lf 792721503602212896) (lf 12819292311) (lf 12819292311)) (lf 6241869901) (lf 3178821)) (node (node (lf 14161207443) (lf 109963377180726) (lf 14161207443) (lf 14161207443)) (node (lf 125908377215173) (lf 7010555456314998652936) (lf 125908377215173) (lf 125908377215173)) (lf 1892455) (lf 3539321)) (node (node (lf 12819095703) (lf 1008916274136957000) (lf 12819095703) (lf 12819095703)) (node (lf 42336231399437) (lf 7305703369191469744150) (lf 42336231399437) (lf 42336231399437)) (lf 7315693645) (lf 123154362925152)) (node (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 7969786164642314584102) (lf 1761367) (lf 1761367)) (lf 1007723) (lf 123152819290136))) (node (node (node (lf 81000833945388945089052676) (lf 105564659515436) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1423172670715166748) (lf 8559919828922833928200) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 53332690034719) (lf 3473749)) (node (node (lf 84023517546408279848181766) (lf 12214681654) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 98530627489893313900199942) (lf 8560181037701221892104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9076870068535266394310) (lf 117656804573208)) (node (node (lf 864779649745649808) (lf 13422690376) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7449862223) (lf 792721498568949792) (lf 7449862223) (lf 7449862223)) (lf 131407076245678) (lf 1035913683047514136)) (node (node (lf 1062946280693907596) (lf 125358687682646) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076770979996205891734) (lf 8560172049193664806954) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162371) (lf 774704903854850076)))) (node (node (node (node (lf 1597587) (lf 9150485866255372320796) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 123152819372128) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769417) (lf 8560289157077627813956) (lf 66526963769417) (lf 66526963769417)) (lf 3326231)) (node (node (lf 1433735) (lf 116559775957036) (lf 1433735) (lf 1433735)) (node (lf 5033730115) (lf 7969714090555602108424) (lf 5033730115) (lf 5033730115)) (lf 15101304993) (lf 3457381)) (node (node (lf 10671579283) (lf 8412724209487914467392) (lf 10671579283) (lf 10671579283)) (node (lf 57729259986953) (lf 8560054939110678544396) (lf 57729259986953) (lf 57729259986953)) (lf 8121032805) (lf 100064618561590)) (node (node (lf 127005338427555) (lf 1026932872340865100) (lf 127005338427555) (lf 127005338427555)) (node (lf 123159128375440) (lf 8560289137286418513952) (lf 123159128375440) (lf 123159128375440)) (lf 991349) (lf 105560230330392))) (node (node (node (lf 188423) (lf 1008892084881145884) (lf 188423) (lf 188423)) (node (lf 864788446912544912) (lf 15435956326) (lf 864788446912544912) (lf 864788446912544912)) (lf 1008925627905638600) (lf 3457325)) (node (node (lf 11879456905) (lf 125355869110316) (lf 11879456905) (lf 11879456905)) (node (lf 55530505183301) (lf 7231871349203642138632) (lf 55530505183301) (lf 55530505183301)) (lf 107598678076773038304280644) (lf 3482023)) (node (node (lf 6375612447) (lf 9150503904843137646664) (lf 6375612447) (lf 6375612447)) (node (lf 15638143177) (lf 792716001010810902) (lf 15638143177) (lf 15638143177)) (lf 61030076604459) (lf 14228185172)) (node (node (lf 7046832137) (lf 963886876006727764) (lf 7046832137) (lf 7046832137)) (node (lf 102762974726248130400632900) (lf 1071953475719790628) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2039929) (lf 116555346771992))) (node (node (node (lf 109960827576454) (lf 1116978477548830748) (lf 109960827576454) (lf 109960827576454)) (node (lf 1107989974220062870) (lf 999906877268279364) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510321693) (lf 3260743)) (node (node (lf 1745043) (lf 9150539923744552026166) (lf 1745043) (lf 1745043)) (node (lf 125907840311429) (lf 7969786148149640167432) (lf 125907840311429) (lf 125907840311429)) (lf 61029808136231) (lf 3391869)) (node (node (lf 53328528793625) (lf 123158724870216) (lf 53328528793625) (lf 53328528793625)) (node (lf 14832738501) (lf 7969849206241004863510) (lf 14832738501) (lf 14832738501)) (lf 15906676909) (lf 1117018060974129252)) (node (node (lf 33538124898341) (lf 1035944470044786772) (lf 33538124898341) (lf 33538124898341)) (node (lf 47834326425623) (lf 8191237165519779430438) (lf 47834326425623) (lf 47834326425623)) (lf 893021) (lf 1117018059967332376))) (node (node (node (lf 112711552966797) (lf 900814490990870572) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953575583) (lf 7010438362724686807048) (lf 12953575583) (lf 12953575583)) (lf 123160269340878) (lf 3424599)) (node (node (lf 819742003734659206) (lf 7822320312737077985344) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 118211393167559) (lf 8191327221019652587528) (lf 118211393167559) (lf 118211393167559)) (lf 9076870068535266164902) (lf 196615)) (node (node (lf 1008911880453062800) (lf 8412670172889455689804) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1958095) (lf 6494001599448057430048) (lf 1958095) (lf 1958095)) (lf 13577312605488510992432) (lf 864785690750451736)) (node (node (lf 3288719399) (lf 14362214486) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 8191237171017337569328) (lf 53332287348821) (lf 53332287348821)) (lf 3318163) (lf 94568469331996))))) (node (node (node (node (node (lf 1138821) (lf 7822284264148849655836) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 125351842578522) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 8560262124484747264048) (lf 66526963769431) (lf 66526963769431)) (lf 3244301)) (node (node (lf 7527046286980775231620) (lf 8265060173910305767468) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1441187619047702576) (lf 8559964864919107715080) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 122609909481630) (lf 3473755)) (node (node (lf 48930482233367) (lf 112163071557696) (lf 48930482233367) (lf 48930482233367)) (node (lf 7896134315035445444742) (lf 675616912335618060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 57731273498697) (lf 900805696441352220)) (node (node (lf 11476983971) (lf 963882476483821644) (lf 11476983971) (lf 11476983971)) (node (lf 13893214409) (lf 8191147090228696973344) (lf 13893214409) (lf 13893214409)) (lf 974931) (lf 1026915279751708696))) (node (node (node (lf 2483134469) (lf 9150503880653881835548) (lf 2483134469) (lf 2483134469)) (node (lf 4362477613) (lf 1035953266137808996) (lf 4362477613) (lf 4362477613)) (node (lf 103972048137830297584074776) (lf 8560289158177139441734) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3490077)) (node (node (lf 7600842271574581133446) (lf 117659287601196) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 14161584323) (lf 792708304429416456) (lf 14161584323) (lf 14161584323)) (lf 1859683) (lf 3457383)) (node (node (lf 10478164998020038606860) (lf 1026926275673751616) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12101532535098123534404) (lf 8560262104693537964044) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 8121032777) (lf 918844284206678088)) (node (node (lf 1035927981061849222) (lf 1035940071998275660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5704933395) (lf 909818389160312868) (lf 5704933395) (lf 5704933395)) (lf 8121147479) (lf 963880277192015896))) (node (node (node (lf 1368199) (lf 8412724189696705167388) (lf 1368199) (lf 1368199)) (node (lf 30239992635415) (lf 16643981424) (lf 30239992635415) (lf 30239992635415)) (lf 52232909840411) (lf 3309885)) (node (node (lf 1812127763) (lf 1116987273641852972) (lf 1812127763) (lf 1812127763)) (node (lf 117111478853827) (lf 8560036922513145774088) (lf 117111478853827) (lf 117111478853827)) (lf 128108474425541) (lf 3252619)) (node (node (lf 10805829787) (lf 954873079682203720) (lf 10805829787) (lf 10805829787)) (node (lf 58829174317131) (lf 7231871356900223533078) (lf 58829174317131) (lf 58829174317131)) (lf 7584194667) (lf 1117010364392734806)) (node (node (lf 1400875) (lf 1117009263874228308) (lf 1400875) (lf 1400875)) (node (lf 14564368595) (lf 972888576092618788) (lf 14564368595) (lf 14564368595)) (lf 17249018103) (lf 117655261069336))) (node (node (node (lf 1155211) (lf 819749697698054188) (lf 1155211) (lf 1155211)) (node (lf 12819194011) (lf 630578717038575624) (lf 12819194011) (lf 12819194011)) (lf 15101305037) (lf 3244363)) (node (node (lf 116558702723204) (lf 9150593966940080570422) (lf 116558702723204) (lf 116558702723204)) (node (lf 8412670170696942895236) (lf 7305793433487435923464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108608643239) (lf 3539325)) (node (node (lf 87046201075363972919787536) (lf 1035937872975020104) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 121509793800333) (lf 8191246163922941165590) (lf 121509793800333) (lf 121509793800333)) (lf 62129856929871) (lf 136348502524016)) (node (node (lf 90673421238059478307651620) (lf 1117009263874408532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804250415303) (lf 8560262118987189125158) (lf 135804250415303) (lf 135804250415303)) (lf 2105565) (lf 136347495776280)))) (node (node (node (node (lf 1204359) (lf 864776897878818844) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 136347495776346) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882073) (lf 7969885260326791331908) (lf 66526426882073) (lf 66526426882073)) (lf 3260687)) (node (node (lf 1302673) (lf 9150503889449974857772) (lf 1302673) (lf 1302673)) (node (lf 12953575601) (lf 7231817306008113594376) (lf 12953575601) (lf 12953575601)) (lf 1585320401457348640) (lf 3408225)) (node (node (lf 1261056275853262856) (lf 9150539929242110165056) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8486466157489704943750) (lf 8559964867118130970636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584161895) (lf 954857688062918700)) (node (node (lf 6778298403) (lf 1026932871938129996) (lf 6778298403) (lf 6778298403)) (node (lf 13758963857) (lf 7969876233336327274528) (lf 13758963857) (lf 13758963857)) (lf 811091) (lf 11543085080))) (node (node (node (lf 1122437) (lf 954848890426392604) (lf 1122437) (lf 1122437)) (node (lf 7583834161) (lf 15301689444) (lf 7583834161) (lf 7583834161)) (node (lf 123709622509769) (lf 8781695132953935151192) (lf 123709622509769) (lf 123709622509769)) (lf 3277089)) (node (node (lf 2214731785) (lf 11543461932) (lf 2214731785) (lf 2214731785)) (node (lf 15235342531) (lf 972852292208590856) (lf 15235342531) (lf 15235342531)) (lf 15504023779) (lf 3457387)) (node (node (lf 14832345243) (lf 12885770304) (lf 14832345243) (lf 14832345243)) (node (lf 13490512069) (lf 6493974572352735019030) (lf 13490512069) (lf 13490512069)) (lf 136904835899593) (lf 954875280248963148)) (node (node (lf 7046750245) (lf 13691076684) (lf 7046750245) (lf 7046750245)) (node (lf 14430150867) (lf 972870983906312228) (lf 14430150867) (lf 14430150867)) (lf 16712130791) (lf 112157702848536))) (node (node (node (lf 4899086345) (lf 9150593952646429409308) (lf 4899086345) (lf 4899086345)) (node (lf 11437512784544503578646) (lf 675616918174089228) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1810525) (lf 3506497)) (node (node (lf 1269907) (lf 105565330604086) (lf 1269907) (lf 1269907)) (node (lf 125908377182403) (lf 7969759126551875895304) (lf 125908377182403) (lf 125908377182403)) (lf 127558718603460) (lf 3449251)) (node (node (lf 10671579287) (lf 963880278534307912) (lf 10671579287) (lf 10671579287)) (node (lf 112163810721930) (lf 8560036930209727168534) (lf 112163810721930) (lf 112163810721930)) (lf 7584194661) (lf 737287)) (node (node (lf 11611234467) (lf 1008922871877861460) (lf 11611234467) (lf 11611234467)) (node (lf 14564368581) (lf 1071984262045827108) (lf 14564368581) (lf 14564368581)) (lf 17249018073) (lf 737304))) (node (node (node (lf 1155085) (lf 8412580083304722071596) (lf 1155085) (lf 1155085)) (node (lf 4362575917) (lf 7305541231908302716936) (lf 4362575917) (lf 4362575917)) (lf 14832738461) (lf 3375445)) (node (node (lf 47832447000599) (lf 125356540198966) (lf 47832447000599) (lf 47832447000599)) (node (lf 47833655337027) (lf 7453376393276635529224) (lf 47833655337027) (lf 47833655337027)) (lf 135805324288167) (lf 9060565003)) (node (node (lf 123705863938193) (lf 1117002666804592712) (lf 123705863938193) (lf 123705863938193)) (node (lf 6375989323) (lf 882790193923653658) (lf 6375989323) (lf 6375989323)) (lf 131407076245678) (lf 774704900767711256)) (node (node (lf 130303739125901) (lf 9150593984532266614870) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061571270) (lf 7969786166841337839658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249018049) (lf 16643981336)))) (node (node (node (node (lf 1335435) (lf 900805693421453340) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 1026943867859796064) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 8560199085085080240196) (lf 66526426865737) (lf 66526426865737)) (lf 3162391)) (node (node (lf 1433739) (lf 954857686116761644) (lf 1433739) (lf 1433739)) (node (lf 17248559281) (lf 7010483398720960593928) (lf 17248559281) (lf 17248559281)) (lf 17248821471) (lf 3539297)) (node (node (lf 10404368998033136959498) (lf 117660629778496) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 40136939708425) (lf 7969741114352389636108) (lf 40136939708425) (lf 40136939708425)) (lf 62129454227529) (lf 11543085063)) (node (node (lf 1368103) (lf 13690945612) (lf 1368103) (lf 1368103)) (node (lf 1008919579920498832) (lf 8560181050895361425440) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 2023635) (lf 963875879145439256))) (node (node (node (lf 1613957) (lf 963856089278496796) (lf 1613957) (lf 1613957)) (node (lf 864788446912544912) (lf 126451354255462) (lf 864788446912544912) (lf 864788446912544912)) (lf 136904298930389) (lf 3457321)) (node (node (lf 11879456909) (lf 1026915280154820652) (lf 11879456909) (lf 11879456909)) (node (lf 1613893) (lf 6272640657369000624136) (lf 1613893) (lf 1613893)) (lf 15504007331) (lf 3408241)) (node (node (lf 2214846491) (lf 918844281186779208) (lf 2214846491) (lf 2214846491)) (node (lf 14564270277) (lf 8560009908611962896406) (lf 14564270277) (lf 14564270277)) (lf 1117020816129425608) (lf 1026937272333533268)) (node (node (lf 3288637449) (lf 8265105231896812109908) (lf 3288637449) (lf 3288637449)) (node (lf 14430134419) (lf 909823886718533668) (lf 14430134419) (lf 14430134419)) (lf 16577781943) (lf 1008922871206674456))) (node (node (node (lf 900799099506311300) (lf 126454307012636) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16577454263) (lf 972865488697360416) (lf 16577454263) (lf 16577454263)) (lf 6241869853) (lf 3162439)) (node (node (lf 14161240211) (lf 9150503894947532996662) (lf 14161240211) (lf 14161240211)) (node (lf 117111478853765) (lf 7231916385199915925512) (lf 117111478853765) (lf 117111478853765)) (lf 61029942616135) (lf 3187075)) (node (node (lf 14966579351) (lf 109958679707720) (lf 14966579351) (lf 14966579351)) (node (lf 12249124504285601153092) (lf 7969786155846221561878) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7315693613) (lf 15033491552)) (node (node (lf 26941055131685) (lf 1026937270790029396) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 8560081975002093977638) (lf 52232775721031) (lf 52232775721031)) (lf 1007707) (lf 1117015860944044056))) (node (node (node (lf 81000834017446539126980612) (lf 7822320301741961707564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564735) (lf 675614713312362504) (lf 1564735) (lf 1564735)) (lf 53332690001951) (lf 3490133)) (node (node (lf 84023517546408279781031942) (lf 1116992771199991862) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 98531217821735768159698950) (lf 7969903241739952013320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076870068535266394278) (lf 9060433944)) (node (node (lf 1008894837821505680) (lf 136352864600136) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1695947) (lf 972865486348124192) (lf 1695947) (lf 1695947)) (lf 62129856913457) (lf 85769423388696)) (node (node (lf 129753983303820) (lf 126458199326806) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798002144061472918) (lf 8560181056392919564330) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139) (lf 8264916049926136627228)))) (node (node (node (node (lf 1597603) (lf 109961632350236) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 15033253984) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 8781695121958818873412) (lf 53332287234073) (lf 53332287234073)) (lf 3490073)) (node (node (lf 1695879) (lf 8265105209906579554348) (lf 1695879) (lf 1695879)) (node (lf 5033746499) (lf 8191075019440519381000) (lf 5033746499) (lf 5033746499)) (lf 17248821465) (lf 3506533)) (node (node (lf 711654513434574986) (lf 8486511185782886891584) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 57730333745221) (lf 7969786150348663422988) (lf 57730333745221) (lf 57730333745221)) (lf 7047258185) (lf 1116992772206690358)) (node (node (lf 127005875298467) (lf 1026932872743518284) (lf 127005875298467) (lf 127005875298467)) (node (lf 123158994157712) (lf 8781650066171335786528) (lf 123158994157712) (lf 123158994157712)) (lf 958565) (lf 105560632983576))) (node (node (node (lf 319495) (lf 1026906483659063324) (lf 319495) (lf 319495)) (node (lf 105564995960976) (lf 136354877866086) (lf 105564995960976) (lf 105564995960976)) (lf 1117015867454570708) (lf 3522861)) (node (node (lf 1187977) (lf 126455380754476) (lf 1187977) (lf 1187977)) (node (lf 55531042054213) (lf 7305658325498614562824) (lf 55531042054213) (lf 55531042054213)) (lf 107598678076773038304280612) (lf 3506545)) (node (node (lf 2080595991) (lf 112163608428616) (lf 2080595991) (lf 2080595991)) (node (lf 14564270217) (lf 882787994900398102) (lf 14564270217) (lf 14564270217)) (lf 109412288176133265261609034) (lf 14227767307)) (node (node (lf 1333122667527847972) (lf 9150548947436481200212) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12544308438262711230546) (lf 891820483057057828) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 13872496543863466164312) (lf 116555749425176))) (node (node (node (lf 106507) (lf 10469900316) (lf 106507) (lf 106507)) (node (lf 1581239) (lf 999906877670932548) (lf 1581239) (lf 1581239)) (lf 6241820749) (lf 3342663)) (node (node (lf 1286277) (lf 116560447045686) (lf 1286277) (lf 1286277)) (node (lf 125908377182341) (lf 8191147077034557440008) (lf 125908377182341) (lf 125908377182341)) (lf 108203214782563847118798886) (lf 3416479)) (node (node (lf 35736342732825) (lf 8486529204579442917448) (lf 35736342732825) (lf 35736342732825)) (node (lf 15906480325) (lf 7305793441184017317910) (lf 15906480325) (lf 15906480325)) (lf 15906480301) (lf 126452897808486)) (node (node (lf 24741897609229) (lf 126458065109076) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 7969885243834116915238) (lf 52232641372183) (lf 52232641372183)) (lf 892989) (lf 15301640216))) (node (node (node (lf 6346382602072256233604) (lf 9150485875051465343020) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819292335) (lf 7231799291609604079624) (lf 12819292335) (lf 12819292335)) (lf 1008928926440472734) (lf 3178841)) (node (node (lf 963857191810515078) (lf 8265042170506912530496) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 127007486189767) (lf 8560262102494514708488) (lf 127007486189767) (lf 127007486189767)) (lf 9076870067985174806694) (lf 1105944)) (node (node (lf 1335331) (lf 954875278302806092) (lf 1335331) (lf 1335331)) (node (lf 13893198023) (lf 7969741125347505913888) (lf 13893198023) (lf 13893198023)) (lf 1657386792662171696) (lf 900814488306286616)) (node (node (lf 7449485359) (lf 136353804124246) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603593) (lf 7969885249331675054128) (lf 48934106603593) (lf 48934106603593)) (lf 3482023) (lf 819740901605031964))))))
set_option maxRecDepth 524288 in
private def p22617 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba211bc28f046d339624c817a99c7055c07e4cbb814205d2647c0c5047d31ae0608398986711ac2f546e9851e083c11f46e784fa029a372c42b075e321a371c6bd05cd1b861bc8306826702e4099836301011b7e00f82e48dbb0a9418746d7854a0c22367c379061d1b1e0aa8c968d8b19442f146c18bc6194414446bd85520a9c2cd46b38cda1b6a03bc05f00ed1abe0248c6a8d530dbc647405380be014a2a1c0490d8115062ea85428a7f17542a044c18baa14fa224c5d708910bde2cf84c0822f018408b42f580820bd20cdc04105ed00fe01f819a81ef00f407b40f3807a03ca07ac03d01e90d2e032834a80eb017c03a43c18b420f021e2c5a107890f0e2d083c2877f16841df45c18b3a1702226c5d70899112e2eb844a8b8b16742e243bd8b420ef2352c26f1865130e2cf84c2897b167c25e44bf8b3e12fa34dc6cf0d4919f6367867c8c871b3c32146958d9e1a6a334c6df0d89032e36f80ca8ca71b7c33445f98d8e17e2304c6d70c11194632986508c7f194c31f46398ca618e2314c6530c51188632986208d271a5434946898d2a1a2233bc6950ced19b634a866c8ccb1a5433246278d2a189a353c6bd0d5d1a8e35e86a68cd71af433546638d7a198a34ec6bd0d39185637486148d1b1ba4354468b8dd21a8a324c6490d1917ee34585fa8c631a2c318462f8d6618ba2f1c6e70bc51b6e37285e28d8b1b742f146c38db6178a323c6e30bc5191637085e28b271b142c946158d86164a13ac64504e917ee32382748197185406540038bf6000a2fcc5f9000532c60238cb08cab175c65d44a380d619521bfc0c30945021e03380868107019c04141a3808e068a1a7c06d069d069e02381a6834b011c0d241a9808e06a20e9c06b03a50c26024830881fb011407e4103808a040a02ec04300b90206033808080ff019c03f408580ce0212080c045020103fe02280fe80b3010c02c40d780d2035a08fc069023d0c2e024830a861b0124186430780920c1a155c2ab06fd33862ad85ea8c7b1af431e4cdf8be2311a66ec55f03e5336e21985b10ba533662f88c48861f01241874cd781860e62039c05f015a078c01380728c0701a40a98602991b010c6464cd584360e142b84cd386020fd2307c38109fd02263078088992700b40218c928d8303141bc80a68c0703141bd80a680ef180c03b46598d82194c328828c8c47188c32c4cd180d6082c053434d80da0d321a8c06d06a1333e023820d014d333610d8c9e99970dec2434cc9843615c2663c093047d087610e8570998b0df4661c2170ae1184e309808899830f3c2224cbf844e24ca304c609011132f61e782e29923028c05085708c17023c050823e8bef000c044860b0bed18ce02281490c65197e052839c8c0f192432f460399220222054c0c1047d014e01d80a900e6014c3018606997711441d48473089532e62398a188393018c0e44cb78c6e1b4265ac26f044e0a3264dc043193532960218ca499671b343264cb1841a068a657c5c1195b178c36586df0db918de35e86368b8716741d2841b08a6170a300c6010ced32ae1cf848c8d071b7c3414ca9845e0a1a653c16509211b3636786cc8c23184404446718dbe19c2652c0bd1919328e0b88298994314146284c9f86fa15c22bac37d0ae932761be80a680ab010c02a4c8b808a05546454c9b8176323264cc043005e015605f80548c071b1c3014c97808a18ca64ac04502aa09543194c93816a015230cc03d0112186407b4c918c121b5c302460d8c1a022232dc6c70cb5323e14f83df05ed323601780548c331864363860c8c2f1b5c30b46d9865e0b92311c6d90c45195e36b86568c171b643054633819a03f22fec5fd0c651aae36f86aa9917095407e405b8086016a35dc57d0bff17fc35d40578062015a644c78308161dfa643c2d1190b11ac1e941898312166a641c52d0ba5170e1df86770b86180630086d2990311740b0848c8c831ba43204c7f891619c436f868e98fb16742e1424f81de093a339c6cf0ce5187e300861e98f701442068a828cdf19bc340c6e90d0119ee374867a98f3166c00d801d097131de2d6840907c703bc1f146558426074a2fac4370bda174a162c2c50006195436b85f498eb122c1cfc6cd0d9e1a421cac39501260e7a639c4cb0bd20f4a638c5a107fe0e8c1de4c6f801200741714c6d89ca166a32ec093014605da30dc65d0d66186a635c30909ca13b42cd4c698132027c0104c678bc61a6c36786e086ff01241bf830698cb03441dc4c638b2a16641f9417d808601520bcc17d011e05e2630c55f0bd5128e24c837b07390fde108857287e30fdc2cb83f0893b128c24e85ea98bf125c24985ea98bb0dec1ce808f090512061bc8049065e0a94184447d8902028c23e433b86f6120a02bc043017e0cec02b4c5b8bc60a1c36e86df0c9531662d484210b85315e23785ea98ab11542eb83490a96314e22485e30d021ba436d4c518b3a170425f8c4f8d961a6636f8698989b079c625c5e30c7a1af43714c498abe311e23385ea988b175c22a83490899310e1c58393014d31062ce85a7081e170a06bc0d7023d30fe2cc859709f613d410d81a2987b16742d485c287670ec41d980209877154c61cc22b0b0130de22885d708e60ea42244c358aa2116c1ab4c338456154c0f341bf833206fa2dfc59d0b7d) (q (ReplayFast.packedGroup 6 0x17942f88c8f0e460e643a28adf06c208ac0fc871087c3004c002835d07a20b8a1eec04300922bcc57e831315d60c4404f808d05e717ac044c35f073100fe27e83110092010c0098005007e1254250849b093e2bcc54f82f316060c540448aea85e7010c2e882f315be37742f542f3808a010c54281390166027c046839900860a8457585eb06a6010c0238ac503fa0124579809d00720044102855f06ca2be40e98a7306da2b4401482a383b601da150c3cf1bc2060e1e7818284971c9c39782bd0e6d06162298d7a807f13f401f8323062e0614214843707f60124022849509422d9c5ca81050df61bd42d385bf0d9219ec1f083a90ded081604f808d06b60e620c2c3170622027c0468049008a1254250849b093e2d9c5ca81050de617ac15f83990ab61be201fc4fd1bd6125401f418380260014173855b05c500fe1888013000a00fc24f818301130f3c173808905c5060e2508b908113156c6f0403f8092011c01f8be1035a2f0a01fc0af01120fec1888047008a00e418e849b093e06142148437079e1bd437586fb16c6297452f8bdd05e60bc42d383dd0b7e1b240c1803f040a07f460586e917f9061604f808d030a30742e885eb048f0e64103c55b0a750616009800505ce338417140898622004c007800501120f3c17382e301ce156c24f8c568113011424a84a116c604145c8403f82720224308862f0bfa04e401f824501de09941428166830706140c1861480031374103860d0cb6066c00082a30542186412582470b7e18543644ded820e0f6c37a4deb891213f26f4c4ab0a9212fa6f3c4af099937962358de09bc716642ca83f49b9b37345634de1801e001462b80e68ccb19943694ddf8a7614e425784d09bbb0274046853b0aba08ea613c5b5184d13f61888dc689f313f42ca84f89b43155c6d040ed81da03ac2fb4ddb8aba17aa6e8c1ad0362374414a8bb89bb308bc1464dd787b62ce26eac723045e1d125e8c049008e010c55f8ba5974a06dc5e84dd3835606b456e4dd1808a010c6e7cb41155e04145bb4c31808e01140218ac3169604145bf4c29808e01140218aa302122ce2613c049008a0ebc1fa4beb991e30125f4cc8f18011366024804500862bf454283db15e5135e26c8be917c2135c5f544d99862309c26c8c289863136c26e8c309b9b06ac5704dcb86ba17aa6e4c4af09f5371e04f808d073937162cc818c816b11b41e9402d805a02d26e1cc6906113706051809302f536fe0c481a2822f111c08b4dbd852209a2159c2b30b3502d605a80589b770b7c2684cb3996617126dcc6a70d0d36de02381a5002e029a6dac6cb0d3212f26d9c5a50b7d36c61d78daf8b72166a367c6cf068536b6017805a990f10e46434dab857e36a625584bc9b47052c6a140838bd204d40198082986b12bc6d146b388b61acc61a4da78aca12b426041f58abe01f40fa42c985920b640104da588c235e26d1c52b099536860c884c29b3f19dc1df4d9d8132022c1ce448d9a8a12326cdc6770779366634984909b2f11642484d9580ce01ac0fb4d9380ce01ac2ae81f69b2310d41e94d8f82c210842484d8580ce01a46c24cd38b6a334a6c6cd030c89362e1148d2b9b0e34ac3684cad8b3a32b26c4c4ab097d32b66568d878a4617026c2c46902e204d26c1c5a90b85360628c84be9aff0d242244d7d882a35ee1d283be849f16b41274d798746100c1df4d77802a001c0734d75869215026b9c5e90269138e271859a8d771aec3234d718c8e1a7425e4d6f812e022c11f4d6d8c8e17fc2bf4d6b8c020efa6b4c5ff0c8d359e68886449acb34941de4d638b3a16fc3658d618d3219a42c584be9abf084c0c381a49abb062c2cd4d5b890a023c1cd4d59818a0e6a532c06506de1822056c0ad016629926abc29504713556105823a9aa70de41cc4d51803a34f41d980e69a9f146c28a89668e67142c288850512c11ca628a84c307db313c2e042af876a0fb4157859a84a3011412842f789560bda393c7290e4e0afc399472985820aec3944d4d84de08ac62d4d4b9a0a14fa6a4c57d1a5f17fc36845899a5e052c0ba812b04d9094602483f0849b09342c482509a8f083c1414d458d261b6a6a1c06b042a029a6a0c219034534fe1b2839a9a7b12d469dc5b70b3534e604980910ae10906268855b0aba021a11cc241012208e269bc4a9097d34d62f684650bd534ce23283d29a630f4c2cc84ca9a5f052c34ac21505050bae34a86ac85c30b8400682ea9a5b191c695c5ff0b0134a605c80829a4f174c2ca84cc9a4b19dc36d4d238bda17aa690c5491a0d347e3388699097a163c1de4d1d8c8e1a9c2a04d1b85b6134268ccd13077d345e347848a98e70b546394d1589660082689c6770da631f2688c673077d343e15b84bc9a1b12cc25880209a17104c1df4cfd88a633f2659ccb3051105be0b7816b014d189631286290d9a178c2c18c7c9a1332b42df435980ca017c1ac4d0780ca018c6804d058d9a1ab2681c6cd18f93406255854099ff17c42f54cfd874a113267dc03501012fe65fd8bff06422fe25fdc31706362fea67cc2110ae933de2af836899eb053c07e4cf3847633c6052839880070a6c0014cef893e17aa19fc14b02f5017619f805c99db031411d4631855e0ab42cd40038c62000a675c6bd05c533a61bc830899cf0a5c2f546e9818a) (ReplayFast.packedGroup 6 0x15b2123c061018e04fc2fb42378aaa12f2103c5a5095236d42e04201836206dc59c41ff88a60e941de419b9a8a12420a2c1ff0c1104f61dc859a82730a3424886930c9d02ae2ad8c56811308ac137828c80eb0f840248bd1007f06b45da400f8cca0ca2000c311013e02341ce8145011204e402480430002003c2508a9a801f010c00784a11531003e02184a1062a2a842e8819a80030c8c0a28089027200fc188849b000201240218ae700ea29bc01480ab027a127c0074075893e08dc2f5400f8bd6027c04e808d0092010c01c801107320d4c2af835b03a62bbc566836f040201dc0ed823b15b1000609c8089028a00fc2448075086e10a4000831d07be1d1c29084d880030c4409c8145093600fc0078237027a01140218207150e29d40558000846f027c04683650731081e09c8075086e066e24d8207001d01d619181450112010c03a8315035e2aa20c1c049008e16d427d40758272051401f8311008a010c03a83d507be11042e88a8680eb04e404481450936003c18880430c3a01d41238aec80eb0c4409c8089028a00fc191861d0936003c1b9813d07f6027404680110536060c2af855b06ca0c9c0e9826900ea08dc0ad80430072066c30980ad015629b20cdc1fd09f901d61b9809f013a010c303819b09aa137423c85731609003e67781388003017c09c8089028a00fc1ef861d06e60c8c24483fb0622010c01c8a4b149a17f424f85eb0a8a003c2148747000213642e28d2f0af5003e0218aed005211c4188800f000a1104073831f0242133c125809d011a010c01c83530abe0d6c03a823b15f6181457081fd14c91876021800f000a174421885ed086e2bb439a80e7057e0aec234874319c21cc227ec201159511e604f808d0732156c298431d862201140218a7f062a0c745434323828a022409c83110092011c0218abf157a0c54563831d8936127c2e884fc828b04e41888049008e051418e832308f22f8c2e88dc70bfa127c27ec2470bd511e609c847909fa180624f849b0bd517f60078005079a039c234844488f30c74191814508f201240d68bc488f311e409c4247813e023412343278a8a1bc437685c50d961aac68386ee863b0c4404f808d073a01240448145008e2f640da8089028a01240228b5f027212845c6810507f6304c19385d10cc61bec150c6d10b89051609c84fd093e060c233831d062e022415085eb02720c5c044831d09fa12840a28105172611e62e8820783060c4410342a1862201145b285d1040e17aa0a2c03f062204e40448317063a0a841ef8373013e02341ce86f5028a0fec244843108521bec37985c50d9619c41e083a7074a03cc23c86490c390a860238045168e06b459f41838622027c0468398811304e41888013000a32f40078139079e0014009831105ce060c01f8471054213342e88cc101ce11bc04442a1879e0c7c15085cf088113663aa84290e89125e30085c4863f012402285990b2a0fe2179c4730e9102260448cee827304e40078005063e11a417943978b4e31f2192c00f000a039a18fc1390bd20c4404f808d072e179c6f242f388ca039a09cc139007e011417983250636125c18f81b116ad0c7e01f832507be11c418f449788e20944023804516960f7c3a44325807e11c41288049008e01141928bdf092e2d22192c13905e60124022832503622d52192c03f027211c41288049064a2ffc24bc3d90e910c960d882f389fa00fc2388049008a010c1798af115060f7c18fc2510e910bce01f813905e50c6618c831f15cd0bce23882510622027c04e808d00920114021801107320c9456c8a8107b20bcc2f5855f06ca1c440e984d914dd0c96238825107ae1d22179c5f11ba904e601f8139052e0a8e04e808d047d08161028c0f064a304a102c321064630920fdc317063a0c6c60d413988e20c4409c84a51b8d04e62f5809f013a023414a8c6b0abe08f201fc31109fa00fc0fd82f3062e0c6c102813906220c5c18d8205092e027c04e808d0dd20e62102c5fd0926306209cc1fb05e613f401f849706360c5c188809f013a02340238045007200442f5808918322d845ed8bfb0932081405881fd171e0e6460a813906a6157c1b2836d03a62c941518bf285e707ec01f804905e6011c5ef81ad1781022604f808d01110bce0fd832109fa00fc1798493092e0c4404f809d011a01241cc862f0cb62fe4374cc610475196e024804703622f62151c023054518be0468311013e0e6427e803f03f60bcc24984970c1b0d7c2f543e1843e06c45e842f3892e0c4404f808d0092308c1908c1107c20bca24bc09d009217c4306862f092e2fa2317c5f1013a0c6c24b8bea8c1b011c306831b0362125c5f2460d8092011c0d8849717c117f6009800507a2119c17141fb8622027c04681fb07310f7657a831315d907ee27e803f07ba17f41a98499092e124c188809d011a01240228043007200443068af115062a745578ae9027200ac2f582050abe0d9457b823b03a629c41b68add03f602ac26c80768c1b125c249860d18be010c0248aab008e2afc04e808d0abe08ec30ac1ab15b1183604e808d008e010c1898abd155217ac2af823b03562b5a0fdc047008607f40fd8ab68bfb0d7c27e803f18be0f7226cc1db03c62a921eec311013e0274046804900862bf4579825109b20c4c57583e107ba))) (q (ReplayFast.packedGroup 6 0xc042b18bfa839312bc7204181830217e431d81c89c8712bc2674e4186022fea55bc5a7156d26360b2828c92f326344bc4e3f874a0d2471ec41105760ef41ab866b0ce938ee115828c9c73104415d8d0098eb31d463e4e379c6e15642a588969c6f25fc2a6888299fb33f44da8349148938d644888af1a4b0e9462249c39a4a074c4bdc00b003e0b8a4bcc97b08b611444bc497b92f611544e14e338b0e30925b1c98d1bd622345b14e31895e34ea5b1c6691c5e1b2c5b14deb8baa37aa717c98d12ba281471684171a012666293895c915722ac2a5854d1109221e4cc854b0a9a221a4ccc9990ab222c2716c99b05762572706c4b309623832715c413082e106c3d44d4b9a9617022b5c56b0a8e153444c49c58bae17544e2407b88de156c006807b05ba2f02714c9d5083a252a713c9d508421f0a24bc4970781385e08d811900d212cc2588c691c2e3832712c4b31af5387e11382869c3b094c7124a73845634b21fece1f07fa29cc70e466f88a619ba575caeb1c25389618e82689c4700440c681d1014d387e7128e231c3d384e7098e0c9c4b26dc4e9840b1285388e20084171299388603480171af5387e4ad83ff13dd38764df84051291386e2d485a511e52e3632a84731719386625685650a7d36362ce8d8c9c2f120c18f4e15811a027c1cd4e13813a074a708c78d08122292707c421080e10743d34e0d8042382e08d8d7a9c1338242078423129938263d4840b0f89381e259818c9c0b05ec09a4e03814a024c11d4e018bae17545074bc197820da26ffc22b050d37f610581d29bbb12cc2cd4db59bba15342a388c8986f11cc5c68c36911b36d42a5854d0a8e223262cc41f18b137866f0854d0a8e231a4c8c9910a9615344474991918615644d648ab915615644c84dc3896612bc6e14dfb822a31126fcc3af085a0f4a6fbc19f1beb13ec27b8383060d37ce0ac826a9be3156c56d4def8b0a13026f5c5d7142134062eb8d009bcb19a4325828c9bc329042a988c29bbb290c2a988c49bab116422889c49b6b36d44d58559118119f6342867d18ed36d62a88553111536ce2d488f49b5723142ab8a2e9b4f0ea42244d9b825a09b26c8c5b7096e166a501cd911406115c4274d9188a211744214d658b32165c6b24beb97d6033c1364d7d84de31626bdc26d04d608540e94d65833e13fa684c59d1a11356e62785be9a9f073c0fb4d458b6a166a69fc27f04d134de69b899b08c6214269bc45b08ba20a2697c9c908aa2612692cd1503a50fb62a483ed1b5134762ab86689a2f36a441ecd9b0d3d0dde230883c869b0ddc1a64d1589661342689c2c1184920f622984591079342e229845f132d341e0e3826c9a030e946124cf58582347a677c19118a1338613786da931b114c22f845913192fae1368beb023d32f60e38b469827304c34f4ca18d161b22635c4a90b4a328262fc4d3099a0b7468a4c5982ca066a61ac651196930962d08d649847085c1344c0f81de19e4310810c933b169460742b385620aca444c549111109e613c826a916f22dc2ab8555111522de45b8559133922262a6854b111130761d083be9833312c0f44c1581720202609c6770789304613b8286981f14142e04c0b8aaa081a5fecd2507892fee2da84f497e715243344beb850209a25f4c5d5095615245f1cc67097d2f862d784fe97bb024c1a84bd982c6057c3e84bc58b6a13fa5e1c0db00412f061bb83508e4f1c9c4054bb781460a0a5d2c5150a2e25ba5cac0010e552e466ef84d2971b1a0c68b4aad8a9e2ab25b3c41315f217125b1c4130b892d86292857a96bf0e3c0534b2580262c925a4c3b500412d1e2a48d00967f1a3435a4b39823204d2592c09f06a12be636586711a152bce1e18aef8cee1a7a575c18b0999181e2d2860701612b9e2858db295c316642ca83ee95b70b4c61a4ad1856e132a566c14f01a6047a55ec0c307392ade2008d8c955b145454dc66915331b2c2e24a7f856e0f0a53ac5af09e91bde20a86f694e7101c20e894094df31942cd4a658042297e1db859a8cdf0e9467e866f0779082668f86ca80ef082403b4a5d9a260f12526c0a102f50e7e1cf85c4949715944ef4969813a00824afc2d309a11d562a785e285d70bac25f4737845e34b2399c20b047d1cbe36585be8e4f05843cd470780021c1a37ac59f0de91c8e28b86f08df30cf419984f887fb104420983fd12a11bde20883fd0f4d1bd62ea854909563472312c59d0c49081e282820685ef0dec6ad42058a920bda0fdc1fb04091bce2298d7c822f050408b46f18a9236aa377c0b91a7d1bb62828d4e8dd703146a943598aa20d62354c0410d51014e01180528dd311946c840b18a8e369a056c0b1015919960698cf48cb7167462c464f82a6035a099c033026519263248aad03622eda324c1ab035a2b6a317c42b07a5187628481910aae34da309c20d0351181e6828c7c8bfb160469785c48b130a442c44085817202122b9c671077d0bde16082f68adb15b42b985510a9e26722b9c56d145a15544d5456d8a8e152c2a4899e8ad7225c2a989e089fb145c2868521145113664b5856512e1128e2db84af09e9127e291850f12d111e6292852312c50f8628185170a2a25a21b7c9630e66257a194c0510fdd0c9e2cd86bd064712dc010431d830e128a01fcba5036200fa125c56b014a) (q (ReplayFast.packedGroup 6 0x22fa246c4130c0e16f42ce848d0bde1e3c45388bf02ca0c042488bfb0d1e1a442b186ab1bde340a2f7c57f1afa158c3e58e410fc5123649589170b6a0c0427d8e1d04c911d61d2888d119224cc1378d66816302c450f80b100f611d4169855b091a291223ac0b1148a22340718dd51bd6279446287e90b4210546be8263125d02c60588a05016201ec23a82d30ab6123450a4475816211d450a457f845609bc6b6447581c625e44558deb139222bc3e785a1082a35f4131891a816301ec0588475144a156c169848c88eb02c451280e313aa221c07189791bd622d44cd8a23045211d4131892488eb168413786c318b61a0413b87371a4902c603d80e308ea02c405585ef13d602ac2f78de10ab62b6c46587ef147e291c114850f0aca15f435b86710de502c607186b313d61acc06f8e21132201ec4da876b11961fbc70684150afe291c2ff834908a208a461b89ff016214042c0457f8cea1bca058c6a70bfe02c42bf863b147d1ace131847580f611d416980ab0ab617cc246c52f09a511d62288deb01c6223423a8935119627ac13785a10d86178c340865119fa045413582771bfe291a23ac88d08a237ac0718475130a244444e834904de1f0c4f4823902ca08ac65a864b0cd20d3452d44759bd6114444685a10bf601ec11c844708ea123423985208bf7241c448841d0f6512366f5888d08ea11cc2d0852f08a20d2424684150f461f2c3c7826f19b61acc2f28ad08a43037c7108e251c2e1d24706448d911a148443a88a7045e1232290cdeb0452123448b8d7d0f9512362d884330b36300c1da834e88eb16842288475120e22443d9826f082a123223ac3a50b4211441a48c5508921a0c347848b082a1e8c137878e888f24cc46487ed083b09bc0b28c350bc501ee20e8a1100f610742238deb08ea287a03dc41d00f6291220ec5210bf625644578a05083a153429388a914251c5e114857c8bf7148403d8a148a4301ec2238deb01c614846da8475133222d44ae89d5144608a420b85fc88eb36d414280e3024225542fd847513d118461da859a8bf70e94071895508a2280223ac527083a11442ce85c50bfa1b2c36886d3044a08a411886690bfe1a4c38c87170bf62d84245837508ea1842500c52716cd25566da89549387104c48c49559296220420989751233148c454c2290bf914860718a2512ee232c3b589eb1bc2114471f83a5082226d42908501148e08a42c085730d6d1cde08a826a888f01ec22385f3015514862ad80df1c423834266450d822a09dc135444781c6111c4ea8447110e01ec51288b5124a09bc717444781c625e403d8deb0a42038c4bc8deb0a1a28441d2888d135e25c472d8e3d088e31fa286c50d0a02038c4bc807b1bd61cdc4558997142a246c4ac88af057610741378e331a111cde2d0850d0a02038c4bc807b111a1cdc71f8907136a22441378b628e6f16844bb8e5d16c51436071897900f637ac28685219c6e27ac44e894b122216741378c590f851436071807b111a1684729811512f237ac2868a151236256445785211425143644685a10a1a396c48389b513662244290c52112a914362d08e5d1c7224fa03dc26300f614342e680aa8a1b038c28689d50a1a01ec44680e312f214046f585a10e6e22a448c8a0112ab09bc53947379bd601ec07189790a1a168439b8955022a266c3ec8e2d12ba0d2420c866e8e6f2484458826f1c8d143603d80e30a5214344f28e4f167e3932286c0e312aa04544bc807b0a5214042d087371caa223471a850c8e6f16844468deb1386396c4d98891135e241c1378736938716844b88e5d1c69255613589c304c2392a03dc26312aa01ec6ce8dc7059a156c575826904da054408d8c5f04c20044709495592aa266c0718955130a25544cb8deb04c625540718979127e10442d08e51111a2244483898b0f6609bc239848d82ca12324aac26301c60d4c72981151ca22e344ea8353110e038c4bc8deb1cb2255445489190576395c1378bfc9cb30d4c44383a512ba0aec72b866f184a0d24490826f1161395e1ff84190f892e361a980e31ca2394c08a89791cae397c5c6894a9ca3037c0718e531c2e39647284b8d9cc22e344e04e61880a107c3da4e5f9cae038c1a982631ca604544bc8deb1cb6397c2a5855910f5397e6f5826301c60d4c4bc8e53022a395c72d85a11c723976482826f110139661da8e589c2738840108e13013a0a0c1344e399c721b0c3408d249cb70e942d08353057610441de866f0cee22341a486db125e09bc4624e5781c6272472b89589cb316c470b859a9caf0d4c45580e304c625e415d841117fa395648d826f115d2ff62d08deb17f931fe15d841118fe07fa71cce3912e11afe34986be8e6f175439b4e539c4a35ec005801f1ca30b8c2674e4f93be244444e89e91c9e252a6e3c07b0ab6371c70684ca8d6b094c134450d9baa37ac33486b7148625c451c850d0d69393e2868c3a9c9b26144e489df13d20d240584e4b8d2a023c0a580829c6b175444686db0d1219a435b8e4b1c9a393c61d8e349c9f241c692891a9c9b26cc6928a129c97392c44e469584da1a541354e4b8baa19a435b89df122227a42b28e49845615f235ac8c5125e30ec521468b8d161ad2723c8871162287411485011a59270e136826b042a270a638c2bb18e139162ea86688c77) (ReplayFast.packedGroup 6 0x232c10289b499fb0764677cc7f13d508160c88204916f09bc45b468d8cee1a3263fc07b08d2158469141d983b231fa670c1191be531fe522807b187227fc4f58a15148e0e8c229886b071a25da0ecc26303b11a7e508845313c907660ec88b90d3e114c4f2845300f6244444e89e9071a252c28b81911b121c8e34c86b718751a7e03d89ed1422272450983a3071a256415f87230d3e19dc1e0444d8b5e11320f0c3a5077a19d42ff8d0103c216020ecc26303b115fe1c4848683b331fc45c81d900f6279449788c504de340415f838d12e1076603d88b918fe15fc0ec8a5b871a24cc464897504de296a633c38d110115fe0ec807b071a0e944358881074a21ac1c6857e90d70afc28b8d168aff0e942cf8c67120911362f6843b190507664f485d7089a16bc44e81d913bd113643581150bae167c44e891113821acc1d48689089a06442bf4c7f84c631fa65ec093090d31fe50889c9123631fc1d189ec98ff22bc2cf8c679b3e1aca4e3c9c708a611544c149c7938e117c4ca49ad857e24f2496c9e3125a26b41378d1294030e941d489be83b3140c2b281d88c7f0e441c480a683bb36e4622407b80f6077450c807b03ba28bc0718a0104be077403d88ef0c7e16a403d81dd18b7276c50485c30fbd280631f81dd00f6175445e854d0b3a280231fc1dd0c7e01ec51a4c598b6a166c191c4b5064530d66c8802097fb103c3ec41dd81c630d45fe81dd13aa315620d87d8986b077450f80e3186a175c5fe81dd16c222d462a892504be23a42d4844698ab15242cf826f0cd21b2c28e85c4986b07745024bfd83ba18fc5124be98b6a0c9a348c5490d21111e2558549088d0a8615084be83bb038c0ee46f38a922ff20eec07b18aa30d40ee8be90de531562a48daa97d3097c5f48a111b6630de2e187e897d3097c255851d17d222bc47285a919dd30d60ee86f3186a279444e825f0f86237c21085a90d2314740c88bfc888f147467741dd8de601ec61b8b3f1bd616740ee8447118a24bc6d5841d0fd1111e2098deb0b3a15243488515088d077661b8e55074a077261bc9110b3a30d46f58b3f113a10743e141dd8a3a0772379c07b0c7e28d431f8a250c7e232c61b863f0de52d7e1da84b51a8908161608c1304091bce61c8a45142a291c37981910a322d7c33a4c398aae152446146f38de61fba61bc63f13d529ce13785570b3e19a435b851518711a9628a8a730d492bbe57781fe97d30e940ee42a18d3a0a82346c2c10789077620984590bdd07662ab859f03b219a43618be90d6e1a342be81d715b507660ec86b70d321aac6c481dd15b530d62ab8549112d2ff62df8c4f1b112fee6b585be971b1a8431c81be96bf1a746c4463f8c7e01ec50c8b5f0c7e287a5afc63f04c62e3445a80e30a9217542cf8a0517f6248c4e8845303cf191c31e8191044e079c5af4bfb81c62d840c8859f0a322fa25c6c8b504de24925b1c01b1c152d86502845313a92d7e137822718b52cfe22c8451139118fe131863f00f622e46f580e313b61684500463f80f622e459f859f1bd6284c228844685d708bc31f41d9895615f40ec81e105d62b6a31fc5190af915fe137859f0bc618fc352853d0afd2cfe03d88b9167e2d7c6f580e316c21e3c44e8165082a2d8c0958239045e14645c285d117112d8e3c7816504d609dc37986790ca208bc1454b6188a209bc115859f0a3234b25afc59f1bd622bc3e7816504de038c4e484590cd2192c71d4b3f8f46246c03d88b9125e12ac43a80e312221bcc33a869d0322360245ccdab0a8e15342a488b895d7038c4e44655942619544fe4adb895614fa500c9290fbe22f45008a0894e729cc6c44ad1811e028c1ce4a7f8baa319c6d44a738c7e1a8232cc6590b01044607780510222124434bc6210d2d296e15f8d009403114420e49c3895a16ac2b289b98332137a4ccc38716bd25566dc84c0929b007c1dc494187862bbc6d4435786920d5a337c349058207fc3378675022a1a9c65e826c91b71af417248b785823402444c889116d22ae46d87b901de26e233ec3a90cf921ae6bd826d003621aa33ec4730cfa1952443c631061d21ae00f83b91ab91ea62cf8be88f4b2bbc261448387e60fd41c084828e6f39844a084090f491c6672b894d08061ea2359c5d50a9a3382348c5a108b22a6a23ac453074a29fc26841e784ee11d40f3423d9ab20314052823c8d0b148c11785fc8c7703540804607818605ec2fdc0a30735148613b8475838e09a2058c22f10d501ee290855b00f62b6c23a80b101c6287c6da88b513aa288c50d87d90a1616942b282290836181a290c475140a038c4bc84750162275451183a50fb2148c20d85ee88eb11d403d80b101c614844f288c51b6a270c52145218ab62b6c6da8521113a27a43e189df0a4608a42108ae70aca3522290cdb50ab62b6c16985210bf5181e68186b90af9148620985210a1616942b28d030d7215ea2fdc0df1c421da470684d088eb02c423a888d118a290c24687e888eb02c44468475142622bc24687ce88eb22340718979016201ec6f58475113a27a43e1848d8842246223ac3a5082611d424685230bdf35ac2e24521923222fa246c3a513661fb424686851a4a045413c8d8311f112362098d1088eb104c446859d08ea17ec209859d0692181c61b8521091a14ac3f1892b1afa)))) (q (q (ReplayFast.packedGroup 6 0x29da702c1a9034a096c0c44dff819e047a6f7c1f10ac137862de853a97cb17ac1af8849818a0e62406c08f01460e62404ccd104d102fe0ab810280bb02fc02e477590921dd40b2880c8677055c19d4797895e14a42664213830e084c0d140d381a62f923b8c79702ca058c3b847978f2e058440445058a0a24943d1816110251416282885102be1f62282c16502c61dea270c50509c1375606681009b8f086c0d44d6382aa040a689c41b08c23632459c5ed1a25225628a854f0b3e358c2c2858317c51e0644a878508261e02456c89b116610543c648958842106c44a4893912622b26dcc3b307a536d61db83f49ad71a9c6b5443b8bda10ec2e94db3839a01ea6d5c55f047136a6096811e85eb06240d3429f86da0a7c17a4d9f970e2e0c1ef8b2e8cc319c43304d89820a2d026c1c5d1166d36060d88b588917116c245456f813e02742b74d7d86b638526b6c3a317f535ae56d81c703e535861e3859a9a2716c4689490f80fa243a337c5490cdd2b6e2a48ada9aab15246d44d1b8ab6346a375c3350dd50d6622d835898ff157463f4d51803e3542076c03d01d934762cf8d1c9a5f167c6b04d25846a08cc0534d1988aa191268bc03718de039a689c4310ba504ce09981f898e3117c6384c9d8186327258dc06900ce2c6a036c06700da0da218ac1fb15d20c5457f4d1181f234061fa838107e533be4fc8a1f08e62842671c4b1059e132a4b4c09712d133861d283c2997b16dc27d4c7f89661332526c0911499319e010811b04d518462dc861098732f2457f81ad17cd2fbe095814b84d6052c34a4baf9c2222ca52fc5b514bd2c7e034806b04d92c6e04580951c092c4e5898bef163e077c5dc4b139626075c0f18b1a96272c4c0ed8bae982300c402d4be5829e03fa12bc25704d52f2e148826a95fb2bf45f281b118092f1e01b82e2974b09bc70f4af1811e32f21c0c38106112ab606f8aac9537167454d4315862a2bc25b1c55903d52d867078e08967f2cfc5b040d581aa166a57ac4cd096212cc556c0d9004129ce45a88af08e6229a52dca8707be2bd2352c45b09210bce3ab82f30ea115fe2bf86a48e6f16e452f4411882238ac714441192ee27ac2088a248def1bdc39b4a0f8f9e11cc3e54a0d806e33aa4f1c4691a4526ae068859a921f11bc67b405395fe014c59349098ed6144c3b148b98b4e16944fb48b780fa07da373c27b0dcd21de2348cfe8f431f3c20c89588e57342c69746a58f42243a2bfc9090802242420d87968023067400886a500f611a41fd85f102e212942bf872b082e26aa395cce100f636140b883910be21cac14c87b59aaa09a2395c38d04f61cac31f46a580f606741fd8011071a15fc13188b713d50046071819d0d4a1ed400846a59172067400889c70d4a106c6f587ed08361e8c53984530f9d1a964f48911032208ac13785151b121a9435081c70ca230441344011802221dc0ce4915881e1efa484c909081e1e523d0c91508061e8243bc07b04c227ac1c688b68eff21dc20b841b0efd21de43b84230f01271e44e841b0f1d26b64d684171377106c3d649ad929626ae21187c28f6b279420d87e88f4f26ac3d3841708461ed23d3c9ab1296106c3d349ab8802102c4a5492d881e1dfa449c8930802106c3c148939126103c3c048b78fde10644bb4011833a038c45b83ff125a004413249458b6a13da496cd1100f5230e49689ad11851ef63de87e90832100c4a747bd93761ef4206894487ff26ac4d687ad07fe1f2a4d6c4190806254a4d5c94b138210343e1492d937e1f04206894891871eac1ff87c8916f0e3403d48ad91362294201878c8aff01ec23485f10bd605c4252835f06ca33841e98135075e15fa3d2c3f519c60fba386c5a911f11a46000870c8a83071c2a0457f8bca15fc3484541868a150234fc091011e0a0a348c46902561292346cbaf178e14f45e5466f895613020cec0e3033907fe2838a3a833b07fc12f866f033a36cc4f28a1108a60e9468c466f83fe097c03d84690be217ac0ce85610d1a19bc4578869074a114c2d4892d119119be346825f00f619bc4728453074a23e42a4886b071a2352346c89d04be237c337c5a90d2108162db84f683ff22e40ce869f040a342c3d281ff0cde26ac46088b7141919be346866f13651a362cf8993115a1a3435941ff9bd607fc53988af0cde22423d2c91b125e19bc48342059bd61a7c69782048d3f230c4d6845314261a7c22987a5115d26b64d689c700f6296c50949c7938e07fe4628deb03fd271e6f5807b14e622bc1d2886b18cd26b6499892f0f4a21d21f1c3a307c524b628a8bfa9187279444e89e90f4b12ac28a81910541081644e891113d207fe137859f1559078616089ac833b01ec234819d111231fc0f081ff1186283c1d2820503b317c40ec42059c02271c49641ff833a31fc10281e1833a33ba0ecc5610bd506760ec819d187201ec5b189e31186283c5208453071a25bc5d282bf03fe07843d24b6393d601ec50a83a508a60e341df86750d3a25dc28f86f0833b098c130807b1a22004603d85ed0b6210c42e9846916c638841c684a50a6a11ec670839101fa340406f8599076a384c0088e23033a18fa688c16b1a0704ac34a4d018b3633f61fa82af09ca33a2102ca150cde26d20ecccfd03b231fc68082051489340622f89b4840b) (q (ReplayFast.packedGroup 6 0x2462246c55309191e9e3d388c29b8712c46e1412f82a6033c097811e9cbf08640d446d9854a1b6268fc45b0582104c68f439f88420e7c64042098412171272ec5b1085a174a65bcba300f532ae0778cb686bb0d74673439799560e5a72dc5a7082638fe22c8c748af715442bd4cd5895e372466a84f49c6f067c0c64dc7819a03fa6a4cd490b8133d62578d1a9897117c67a47bb8b421eea53fc46914fd2c2613985530c8926de1388644928738441cc48ad947e291c2b28a448f6f0df41ce41eb84e601c42318c4b03d51c664e0841b0f951bde37b871912861edc20689b6804f009c4568b0896a30fd406687a49387084c0d4821904d1130628789c282a3084c134826d0432054414142a9899214d20eec34903ba13020abc3af07a600dc172801d05520a941f783f502ae36c407e4b3b8d721a6c4dc4aa9880e0e5a28bc97712ba101c4a945158a2e14544bb44eb867a0e520f1c4eb1b8d01be1698c9c805309cc138886c804f01bc4568b3b03c62d42011c023004e00a455443078c620c1a70cc00b0036039a65dc0911975366600d801f12f6317c1734d6d81be03641914d67806e1b8a659c6450b1612f24a0c2c112812d260688b4888f711ec61ac37907e1305669e8c34975b15542a58a2e944f34345b8451b80663052288c0cf028e047a27ec63106150dbe6cc86d283ff0dbc27e81ff0a36144451341ff89fa28c425d84fd03fd2a465488bad152a06b45be4bad836e06ac5494a9196ea2a440d88b72959334342674aa5954a2fb45e781ad16092a965528ac903762eb25f4c5ad0a3a10046b64b1d858208da58ac58b18a10a260af82890ca2118c2f146238b0e160c3dd400f963a28140078a090b4a282c2d488e50b4e27b42d187cf04be246c28e8b15108a057c1388be904b2188c2e286d50ca20a341178a128c47169450585a713da168c3114be997d238bc13b8cb30c47108c20d895913920c043114be98ea61d4407480f9196e0fec20d89c9075e34cc0728be8996f1714086861f0da52c562c380e31392106c24b82c1057e265c1c68958928b14740c88557044e12fc15086a10ca218e465a810b0389003e2d28a0b0b5223942d389ed0b46003c0cb87cf128a14042958a1312b2108c02885c50da218dc58a81c2928b12bc3e784f517ae0c0445789590a4e108c0288a130452171465b81c2801f169450584af0b4e27b42d184ff128a0bb4180850112b2359c15b87cf0846014400785c49acf284c4ac85a911ca169c4f685bd1bbe359c2a2825f0d0a246a6b3c4171ace0ebc4e44d6787f6105c69989c896430c046e44b1d963a148c5094b1d942616a447285630b0a28442a387cf04be246c117857d0d6e1ae435586cd0a7e17140e3841b1392038c5f54b1584be08bc48d47bb88c2359a0edce370f75075e0ed8b21162a075c58e4da988e627f260cc55f07312fc6139855900e2118c60c4bb18a8e38625b8c55d09a12dbe71f846108ba274a547c5e70bca0da4376c0b900fd0f865478b71035a2dba0efc0cf1b51076e0ed8bf103be2eea0edc1e303b62ec21b7c36f0dda0f844b9461b8732186c1ce855f19fd396612f8612806300c40be4e57868236b272ac0c5191e339c2af823a8c370e64233839c81ef03dc30d829e9acb0cd437044e99aca3642271c4e909c52f26295855d1bbd267620d8421139513864ce8ca109c10f9e0de81b717910f961f383e50b35138625484e0915b22b40ef81d7161522b658381db16791e063c088ac9ca716e41f94e5184da0544134405d80ba0502552c1af036a2ad2551caa316e606d45484aa3837606bc5494141828239445528aa3028239445528aa69ca305040dc81bb035e2ae2551c1b31545393e1d78d449c9b0e8c20083be9a9b156c6a64e4b8b3a057c092c6db0c4e0492723c3490de9353623582db00d9255616a862e88930d242a5895508912e8e2af8c569597154c6a64aa5836a06f40dd8ba294db022c1cd4a6b8ae213e2354ca6b0d52299c0eb8a6c8d53076c0ef8aa68c470ebc21483f4822f1aa4311811694d729ac55281e31595317e2ad8c5e8997156c2654e2d895e38b26c1c5d50a96118c3344b339b062cca720c51b0b4e356e6ad8d549c7f20c422c884e9c7b117422c882a9b77211422e8a04816f15746dd408183ee02dc0404e3b8baa151c6c64e3984e6117433447298a9e1ca253fc17109490d8605c836119f527362a48a7e8f77273421087ba9c6f104c20d87d29c6b104c20d87d4941f283c3ec4e33860a0fc2717c5b704b926e62d589b89a9712b42b2850b1a9538b610984fe9c5706446f44d1f9a3e1cba6f9c1cf04d91b7e00586de9b9b08e45ebc55d1bcd2eae2ae84cc966b11ac16d83d28e6f1cdc0104ab382a637ca0a0c1411b9a2aca0a0c141036206b45dd4141975606dc5eb4137827e04dc0a08b34808300ec01e8041150138a60dc81ab158d3896234811e9b7311b46dc4e2386aa077c4454e2183da08e270fc4650852387601b83d29aff0ea46bf4e178b52361a64ec55b09a518be1d7862e842f01ac10b8c9c9c2b0de41864e13857a08da708c0c30949383e2d084610cd128a65148e0d8a2614742918a26945328ec518850f145128ee28485191475147e28f8a309c1706c45a54e099c12042c0828b569c13382c53d4d899c12042c6c44e0b820e2b72704caaf020e) (ReplayFast.packedGroup 6 0xb441cd4183813e027404683370dde35f411d8cf7073504fe37f873d027e088c390413f80261d5c22c876b084204fc0ad836f187904fe0098223027e10fc1fd87570092011c37f822d063e1dac390873d03060a2c2b18bc50ec6066419e8049008e01140218ac7169e04145cb41838a02060c484428b987a1b4435186cb08b219c40248045051626e43b185b5183a0fe2145c58f077d08b60098757044604fc1fd84710ed608b43904287852617aa116c5a91c7e1cf209fc6ff00261d5c09f8421082a1ce209fc13f01521c82111c25f0001004e000825f00261c82100c41b1ce105ee3248ba717a606dc56040758092011c021803f17a22b640d58aaa80271bfc009847100ea0fec21784350ed616a461e86c90cf61d241f1873c80eb05ec03a8c730ed501d6100817b00ea004c00085f1013e026c23285eb0a8a088c31784868447011402182b706720b541118c27145239f40858107150d088e02380430e8e1d143a185a90a4634ac672872884031264009417b802602a424c813f808e01140218a911c1237746c440a9800201140218295051e30c46e88a8304922b9203ac001008e011402180ef015200042f8809d011a103c201873908ca17ac03a828f047603de0f6826880eb03bc023804500ea08047404075808e01140218072802700042f88049008a010c0098a7f04a203dc3a380ef064a11942528295026201d454283d7150101d6023804500ea3a041eb81b1169904c60228043165e2a0a07bc2510002011c02280430e92103c07780a9950637445a5401387f610bc21a8013187a1b2c05487450e6a148c1c6860111861cc43888c4b0aba1d0a054c0ef01520cf40248047008a010c5a78a5b035a2d0a054c09d011a011c02185010a46144c28e875f0eb62f5c11d8140802710bc04e808d008e011402187670e8e03bc00985010a1e14643b0875d17ae08ec38a8229168a06d453d4013808e01140548013067a2d3a054c04500860cf45434013835a011473b4005874621aa000ce7b000217443b58e7b000217440548b1104ee0fec28087250b8a1b54328800505161c941178768800b1c9473d80010ba202a458882770a020fec2e286d50ca22e9437f81650eae0014348842f086a1c4c388870f045e169c1d182870bc22fea002ce7b00021c9437f815f067a0274046823f015239ec00085d10026001429d8707095e038c69882e316e102a63b187690e4a08bc73d80010ba214043b58d490ec90006000804301522abc6ee82a315b902a605481b105463a0a054c0010dfe02740238c31175202a46ee8bd480031bfc04e8e850152000474181b1036e30a2000c09d1d0a02a4023804500860004039ca7b007329e40d58a7680030274742809b015202340ba8131025604840bd86ff0e4a011c021803900022ae45458a69185208b41118061027e01cc3028609093239e2000c09d1d0a026c054808d02ea04ac024804306e606ac56c8a8d07b6000412282490b122b52000c0c7027e010c0248ad9000203dc592864886e70274742809b015202340ba812b02f62e5473d87250092010c5558aa715120f6c117822d0446018409f80c709ba0994122861906e6126455844dd80860124555852d0ebe15bc26e8ab49d0b0a8c37f8047008a010c705ca911c12042c0838d89035629e20bdc6ff0e4a027404d808d008e010c3ab817b02ca323c5484b2f808e01147058b56952b2a54597810917093a0e37f80471d0204245dc81ad17a93a060238045167a39fe0d68b449cfb011c0218aa395462dec550caa1035a2e0273dc04700860274046823f0281387e2b28e1e8a17142c6a44e798092011c0218ac506e62afa73bc33d168539ae29983429bbb011c02181b703562b0a6a4c5a50a8e15946a44d198bae3462698c07d0abe07e21efc3df16ad347e2aa8d1e98e7106c39e4afd808e010c57e4b11808e0114717826494cb06dc561468b8a5e0b5421c85d30bca179c69841bf8a1206fa2bec4c10d1615f24b9c5950b2e10e4639496188c2393228fcddd14c911e628f851d08f2149c4b0451f9622147c4b94b118a3211e2032c55b1bcd017e02f8065162132fe65f88c89803378c39b4ba1844e08bc4634b198b3e16844ec48e38b4e238a031c06300be019458c47378c221cda1ecc3db07b230025cbcba1172e13745c04d4b991e02947394d058b4a352a581c42308161f1a52dca5b160532be0848b7e922b100448a4c1f8b3a32ba60bc52b09452ec6239895295cf2b9c6828bb097eb307c5fa853d182d318e7358c62961f01c45874e7593d610545124e73818a0e72738c45f0582304c58e412584e20492709c07d0abe2f02447c88f1342156445d488f8aae155444745078a0e12a47094e6f860e13fa59acb350b32346a4e6c59f139926de2a789b69cdb104c0c249e193c2152c4c04e6b8702378a734c3af1a6538467088175094913862d284e09ccf291c11789349ccb08fc0f84e6392fe151c4c04e6183e2357c0a04e498a9226ba3eac7d50f3e058c3bb48e38b52238a714c5a713d9387e2a98e48989715546254d7f84c635ba6a8c4551afd33960db8e28829b05346724011897600420cec4bb03391ede06287b694ff17c453f400f8912003a288c12b0a212ade1d78e1e803300646a849198b422ada435c54910d5091e2ac8918807b00f412348c38aa6))) (q (ReplayFast.packedGroup 6 0x340734a5b8b6a0c042158a27875e2d42506c3b50f492786474841311bd27764ee883308be20a24eec46108c62612410c46108be20824e8c27104de1ff24e5c0a103a609f413449bb8b6a2c823a1ce3d0e86272a4c9c2dd09b923862d385a911c1263e43e8273103521062af8c32904b263c41284551081263e2318457132520fe41f84551041219e22b898e8fff219c13987fe937326e44b6854d10f926e62a3855310f52696230845f1049266616684ca841b357c106497d9356039a4b3c51313b921e6731855113c1184601086190c211b3e28986cf146e152c4d347d18ab61f42435c55d19fd1b3e2a385511349128e2ea8a38893f175452140659c6a274421087be802715642808065094621ac009849f05aa10d437483b10d9e0e4c64640138ab20194251886b095e2c7c28080e50ebe067c009887890d711942ac8955075e38c424f44a3925a01942ac85b71c6221ac25185011c861af4632486b8a0221aa4a9c5230a4e25d2251c5b70a020c042518dc90716332244ac3e90949004e25785b71b9213dc17f80128803100420d8894929b390c19b8de70bd2179472184a5065e335249cc55d03f124de58f8501099e1eee25887ba80cb0194496420d834a08340f9492d8a46144c51e40c1818208ea484c20d19d922de04880a50735127e29385bd093e144c4b348958a461f1a009c5b7192208740098e2e90f312bc2db8b1f0a02390c16f82cf1bee1d7a435c4af0b6e1334721855b14190196280855910d612bc0328df1073634e4251832f099d21ae1bc837d094506860d0857080cb14040328394907b31fc3a64817819e09aa40ac50117ad202621583f302b2120a3e9c5b91a211dd63ba815f02c61f4a3e8cb1f0a02134c16683f88f7712cc3a6476b8962318a3b4c45f1b19189631281288ecf1f4420987b8890b0b1c242476588c625f23b1c6e106291d8642988bd00e2268a3aec4b70eb91d7e1b98d3a8033003400c40d381a609aa3aec4b50e9b03943a6462384e2188a172cab708520b94734475b8846254a38cc7190802103c3e147578eae27c421087ca8eaf101c5fe475186f20c1a18fc451063d156628e8744800303e40004211842213e20f5c55903d51d3606e80208af303a471741398af204e23a4c5d5145d1d1e65e82ff0ae11d162918a328e8738f423088468d7f1afc6a24733876a1a42398c0cf01cd1c4e57f8c3907ce32c460347118e261c4440b472d9272118c40c46a3884205843524591893209a228ac41b17f5093e4ba85150e621b2c34c89650a9e23542d4824f04ee09a44b88de91b5a14ec1098ce51a55093e4b288d512ea145439887330d4625ac3d680e50d9219042a785a90e5a314425385911c9e093c4a9472d8f5a145446a872d01ba36b4191853b1c9e254c6ea80ef049a06b454346a38da21a8c26089708e671454399473d885239a239cc07d08de04d239bc5f318ad1cd62f88ca28e671ccc4dd894a8e6725644a587310d9619c40c2451592ca14544ba47318b8216a446a472f96ba2b940828b8a8e532b3412e4725971a1872390c19118d51c7e22e8c1e863f101c18f471d81de234a013c02702121aa238dc3af0d211c562f481f88e27115c23189368e1f0f1c06e870e8e23115440a470f8646166a0bac1490205024e04980a302e91c260848105170a06dc5bb4707925a21e2382ce0917091a862cc8e6e8c73169c60f41bf8322187411386a10c7206fa000c00118011bfe00087368a3f000428f46fb80022b22377c001144d1b9e0008d988d7f00045a4432380020c8a348c00118b119ee0008d6c8c7f000460a461980023432302c0011011180e0008db8842f000410b4589800234922b7c00118cd13760008af489330004373448580022f0a23fc0010c7d10fe0008998864f000419343f98002317a164c00105910f8e0008da2877f00046684019800200621d9c0011a8505be000816e8753000430140a78002029a1cbc00118850086000802086e700041d9436f800230fa192c27102be0a32144c27105110c7e239839685e7318400842e384aa358a158cc250b0e363211bc45f0582347c2c28587107a08da153cc4b0e5d08b620d822c8547106c3dd428b8abe22da128c01b129908b66258a98824b057c09242238baa25c2102c5390999060e4a481e112c504fe16088fc82631afc2bd40ff839e11bc03e80ff054e0ac467b40ff8002034401040d58bae314a054c147025605d204fc253042502761658c8481370004556408d81821cca03ac19f0409004e06a80fe8003000413180128093117444a4047881e32aa022c58d0ae5010e2ad8cde80272e5437f80450092004c3ab822315521b4c349840707aa010c03a8047087e1c7407780a90261011e227875708da011c384407595521b4c34986c90cf6101c23983a9190231dc72d870508da1c6a022c04907aa088c02180130eae027c04d80450df61c7c20480ef0e9a11fc2398b69079a10fa024c76b0446010c00987570dfe1d2439085a90cb61b2c338804908e20944215873d1cda1d42024c421089e31d2023c1610921010e024833d011a004c04d813f01c605dc0248183013e02740238045008612141cd8e5505e601d45488afd1bda2a146c08b4c830710ac4aa8c270a65012609f8013008e010c0a080010092060c6734049813e023402480430686) (q (ReplayFast.packedGroup 6 0x19863eb840d13dd05b6221825f1b5a05b433085250d2f0ca457f4661888605b4330853b095e346c1ca4661915a092c29c8525185d13662ad8c3282db28843f5885d13f623dc0b080ef00a231ec0ba8a9c822313644ba41039482288a002c3ff0222098c220800512a220744a487ab1b4a19e4310825f0206234c077810f1c322d040d681b7169632c45ab40058222098c22086f104be00143f789eb020627fc33080ef0d2d040e2f881031ac6028404780a302da0a6430d823a8d2f36b463d466180861982002c4410a4a14ec3e08dd5000919862928660800b14940028b6b0d2e03bc3bc469790021a5c47646619002198446b477990721a5c4f940058ef21f243ee846100091f0622087c1137e243c46e46f184c61fac42e89fb13ce369433c862104be23dc07789ba8cc30144330469788c20afc60986f082231bdc12f8263109e044454388310fde1a5c430484f8dee254440e894912b61eac4698161181e3692418c7d7109e239c4de8da482232dbc41887c113a605843e089d3137e044446e4a878f9227bc34b883894bb28940b0886091cf1f5c07788e6948336a45094a1785aa28362958e42940f24bc1318a4493af37546d68a868cc3118433049cf92de1494520470f81ca1c3a32ec65d15791a5e0b080511b2e1a5c08949bd8cf218844ddc051021d247e59d857a9143140c2548e708cc30aec19686610789225e22a84631089222e4198457139122163c7840f114d1fd64fa840f0fbd1fce3f9846308aa1fd23f9c7f308ae22123ccc7990842106c485484b91be1184401458d9116225c4508c7110f511662c6845908c2212a433c5c10d961b3434c8866897b1a6433884bd0b1e0f0a337c4131b2d04fe15e813e8407130448f41819a4219bc5a382030301269e0e7899f84da39446ff49998ab6377c64e498985922dc24c0c38d0e551e663ca84130f3125ce16a883c92cf106c488486d82c221b24b0c4af1c9d254e0af880e929b34c4046828a928316f413240ed81da06dc087492d8a8e1a1248ec45d153521960db832490c7218c0c28864923300cc3984915913a387c4ef44dd9b26157426e490f81de23f66ea8b6a89bb037c26e48f186e6073c6e2484d9a3635343dd480f901e0594426483d81ba039437747739b261574671883c8e4f1dcc5ec872712391dae257876a849f16f41274237882608da179c46f05e520de2c188368dcf005c37348eb8a8e34121fcc06107f1236e29589ba80eb12dc03a48a38a5e25ca0a6c0c302990186258899880bf018402f48998b3a2c62302c4990c09219e2cf8cb290ab09c472548478aaa25020eec54b03b920de2ec8b148dcf002c373444988aa1122405c40b1c811bbe6c986ee8a830a2c2a0890e8ee7202c3b98165108d105e41b841b082e1e4a41bc795084623f2417c161008d20b64168e4d106d204e4e8881304e621d2350c5970d412056429827112510ba635e803705d11ffe07288da8ff3166c35e83cb178d1f8628986e88f8f1c44211840b0f951dde1d78ab701ba1a423b4c04713f916364e7845d1059148e06b8694864f2c7c19342a3808a0a8c2c184518b1a17544e285150fd10c0e6dd845108ae214200ec01d06062832151cd090b0e16a43c888df0546200a289c2c70e9910061e9821b87621d32022c953008a156410d84010aba140426982b705aa148c47889670fc216a420d86228803156440a821b925a148c00989530ab20114280821b01c61c3455489151c860adc31189e88437148c00989530ab2011428087ff04362aa42898401187a1b2c33887690ff225844514769808a09cc42f46cf82e211a406781348c47178452e457f84de15fa289c82f04e6226224fc12d03e1072660e859a80df16743118d12808b148c02280e300de275c4758aad039226f422c865b0a3a2be41d28a0683932ab420d8953071a219c2ea88eb0b5215b43b4899e80df011403781c90a022f5c03d41c9802616f40e4826486df26cc22f89e8839314044a9806f03922aa448a41c9808a05c4280801312a601bc24f86cf0e1a37c4721894d056e16d463e8d8d0d9619c44f483c108be0e8c4c4406f92ce07242ea88f10fc216a420d89530a021b3c6c6845f00de144a156c01f055a0dba289c513134d0116563804512a6086e16a89368393144c51b4045958e1b3c4a980130e1a01143bb882f10b2215420d85d51be226046c6404580261c3456386cf043607244b384610836344c0228c7c83932b1c3678953002614046f887c7039224523e3c98100261c3450b421b958e1b3c4a980130a021f943df87e10baa118448c87c7039326ec0e4821b1c32068a367c9530a022b2403786ce959337c45eb888c808b0114365499f8a3a267a563c51d14652ac62da830116a12ab628e87da93af14744eb4a17893e36324dec51d142d219e28e8a2c90ab148c42a483f907e118c43349a5839e06323f0c5130fc1245648a89bd08361f1a411c9a5105a117c41149a588c2118c4bf4981934a2602554c1c9199a26ea42ac51310a923c600988f091d7004c28e88ea91e3144c47849819302118c4174a9984d239441414a85830a39344f6482184d609a408c8db3014d045e0638116823b0474135476590421d92470c5a511c12a064ed841b0fbd20ae4ef841b0fc51d963b2882a933b286421087de8ecf26743b34a69803a) (ReplayFast.packedGroup 6 0x5040f687dc804705b400f800b04c6097c002853b0a722f24426808700ba008c1a7803d030e13c40f187dd009a0c3421186a919110136589804d15d22b3c0eb8af714e2388c557404d97f201440db868d0f1100f61318ddf0bd2001401183d302da007c29d884d0a7213140c686e10b2e13fc40682170729008e131853b00ba0014426816d001614e45e480871bbe179426a84c50a02007c12f801b020205fc1fd84431ac2168c27784ed0b7e063436886630fba12241fd8285094212541a7829904ce017c026832d06560a6c039802315162b1408b8ac0804719241b68023151a045c56f4023815a06ac0fe8a671512008c01e404d9522010401f804d009e014418b878f0f960f8417882ef026e059c316862b0bf21824063822116a5084659b829516b505b600280e50a86001458f80dd02da08cc283825f00420b2c1b0839507a2084467f87b58282084c6f74543800a0f3c0b64507800a05b458f86f0869b011402e4233963e098c378853a82db2c7c131825f000a0374080834d06b6150c1a68263000a2c7c06e835b08f2097c11981a70436141c64280e50a4a0fec22185450abe017447085bf0d961a640a0821f1bfa17f40b68a37118218745164507869a098c0028b1f01ba0d6c23c825f0466086c3da83fb0886119467f85450fa2087c02e88e10b7e17f43658699147a26cc2838a328fa3069c0a0435b81ca1bea119c005163e086c1a6825f04c608cc64284430be21f240028b1f04be098c06e8101069a390c2a1823308f2086c07283230b36168c64283fb00ba16fc36886630a4a15143a6821f06b617f415a82ed06561ef602887ec8a8711e432f824f11a625440778b4313ae06dc0d68b5b19622d3a119c34d163e097c3de8cb10fba08cc11a85428f6b00141e985e90f691ef60028b1f04361ef23e4c4a10f811ef61a68263000a097c3da85e50bd20f4c3de87c186ce05023dec4a108851ed600285250ef334cc1ca452584c6001422183cd19fd0d361318539000a2c7c29d8ddf098a03941b980dd0a4a1d3415a884d06990176142805d140d1d0e12789768a2f32141ca4405880a145a389cc851a9a0dca378c2cf0e9910165b084048d2f11ac1b4465f849e1eaa2a1c399101a150c1be84f88b5b11e438942e389de0b9a069c2e301a51636048865e88b32e6c57f810516d50d9e6588d4105310b9e1738dd3155e06c45dc42e797aa29945d442a3806e25f2006c03714d20b9a002cdad000a0d9c3de826304be38642d68713000a098c2d6825f050a14ec503800d08b2010c44688230f7a171436586710b1a20b413982a288b31ef42e286cb0ce214ec22c8696801b098c29d8539095e2dc400682630a7614e42578b71000a0a1450385ad0f7a1714365867108b3116415b83c513c91986139885a8b5b01144e744e3844620644b6894f10f626e4468896f04e616b4656436784c61102002cdad000900d670a8314801b010c68b4005800a01142de84410f4e00341b38e1904be138c01a877889c7390c0d38c3886cf0d9c27182e106be337a271c0050b7a11043d3800d04be138c1274367800a16f43d380450882003412f824f11c60d9c271c31514d21b821b3c5bf0d9619c415b8d5b0e8637541e288ab16d500360028de10b7a11043d38367008614e42578e191a2e2f246bd80cf01ce003401984e302e636f467881d289c716f46ef85e90be214e425287dd0dc20d3c32782990b36138c13384ef03ae2c4c330888086cf00146f085bd0a720d9c70c86f10ef335ec01b87308de300142de8de10d2f26641ca4367895e2dc401ac55d06ce0a1c6738939006a1cc41354367806e039c0678c6f04d60d9c14789388cc32fe40d88bdb062e2f7a0bbc091014205da29ec3951b3a0fe2183c60108fe15820b6c5bb04960c1c300856106b605b45fa83170f81149627683078c6231a4183421592b22ec44ae41d7959e2c0429e8af682db2bec569853d16090176002826302da01741fd8dad03ae1f2469983b1042a13ce37083dd83f60f7210ac3fb08ca039469983b10b32165c6d6825f0a7214ec5e4899904821b843ee880d061a085435482171c590c361fd832106362fe40db8bbe83af097c6ea84651b5a027c1b080dd03ae11e43e885250ee61de20ebc3fb0422050410981f103ae08563c6840d114908462f8829517ca0dec252409f88ca198429d405d800a098c0b685f104be36b43788697163e0174624880d0a36084404f8379060e16242798140813f11942f88c490a3617ac18a84a1013e0a3c07b409f83e20a6404f8215193e13e2108c30d1cc20df430987d680bb1a5c3788b1f01ba119407286fb04be17c46d685eb0ac20e441c4830d04221b8418383b109e60f4c02e828f0f6908462f883150942126414c8909042208ea186c5f1061a0c5425088310c261faa418c05d1cbe0a6234bc6f11b5a097c1b080dd02021a5c16d87730fba1de41e7852510032bfc1f38c068d2f36b423c83cf0d2d1fae67c87d7915a2a92378cdad04be14ec37880dd107a266408080850ef21f743eb42178be2085c1be848709491f5e04287d68fbb031467947d7936a1fbc43089ff11f6232c077822900e22c2a3e4c93708f11f066158c210a7a2fda3bcc7eb10ba27ec46388f71362014403880ef14c51bc62328661899233fa0b6c16d080b198420f84050f91))))) (q (q (q (ReplayFast.packedGroup 6 0x140412f8d29026a09ec1338c9f031a018c0cb84f1004e0fec00188d512ee22043d688c30b52251c2e1895680070104446803d0f1e000c2e288ca8007014436586d10d9219c431b86630c82218c0e0832b065a0934075802b0006065201ecdeb0d52014419488a90f5e1efc1b7870d0576188c1584027809a009c01e404d809a054c18686a8807b2c4c440403b804a031c4068263004a00ec07184450a761cd458f827b060e17c40128171004a097c3e081cf093e09b201dc005004a038c58f8263072a05c423485f10e6a12940ac837b0a7600ec04383e9073202e436780df0d220abc674403b804a05c4131825f08f2197c12789631292325c0f080ac804b00f407b803b0049010e1258aa480770d7c1ae402581ee04dc01e829704c600140128061008613642658445095e1dac674833b15c1009607b8137007a0a5c14a8263044231242af8479186611142088c1b17362bfc057803b004a0a545cd828f181a04ec11a81d506a6186c10887b706d62c9c03b8c2e844300f458f8217818a380c039421186ca0d8c67341fd879e345a07bc03d03fa0a3c108839501ee1802108c7dd007908160888aa483fb00f4147825f000a03146a9826904d6082c33283a907e107ee139807116c504de0fd8b1f04c600140fe8e19040a010c2228136840b0014131803d03f607f468b853917921f720fec9610a7107ee131853a83c713941f241738b6a31b45a84087862a07ec18c83dc80f312bc35f405f8f2206643f1403d810e017c021805f007a021c12f800500f210a470c8d171c861f4203cc08704be00140b98005010e017c01e85f1163e0a6464a876b099e345c1d7877700f1009e4bb877f004e1eb201ec08700be00f470c82630a72345c5e48022807b001401e873c80bf021c13185f103c6097c0fe8e19040a0a4402f42058a7617c43e041fd99be00141af873c83c7001404381e308523864131853b0be2097c3e441e384c6021c2f8825f000a078c70c81fd02e705cc319837f186a0e620fec53b0f81078e131853b010e2c7c12f800501ba2adc39e871b03af1b7c3e841538efe226c20c878c810f2c7c1318005072a021c42684451c3204de2ad8999059a0b7401080cd0ed6297c102408784c614ec23c8087088a1044400408784c62c7c12f800501ba039438d808719822b4424080fd18ba0fc2043c005010e03740728b1f0e36098c29d839504be050410981a9034e3374052801f06a22a3a043c263026e1114208825f1c32021c17341378cba001413182990a760ebc07280dd163e1a4403cc079028104161e985e909a102b65c98aed020a2d9203cc2191c0900166d68263000a02b4131800500f204dc0a98b1f03ae156c4c941d7800a038c3d38079026e1b9c12f85ac82a700141ca8a7f06f6054a09bc00500f214ec2648877026e11bc67381879a6201ea09bc0050a7601e42648877072901e603c8137000a2c7c0b6c4cf02cf12cc258809a826f01e4002813714fe0dec0218153901a121c53f4137872a01e42ad8dde80f3001407181370be20ff429d85e50bce01e418a825f0e8501e61ca82ab06f20da403c839c826f001407187a7026e11bc62b816702e2361453f837b06ca0e4429d8479026a054c4008ccf1871059e09b8cb7000904de00280e30f4e0e5453f837b073214ec23c80c51001045e236846f05c1031e07182e0815b038c22040059b5a0012043c36702ee068a02fc29900bb144413540239af6272c6ff4005822e02b4011800504be05b400d810104c60f3c02e84790cbe093c469895101de2d0c4eb88fd036e042c108405d879e0f2c00d8101001631fc16d84b3010e166c2d1813700ba01144bb405d80ba235402f87ab103a254449e887f01de2c3a02fc2230b3a170436586cd018e1c1c3e3805e826f04dc02287ab103a254449e887f00e21c7458641378fba200208bc0ad04c6001429d85390992131c1e583d1079e00f4202859b19ce0b8a056c02302da02b412f801b0202002c58f82630df611e432f824f11a6258c4a880ef168606444d3887e815b00140b6801f04c614ec29c884d096613442f480ad07a6165c09b84051aca203406b8117030e09b209bc16d04c614ec25984d10bd2001405683d30b2e007c426834f04be008c29c8bc900ba26e400582410a02359440683950fba045c0c381e30d1a2c4c0eb887f10fa06dc2fe4117831a085c27f40ad82da098c29d84b30a7200146b08bc90046168c42685010159031e49d881b131e360a056c3fb044625dc2ce85bf0d9a2204388897500bf2c2440f405d8e5a138a011c00502da098c01183d1079e017c02e86df08f20d7c66f8ce7080a200202ec02300be00140b683cf079631fc16d84b30fba223402e834d0b36168c4008b03084634ac1148c88813f0f9c57f405f800a008c131853b05b60e5401ec263013d008e0b6801f0036002c58f826300461bec23c803d09e61d8a01ec02304c605b458f825f088614942f8803d0abe017c2508391071220c4039c23b0142181202fc01f0dc20e441c4805f030e164202fc4b709f233140c6403d8046098c29284430be2097c01e84a11062013e14780f70fb900f6011826302da002c58f801b0df611e400285250a8a0fec25b8d610b4600f40cb81870a3615840f8805d043e16fc2fe86d10c6e1ef40e1403d82da008c25b8525031a) (q (ReplayFast.packedGroup 6 0xc12f8973069a0b641698081038e27742088e1b0b7e1b2c33883c5047501d62de82b700b6011401b8941032e29a4073873100ea034413684af098e071c6af81c905a636b40c383fb0fa61e9a0c3c5c50d9619c40c382210789061e12581871549072625784a713ba10442e286cb0ce21aac1e2818710f214fc4f241979b260d7437883cb1b2101d601b873104ae0a8a02dc05b01c616f40228b1f02ce01d426784d10ab6065c295800304ca26b400185c50da217fc365867104fa1cac0e4427d922227a461d889c832f016c58f816700ea01ec2de8419032e01e41cb8393071609ec3028734832f011402d80e3163e059c2de807509a215142ad819704ca096c58f816701be038c38c84630dfd065e0cb825f1c3616fc365867104760614509825f1c3616fc3658671030a22a4457423b84fa277a0cbc5bd04ca171436885ff085e171436885ff0d9619c40e4845f032e26ca0e4c1c90b722a120cbc3fd112101d602d8b1f02ce038c11d8197078216dc35e809b135a14ac03a419780b608ec58f816701b20dac29582c9078201d603a819f032e1d1a1b5c5bd00b608ec15b80e3008a000c13285b71c62171435e83a10da61b5424b861f0ca20fa211dc5bd00b62c7c0b380d901c60dac1e0825f04b608ec1648463831a071c208c411083620ac3f488eb0fd9104641589e511d627a21e0c05b01b22c7c4a0800300f20b2403d839707260e2c0e8859086d70adc02d8b1f02ce16f4022836b0822097c2e286cb0ce2118c1e281850782117c1d083a31b5e261a231c05b008a171436885ff01c610be4f28911122a27a2208c5bd00b62c7c0b3836b056e038c0228e1b128202e42df80030d9619c403d88770992104439583c48823092c0c38c2f16da10bc46f87c301de27021f4c94b0e821f0c1f480510136043c13b819f0af1101e2958aa887fb241c4d48e1f135d016e02d82ee847736b411d425b9abe1ad2037c41b00dd08ee11c85390281016e11d884d04be2c7c06e80e50c3236c412d84d10bca17a411c83fd0b6e1d7c50b819f1ac2016c20843fd8476097c0728b1f01ba18646d8884d111a204c02288b90b821b442ff8deb07fa307a12dc0e5163e037430c884d0b7a08ec12f82d5079630443fc8d3b04b6101c221c2390281106629c84ce882300145b082e6880f0b5429c4405920e057c3d9423b84760bba13ec8df13d20ca44f2423b963e16f413280dd01ca000c30c82d5142e0d6c26885e50bd225542dd8d610576267c0e88213047609f414783970eae395c173423b847609aa1fec8250fe608a42c043e9913a2e9448843e791be08b43c843a9854e16fc62783a887c3187444843a993be0ea44ed43dd80e22c1a1d4c61d113906d60da8bd482fb023c2fd4095812a022c04b80991b6e05f40a0439d89ca378a1c4cdaf07d22f12033c06b00ce022c04b8e64862f0c5c6d6436b8ab60dac2664295852a2eba1bfc8b7191d0dbe3e683490f610db601f8615157d08ee6ff8511011e08ea1b1cba112622e841b1436b92be14e21b4cd7b0536035a0edc1db0e421e021b3c42115350d961d28bfa82ef326c0bb4363845221ca1aec9730a721dca1a8c35110861154413435188c6115c4ca434d8a562f5a196c59d0d750cae0c880c68653385c65084c0861b0c440014295852a10842038782852b1e14207889e8433184c0d48219061905de14a8177063306a40a04317872605f218ac199162d0c360bb8298847708ec14c413182621a92183c0e50e350bf62378e1285e3073421f418385660da20a9c15303050bbe70c82aa85c70bf41cd400585ba2bc4002413d8d7a04f216ec94301463842166c03301cd0b2e2538d0e857f12e453742bb81ba039401086bd08010ac64b387a280c3059403042af8b0a031a110c88b08c208820bfc5a9054d01860af87f6808301040304137826e05fc43942ab9af60a6c6ff417f826e05fa14dc0a103a6394214bc2c115e62c72148c7b30f8608dc3ec42338b821b2c1198c1e82ab199434a815504d508ce68e854f119104be559812f0d290426084810b020e29f2084ca9702122cc2110c453108908761e7800c842f1b8404340ad815a1fba108c9ff0fde03bc47d404f809e231c2a788ba83c3039407b40418082153c3c341c18c6231a44434197814a08746114195814a2eda0acc655144504d609a81591461061e4f48a4b13c9018e0318a1a82ff09c43fd41598a9e15544d84081810207ca0a9c15313b20aec15f89a082a70af415f89828277167c2d087b8826f09cc1378810826b15442a789a081ef0dcc3f040c78b3e2f8a05cc6650d8e09aa057ccb91411027e73a87ee80f3046403bc27d04d5018e505847313ed0186020878a809f154c2ab8a30809b289450a847313fd01062a985570fb5000e6d68002807b18c41fa403b8ffe1cf2012c2731239000e58f8003007617c46248217163e0094001803b0e6a0e441c48498807700ec001802501560a5c0c3403b8006009401d82971746380c739403b84c6009423c853b01c611142088c070a7611e404f4003804a000c1ca804f10ed009e25280c5000b0dec1cc4003804a097c01d8003072a038c39a887712f6350426481408007009401d80e309762c7c131800501b2037c37d86190dde134429c85e900f21ccc1a78395004a1cd464a827702e205fc06f82630a72) (ReplayFast.packedGroup 6 0x1bc0948025163e241c41489af0f6610144d98dd9045e193428586cd135231043bb898a80df04a40128e491052241c4c289af0f66175403741ad8ca20222094c1ef1a6e00940e481db03de1554009859d035a141458f80dd040237ac4cf8c1f0bc62a6c0e385a50c521d5c094830706aa1bd451c420190a2216c3bd85d506cd07be0e481db112e155400981ad056e1cf46f58beb183e071c2d38e291c8e27e20edc1c9002600944ee85550b3a06b41608833122227143e182890a1a21520e4c025128106b62ce88670b0a160c6b8419385b61c4a0bbc5291791057625b8e36813b0ec404e414591461a2a091c3af101103c6230851481db0a143ba40cb88be211a04ac007012902ce0c8807280cb08a40f540478aaa3922012c05b0ab2076c02380e312f2097c012805b163e037c14580d90ada071c0e7802105420a4403288d9136626144d78be90652262c39989a880cb019439f89d513d2237c4f284210b5207ba023c19301ba076c12f8b1f016623644cd89b30f6620a44d781610652011c4d48307131502ce0ed825f0006064c15385c10da61a4c059880311d21a8c3c840b3804a064c0ed80b3048e1d5a059c1db0326037412f8003054e016c2e086d30d26072458f80250ada032c36885ff0d96194c34c8d3703aa0a1407680f10af60d642c0848b0d4a0dd40ae81610e16216c71d827501660512078c27d10be05dc0b0876881db2c7c2e086d30c3e1b2432086cb0d321d6450f8a2307da0ca46f48a1b01da0c1c0e389f104d203bc13b810f035a0932065c5c10da61a4c36885ff0d961a642ce86fd0e021dec3ec87ed0fd216042bd83ed0aca360c6f482250462159c15c82c30fc6063c18387570f96122c3528477024617dc12183ab01e2032a0e4cd3710a628646c787de8327076c12f802500b607241488193038e15b410c88d9130a26bc2d485c30956080210cc3e7045a16a439f89d513d2279421081ef87da03b437940658aaa0864160806513c212f43658e168393076c12f805b11de214c5198a1913b6385c36986930cde05843ef406380c607220edc02500b615640ed81ed82e211a42f8828b0bd607b40f7873504ce35ca10fc25f01c60a820edc02503b6087a153ce1b14b6238a10fc025054e097c02d89dd0ada0abc4c289e913ca237c70b86cb0d56064c0e38b47069227220c9c269051e087a076c2b9031e064c70b86d30c3e1b2c3558b4715b60d1c2b485fd046203b2157c2af0b0a161c2d4829711b10abe2e086cb097a0b043d985c3132d0a9e012825f00b6076c150c8ef0b52316a145c26904da0a3c24f424784fa2c7c001842b134e144c123840084fb0a3c1358dff014635620bbc00304be016c2de83af14b610ac29981771aaa0adc1e982478a361c520bbca1d10b21f940b0842102ee2e6a10fc1f1123209b20edc00302ff2c7c4d381e080e720dc1578c1e804b097c012851d004a016c3a24025804a016c039817f000603740718a5b0202238c0ed88890eae16fc3658237048e09f469b828b1006087c3bd428b84e60644697427d8b3a20ec0c888371c71091e47487d913e2087e077821e846f22d443487fd0f1e20bc453421f83222d0c2758b4083b7016c123417f80e6016c444897903b605fc1488191043e275424689e8843f106c10c899b11b2196c15086cb0b1e15ca10cc237054e16a447441db80b622f44d18767043d05fe45a8891046e2272039c05b00e6016c44481db02fe064410c86cb0d32368425f858504fa362c4f4427d85821ecc4d9841b1151086610c85c50836237c70b89e884331e4470b87ec83b722f454088a9146505fe3c788691122227420d817e80e711940ec402580b616f451481db00e6016c444800301c60864123827d032220dc3908a1b0fc6215c210802484fb1e3c3fe88b510d2224445f81611816011c15b862f114d091e69b8889143222f43ef88530ec210840b082730c4908660428889017216742f383cd0432267c0e3824704fa064441b872113522fc442b427d8f1e1ff445a8869117e0e7c0cc847114e6138417683f0848f28644778a2b0fbe1d84210831483b701cc232805b03b101ce02d8e0d00b6222403985bd04fa076c3b3421f848e28ca039cb1f0006386c02d888904fa2a04415807307260e2c24c8c6b0e6a064410f8d2b119101ce58f800300b616f470c81a707260e2c2998c8d00e6050213ec05b1112386c13e8a33115222f213ec5bf0d961a641d483e1135108063e78a090402265a12bc257081e102c3d642578eb61f2a11dc03f06da2aaa110c19f04b903fe22d8d2c817b06644ef4075817a07e202dc05b1b2601d426e816716e203fc19c80028417104c62a40ff8b7a016c03a894101be364c0b38b7101b21374071820b0a5616dc31f8ceb01fe0a2a105cb710a72096c4d282c8832f34c414580e78416323a03ac05b00ea2dc4257883d01ce10440e3899e81cf016c03a883d16e212bc073825f0476386c02281970b7d07263f18857073e286a0c3c72904d5039e02d807516e212bc41e8187039220ac158841b0fda039c3f441978d9619c40c28197133d072602d855d00ea20f45b884af030e01142e286cb0ce206140e48731006624e40fb820b047e023c6ff41c984da065e0e38a0b14222b9c5094187922227944ef89e901cf08bc285407580b6157402282b700ea))) (q (ReplayFast.packedGroup 6 0x14d40718dad022200d44f181d7042a06a4048821d814a306210ac535046500d637b843d0069075e4e18dad042904466d68535049604440b6c9c31549039e109861303e1003601b800d01cd024e2f68c48801b000c132800d043a0f441b0809303ae05b42c68395191e0d7c0fc416d8a6a30442f6884102d9075e29a8c11001a0f4411c81d70b1a0c620ebc2390a6a3044691835f03ad024e0bc8093093a0d7c66b420584d2083c54c40e7806e039c102800304ca172c11bca691c320afa119c1411c42323c1078268842b14d40018442840b000c13280e7086e172c2e780370a6a36b41e383cd05ea17ac1ca8dab0281039e01b80e71b5a14d4534830b010e38640d38535049608120b6c0271cc1039e01b80e7000609940b685e70b8e269c15d416d81ce14d400182650ba621042cb877881cf36b46ea853500060994119816d0b2e13f42fa808702f2085423e888101ce1c9c3d681911b1108ce11c8dad0a6a38643e8416d9a66145a073cb79153e06ec5ce403781ce000c132816d006e173c2e580ab02ce1fe2118cdc1157900de0b680e301ce000c13280d9006e13741fc8c1107fe08c201bc0370b9217340558cea82db039c001826502da173c0fec3cf03fa08cc21e4231847225ec0d382e682db039c0018265006e08c42ae82370e6205b469385ed0b1a2b44141826a82db00dc0b642378ee60f442e68dda8463039c608800304ca08e411885ed0b9a14f400d87d0846308c468b855b1b9508c6001823918220b6c1e883950bd60b74154837b0732024418c416d8b92131c4be40e78006099411880e7015605b40b385d109a217a440683951996340c25240e79b5a000c13280e70ba2172c26984cf0aba166411c82f50281039e00180e715a237fc34a42318bca173426940e7800609942f682330462146c2ae893901ce07da118c5ed000608c417742338ab6311a118c46509b20012116c36d176908961c2860e816f086405b86e882bb073c0ae42198aba345205bc599016e0dca105c4ad089108262a98d690e2d081e0af8834803300643a641ef945207ba100c3a3019507be2998363047207220edc0dd060d072612588ad1811063e1d280ca83170acc1a7417f936a0b044f541599aba020209fc6ed0d2d03c60e7826881d71214301404792820096012804701d603c2086c20b1c4d03c6001838d00f6011a075c55f08de339c69840638aae0caa023c9410976156401d8003008e161c2d488e30dca212c46f838d13c217ba023c17f0076011c2af80030b821b2c3688683027e0fb415b80eb08d61b9403689a7133e339c1438401042635ac1358563022a05642b286f900c503ae09f83ed0b821b2c34c8de900561aac690803b000615242ea86d30c3e19c40bf831106a6076c2f0899f0316071c5a38adb053a0dc40e481ef01e239b439d87c3031e0b14210816101d60432078c74f13921f3c1a5818f01e2199c1d385f883df275450285c30fb1072642888331cda211209fc17f0076000c09f86e5143e216c47a87e9105e27e209fc9e5186e2842024c38d0005011e0bf80470092000c01d82ef0dca111c11b40478b0a160c2d4886911d2200c023855708ba0caa024c17f000600ec0e486e50eae04fc462885b143e290c0c88048839304fc0bf81c903b6176c22841db983e0ddc419871f13a907262ec85dd0465062e46f879111ca106c1b2417f80060e3401d4157924a09c4428413f8cc22312076c83304e22442023c80304e621a201dc05b0076268c076804681ef089c45e40ed804a016c01d8814808f016c01d883f0076016c3a480251282004c0768639008e00ec02d89f481db154401d805b1465011e07b804700b600ec012883f0e9201140768815133a2a6a076c0251282016c2dc842908ca03b40ab40478076016c3b280f7004a1d240228815008d03de02d8bac808f2a0454d403b808e009401d890704e220a201dc0470bc207240098025007603dc138813f102620ec42d877b0b4e103c1f68c41057a1b4c40f869302fe21442828490827f011c0f780f78076009407b8925122e141418f891a81ef03dc58f804703b600940f089a71025048e13f839681ef07240ed803b0026009402d85bd0a7603dc48282bd1016245a07bcdad1226240c3ce82bd0816014457683cf15fd00ee0e48201075e03740728b1f0c7e096c01d80ed0b72048a076cdb1163e039407b818b133d00ee01281c90026011c2de813f04022c7c06e80e5075e18fc2dc85df00b600ec29b81790ffe082415e820701da2e4a104c047027e09c440f4201808e04fc0f7c2710392004c42d8201106504fe0e485b9027e07bc10480dd163e0c1c12d8123830e3254091420983de072400980250f3217143658c4b122107be0e485b9008e177c01281db075e0374072873d056e0c9c0f741db8392004c01281db1222080616080cb0b0e0fb20edc90d045a1e7209fc1c9008e16f42ef8013004a016c6d681db02f204fc1d780dd01ca2c7c31f825b0a6e07bc15e8805120223fc3c98161154231aa0f7c207125504fe01281c9008e05e42f085df0026016c2de813f05c2105c2228209171e1e544858161100d076e0e485b900b600ec0e480470bc2177c0098025027e105c104891082531cf41658db080df0b041e140478392004c094804700de20a44d7899b0f661754210891c80df) (q (ReplayFast.packedGroup 6 0x195c14f817a816325d411480b084a7098c2948dcc840710b421c821c837309c436283248087010c59641b39242080c466419f952200fc04b406180c2067a0d5c1b303562df40dc8b80835706bc0d58b8883672dd45b981b316f5067e3b7877d02c61e12030c06110da1fc20b9c5b104c2359c0cf81730a690946188821d08622a9c5d98321177108962d78c8284431194289840083c7004c2e04153845e054a05ec5470a1e02f20cfc3af0439002606f86188003002400040b785aa02da037c45f00dd062e2298ce0805f00bc18b403d876a00f20bbc50f123d054e2a88580827b117c14b412d963e2082090c415163a0b0457740ff84c21134459800681f7154407f40d185e602ac4b240ad886211ea029c54b1ae900d62ea8bf28033193c2cd4005855208542db80190a76001401a8e3101a212bc0018b1f00a61af409e84c90ff2026c39b827f015a03ec23f40ad84420a0423f4053800a006429d805b0552085471885b71b5a054c001817713320d8c0c580530f4e094406984411af62d5c56e8c030a221c241454053803214ec1548177042a16dc002803500f62e442f485e501be38c406884af163e18440cf827f00a6078c64f84e880a7014c12a83eb04d6144425240538b6e2c7c029816f044a38ca029cc9f0712129201ac4af054605dc1774005803214ec15482151c62000c0718cf512c20f2c1e383c9072a2e442f2800480330aa410a8dad02a62c7c0a0819f006a038c00c40358552054c6d68141042a094c134831d17ae11e40ea826b0a2216dc40b819f04b22c7c1568d67015a048406f867b025a1afc3d38441006a116402940ad8a2200ec0564035888200d2156c55f1a620b340fc42a9842a36b40a9853904b605020e4c24b115a07245e781ab17d9054e00182a9042902b6170815301590aa6006860b018a323c1df8d3e854f14a45eb429d8d861a0450a89ff136a3544522429184be0092018c52f006108fe294823e85170dbc3f3428990c2232c03889b48507016c4bb427f83a234fa09fc935144a058c430407f978201fc5ee813e846718c41f741b791f223cc2b288f4819b119c69140bd8aca08bc2be4043995e2a4a00dc407003600c413f401b9932006c12580428037006c64c82391c060fdc72c8aa48087010c05e8b05036e2f3a05ec1bd03722ad2021cc0915c606ec5de401b806232642ae8c7f175612bc106805b115a010a00ac5a50465000600a801b0001022e05e88de806310cc2d88283006203346da403199b6179414484d3099a0b64018808b0c310a2614184331166336c2f2828906860b64169837b0736022c30c84cc85130a0c2198cdb0bca2b8426640919586024457f428399b6179419784d284ff016c456427d86f20cd43574275845206443924267843231fc297897a848f13dc27d8383198508fe2d785d2841308243ea42378aa62b2c2908c4c846716ac47d403f807e0b9a116c5530e2d0876130800681ef03dc10e42218b2e08820c9c45503250876493822910dd027e086809e842f04445ff421580060992104c80f02c2254c4914201963e18fa039c01300e502be05789f483fb15242cf89cd0c8e0adc353854083af0d3400141938a8e3114343866b06ad0536139820882970ebc16782df0a3d045e0888c0482130534084877c82230f645ac83d716a900fe08b803f022206ac1b683db14f1044655583db14ed00fe01f81b70362375a00bc0070682005a084c22f044e1e2a043c4090806275200bcdd50ba217342e480070a5e14b41318151010e08dc06c80df022232dc45b8a9902961404173807b0f96073c08481c1002e045a0a5c11117de054404a40878ba217341318007010e11a45f784a507162acc24340a98152052a0a6c229044e1e7a08bc22d07b62cf473f8a7a821304243f2411184722e8c1bf41098f7e1ebc10087da814b042439740978ee21f1204ace0b05cd021e2e480070a5e14b411b4037845208bc43a40358ea2021a00bc22f0f45001e0018265000e005c01a85d10b5e36b401b80950ea2333453a40958b3219ec04b8dbe806f000c01b867b1ade050201bc59b055a37d201ac0170006099400385af006a174c2f385ed163619ec2cd82ad02a237d201ac017006a000c0a88dad05ce038c1ff4035802e000c13285cd047200345d18848802f2c7c0018265000e16bc00b85d10b9e00dc3878034806f07f47214035887a38640018601006a024c1554035804e36b428d87b4804f08e464780c50439005e0018265000e16bc00b85d30bce009c3ae82bb003e37d4109899e804f001c00182650b5e174c2f28de70bda36b45348d67042e1bdc0bc8dad1baa1eb422c8dcf1a9606e438240178006099400380170b5e037407283230b36000c4cf85230426028c64886a0802f000c6d68e19002e1bdc6a582e70426350413440178006099400385cd0b5e38646d68003004e119c0498239053635ec708864f002d009e6d68003101a1a540678e2505ba05343278027002f166c2738034801b02946634007800600346b78095001a000c13280070132022c2e6853501560e62003c00304ca003400385d11afe0252003c00d0006005c0038d77012e0264045823f012a14d40c98398806b0ffc173400d801a00dc01a800304ca045c0718d6705c2171c3064035801a00dc01a409183662b7201ac00304ca) (ReplayFast.packedGroup 6 0x18e00086cb0b3a06f2000c0130b8a076400082af01c61b9401d4001838a0abc0f180130b8a016c000810d0b0e16141c6841b150204f43d9400180b604344c0801304be27a44ed87c30e82244418080630b8a0fec0f185830002066c41980df0646057435f406384be078c2c280130b8a018c0e2800f0e56114c488889d135a1f0c6f889451501018e00985c500c6106c0e54063838a06e40e4806313d1072e0e281b903921fb4031c55300c5072612f80130b8a06e413782b0838b078c2d2801310561712031c25f03c6160c2c280130b8a0abc01b8301065a158c60b8063150106e600989c70b890436009810d0b8906d606c802083630e5c03d4037806e32fa0d2c25508fa2e620d0c0031209066e2a7859f045e06e20cbc5b7197a068427a4187832228d209fc13f00c2015c393417392d206920a5ce0915290146287822c804b0aa42b7400f801e28541308173029622bc3e788e5004a246c0078a1500a225643a9844d0a5a16bc0cd8a051412065c4e48439005a1d744f68a1304ae03bc204851916d505ce47280251236282c50880bd1425052e4728025001e06c450a400f801e052c4578057030d052e0a585a911ca004c7148587001e28140288959005a272459f8b668297003c502814b00b6282428e80470b82097c36986d51236187c32881970f9e2724210816501c6044c43288448297016c504851d0b821b2c34c8de91421003e02d8a09001e0a4448d400f80b62824509800f032e08bc6c389c90daa038c32881c480a305cc188800312362854293814b0b8a1b4c30f87cf00a206d4422815f022506d60da8a090622000c48d819715d506d60b9805b142905ce1888003036a05cc0cdc2a7039105ce0a583111412167c509854f061a246c0cb89c9043a080c0718173108a0c0c0bc8505140a09c452b819a838b072c42241b58622000c5098a0b123609840da88e482970fec18887530f9e1e84211841f081a272450a8a0513da16c4459873d02e62824263814a82e722cc39e84bb02e5065e5098197142a153c3e7841b0d09065e6f58a13045e153c0cb81db1089065e0e283bb032e2cfc2f682f2832f284c28c8a11095607140cb81fd00c622ba0cbc1c5050a09bc0cb88ae83b709c4707864b03970c943e741c9836222ba0e2ca13132e342c2a780b28113154c0b18e39011106c648d81d50472284c0d88a050aa6089c3e78165038a0c0c0bc8a5314aa10720e2c26f044e06c4502898d0c96154c07189c9167e16840decdeb0cd106c6113826111ca06c450581b5817a28420d8c7cf0aa6113407f89590a0214a40288a090322071431a86991b5a130c15b8250804b00941318a14804b0914012818780b628220b8c171036206f45f34171836a301a099c1990f2104165d589890a7101e66c281710be2000c03c839307161264302829881f32c7c16a80e312e6039406e80f90c320e841d783c9078e2cd450b824109a2092c4568351147e179408288cb026611c45238289094a08a46ab8b22826726d450a820b148904164c88e01009a11f46168bcd1652298414a81e5053903f609f817906c608e45c340f981ba0b5437480e50c3221341ad84eb02090226325808881d709cc14f40e788a608da059c519058212f435b815280eb135c51f40738a8e3912033c59f0ea9016621a80ea80af015c023855703aa064412f8813060601ca02bc0e30522075402b807b1025015e0238013167e155c059402d81c600b4163842b0dca006c1d78339065e015c1b0803b01ba296c3d280e70b2a16c458f874d031a072c64f87d6805b10ac39e801b075e016403380dd0c1603f4016406780b21b9400d8a5b0e7a10ac131823506ba14cc64682e30685016631785e9026500b613285b10905009e6f980208037038c013825f08560ebc01683d31c3a0b1c02c80670035016602c8db1134e12e2016c027085601642dc83af0bd211946ca8db1134e076c25c803d067608ca013c0590b720ebc016855f1b62009c0c4807509721af439e839480eb000c03381da804f00b42af8059075e009c69e82e50729009e02c802d04c2157c0ff853101c6000c01d8027039100b60728d950b720ebc0c3802d03121d32016c1871b2a1d340168db1030e12dc674402d80ea16e412e8db1030e00b407c873d1b2a016413083af07ea0f34143874d096e35740fb8d9b0419061e6d88075005a03e439e805904c216e425a803d079a061c12e828701c6083628281790a6e2a8a0c3cdb1096a007c10640f99b2a16e41d783cf07ea394c152838100370ebc00d863e80eb038c07c85b904b2322c0c340599b6215746ca87ba805b00b403a805880370abc07c85b9056636d419883b719a6006c63c42b3866e0aba104c7270a320822157c26100090aa6078807a853f12a42848062803b16d400e4175893209aa05fc175017e129212bc63b0b3507ce109861303e501be58e858f00dd088664981f883b3016c3fa829f03b21c643ab825707f60aa4207870304410aa63a5822184420a5e07189a683b312ac2ea8297008a2214031888504ae1c643ab8465097609bc154838d03b10aa63d1840f122d0a7e3f4840f13f10a5e38c80e3052e103c3bd8457081e1f3a14bc83b08ae27b2145c0e3167d09561818deb008a29cc677854d153609cc0bdc851107611cc422403f85ce08ec01f84250cfe)))) (q (q (ReplayFast.packedGroup 6 0x451f4153800228ea0a7c00102fd04de0008136826b000409a404f8002013a09fc001042104be00083628253000473341258002223a089c001115904160008a008207000470040fd80021db2076c001084d0356000893081a300044c140c58002231a059c001126902c60008a46815f00044da406f800227fa02dc0011449015e00089ea808f000443040458002291201fc001056e0b0451a834d0432059c0824011800200440558a34806b000447d402b8002232a009c0c5077d000602d802b007e000436586710026276c5408034807f004c01582a0807719c401a402b816600ac009821e805700ac01f8029002628bc4948a33150224b2015c94100021b442ff8013008a268c49481531465004e02b803b01c6011c02b80010d9600ac00986710f66106c01ac185001d004e00086cb0ce21a64009806e8057015c4c2800f00021b2c35586830d32004c01a81d5015e1cec4f284ab1aaa0d24029802b0572071c0c0826d075a37ea057c0010d961a640098de913c901de652822080af015c023801300021b2c34c825f006a15242ea859d007e00a43558d55056e0e3459f866909561504338800f00ee39b40ab4077808e004c00086cb0d32097c3558549006a12ac6aa82b70a8200fc01480ec80af011c01f80350b7a015c1c6804704be0004366803f00522cfc6f5885b148601dc4974057871a015a031cd4f0369015e12f855f0e6d00d61488063008e000436986930d96015c057859d016200d43c488711162108465340b180c601ec0598b3e80c702bc25d859d0162034400780451282004400088890d961b3434c812900c634644bf8e2b110503460de80b0816700ec014803e816300ec1c6803e80c7114c03140af9026036458f80df015e2504058802100021b2c338803f0b7a003c05980d1030a2444137889c81a315fc44940b3897616f42dc8b5f05f21af40ce8c9907f639aa058cb1f007e09fc058826b00f604641cb40b184fe2c7c01f8281036102be0718812813b0cd41f8407f8052001203bc59f136d012e3b68003009611bc03e80b300ee09ec21f407788de01f405982f104d1012e66c804a80eb09c4058406d871a0012026c6b70b01012e007800300521fbc04f89eb14ba061433c86210226012c12f804d133e37fc109826b17960a3c548404d809a023c050800300160e3412f8a2511f6068c03b8ab3001e04540a3814f0fde323452e867d15460cf419a83f113fd013603b800300521cc201fc2af01a100a6168804d190e10e41d880e3005208942f2806c805301341318075071a03f416886e501c6003c2eb8c870762051403685450abe36ac181802900fe167c40986db007e1a4c282848e80ff05e439380f7170d00fe37280fd009a051421c826301c60e341688c870762375403685450abe165c2f285d3060600a46d581510742003c2de83bb0622167c06a83451cae0cd401f4029801e175c507817b015e040c2cf807f0052191434d819b036501fe2eb847302c2204c0e4891680eb1b941c6847c809b038c1c680fd0dca01d42ad804d008e238c0ec8045015e04bc2df404d80ea157c2ad85450dca003c501804d0fde28d42cf8125013a0fec03f409d8bae19a43478a251902218203fc6e500ea156c51a859f01fa013413282d11406157c2a2800f0bae11ac1e983a106d22c7c4cf81d1024a1b6c344844b022a01dc21f407581fa099409f846b0dca013423e80fd05a2267c109806d003e027415581cd00ea05c464f86f90b7501d604e80fd042611ac2f5829304d6077c6488333067a1be403a406d81ca11ac036874d134e01fa09fc0fd0dca238c02381d9008a16fc42680af025f1b4c34981d91432214c64087de824b218413988ca81fb0984372838d025e097c07180fd02d204fc0bc812503b2069207ec47d01f9049606e80e507f60cf41e3820108fa28a409281ee82d30b4459a833d193904be1c6826104be17cc42040fd809a03f2092c255173903462de821480b3038402c4007855e001a066c16701b21574002834d1312073c703825b03e502ce0b48b388163057c360850d0249022607c82ae806702cc2cc81b90112087445980d100060abc2d88431016234d42f685eb019a25f401982ef02aa04bc0fc86eb07e102ce0dc821d00060abc0dc85b1011210c4459859b02aa33f41f940b1811203444f181b88113000c48281cb0162259404481c5037216bc06889750a9e068407180df12961b8c059893f08de01f40b882fc83970a2c04441a1816225944ba822f0b3e0224111888104de06440718b3f046d02c60e280d10f2e06e2044c95d050a07140dc8223103e058c0d08965054e094c4ba8881016202240bc8a528343058c0d0845d044625d40e4cdd90ca2019a0e2c1c512d5068613881a0838b0abc46a897112ea000c05e890481ff278c03d40d192ea06e40e580ff0a52259428085af0006241415785e5044608742e887ad02aa0e742cd8e4f074225c44a5800f08a6066c40f80d1019624fa07fc1b90396000c48282af02a217942a28223038a07244b2820301fe252c3d68b3f033602cc40f80d1127d072e0018905055e23544b580bd12e107262e985b1043907162f2823f0b5e12bc6e483e5043906f60ec819c837325dc14182af049d060e2eb84570cd105c635e8182812305c4048415d895a0772086c46710d5) (q (ReplayFast.packedGroup 6 0x8e4000826302f2067a00ec3d100020f4c2f48d33190a02d4131851b06fe07e200ac001028a0e52002c0010b92166a000c015000203e400240098022001a000c01501c6007400f802b001200042cf812f0472011c05781bd009d007e03f8014803b00b4004c25f002a000c07c80110012055c2dd801f003a00bc29989c301ca003c01a824b036211f40e084d6803f037400a401d802a038c0238015000600a4042801f002203e406e81010002167c09f80af005606f40588a4f00c900260018009003a005401480f90002040c09a803f009600ac0c2859f04e6191c36d863d0c4e049c0c881151a0e07a201fc003003a002400fc047002a000c014802b00e202ba00ec003003a003c01a8015002206c400f818501ca2c7c10d80f900020114255802901ba144c3a6899f06460bec15a81c7068a014c35886891b4e01ba01ac2970029007600a80110be2000c21a8465017e038c07e813f03c2269c00a80e3008e000c01480af01f2021401581bd07b9005600e80b1006a000c01f802b00ae08a400a850f0a32055c0008df1015e058412f840700de04fc6bc84030cea19e431e8621021e06ec0fd804a802b015c01a802b003a000c058804902c20054037822d0d6e19c46d2804b8012011a00ac03500290126024801d0006012c089840700de14ac02b8a0d02c2375409f8403066e2daa025c035037a0004015803f003a000c004804704e60162024c25f003900fe00e8b3f0092018a01ac01d04be00d40258057015e00740eb80010162146401f8051874a003a01fc0cb008900d600e802f02ae2c7c0898035003a000c0b08b3f0162143c0258057015e016c04f857b02ee04c435b858f02d219c41de80d9007d012e025801d8162015c00e81850b42011402880730c96011c059812902f5018e03180d108a6003a031c455001d013e52c81ea805b00b400f8185000202cc023804f0161014602382710165013e081817e805b040c0228187003e06140b080b10a8e015c02380b30b4201d200ac015003b00240024015802200740ab802d04be02c40898015030a015c023802b006a1684028850f03321ae40a6869b0b16137a016c04f0b42040c0da802c809f004402b402d825e061409b86690c96011c0bd80b2803b00742578a5f004e0c7446d8004803b061400880011132013c0228103003a04dc323802d0d3a00ac28c8e2a803b004400e402d818a079c06a40238536047a00ece190045004600e802d00220852016c42b00220ebc558802c80b31ea4022402d803a00b4014815701f200042998a2901c6021402c8185005603ac023405983662942013ce51023e09b200ec42d002216c4513801d0052016407286d91bf2179c19a8e5c803b007421680110b62289c1d78063054a009c36b4063885a00442d88a27075e37e42f38e5d0c6209f200ec42d002216c451383af1562007418280631bf2179c3578e5c80c716c41d780dd01ca0c9a02cc1450b6210b400883af01ca03745138dc30b35009e0518c971a01006e6ca815900410046008801b028a0aba00dc0890023098412f80010036038c1308137003609840de800f055e038c1d7801b01ca09840c28029024a03742eb8daf094e031c58f863f02a500260078009003e2c7c02c801100f601ac013812304d5009e02c802701be2c7c00f8009002201ec035811b00c6184413f839680c7018c01380f9020a2c7c06f811b0c3204540048059002201b471885b70a56065c31883b880db01140ab81130239018e00f838b00f5016600f807b00f20992004c01f00f621dc132800904d609dc13c800f01c6015c22985a10bae018c02c400980da046c58f8009004d01b600780e300ae114c2d0801f004e0164022807b10ee11d433b86b30165018e0588acb0165009e031802680d7023c0b581190105018e0318011003e1582031c063015e02c402c8877016608ac137800f0bae00042cf807f02ce039c02b4063801e1154058805910ee02cc115826f0bae00042cf8167046d00462f2801f0021016600f802a804f01ec00fc045019a000400f800f022a018c03680e300d602c200fc063163e01f407080db004e007c02c800480fb018c03680cd0002053c0668135001e000413681c7008a12ac02986ad0d6219cc336818b01a211541ab405380a602ba031c00f00c602bc058805b019a000402284ab019a00040b085190242038c02b406b815e015c0a7819280c72c7c2af846f00fa2e8c06f806302e201ac1c3838f025a02dc05383b3041e07d205bc1191ca20f8c39c406b8006171c2f9402f82da0e4c017855d001e071408681ed0be236546ed80b70936124c022811300d6134c5b8833515c204140ab8175022a04760ae80ae80d715746ca82d9067233ec0408c7f0e2a0b24035811d0b1107161c5816d8a7200bc2ae81130496097c03b816c837b059c015402f8a66044c125825f005e05b20dcc3a5027906d60158553016106ce057804700e200aa0d8c05b08e601ba0c9c3a5032503b618880ec80670c6c01941a5862600ca00bc261002d01ae0358498819b2c7c06641a18a9e0baa07cc14501f106762878274830f02241324185801e115c02341819712367c5be84db13ed05fe0cd816082f70c940b04001800228d2025c001009505a60008a5c8113000404441678002061a07cc00101f1058600087ee82af) (ReplayFast.packedGroup 6 0x23a402580bd143d002600f803719320504003c00d01aa004c06840018012000405b80f701c600cc000c011000e006c03e801507a60b1c00580090136021470e80010132028c06580251bfe002403e800b01360214065826a8003000403e800b0012026c042802902fa029a000c01b00fa00541e982c70016002404d80851c3a00a407c8069019e00840be839b023e02bc000401b801600242cb80350135002600d83390011006e032801507a6002401480f9001617ac01b8b1f01ca23c42b0400b8012023c024800b00360d0c072805480370044045800900520bdc04382d7058e006c06e83cb0b3612dc1918c6914d9006e00f801b01ba002416b80870796012404780e3058e016c0088dd50016022c023806b005a010403c8026803700ac00482c705ae038c01480870bca03741e5801a8057002c004808f0bca012403b8342804f06045c1400b8092002c1bc80ea80170024014808b05fe29b400480f9011e022c00580e3006e01ac01381ab008a031c01580608017002417d8029003e023c04385e501c61d743a6800b0102084c1234033803e00ca02dc009067200a402d808500e3030c054405b81620362013c02700da000a020c217022e04441ef4027803e009c25080d7066602b40738a6b034615c425b80a0804f01fc04d808b00e6009c06680d8804f009c03f809b011603ba013c02700ea01fc04d808b017e025c07380c1003e010402b807f0136022c07880ad00e6016c048807080b708a40c885191775010607380c101e202b4039809100b5009e03f809b011602fc59f815b004e22741378cb50c96276c4f4856b03221464697402780fe026c013808b012e039c060801f167e056c020826f01e202b4039878f0123034c096841501760242020c07f013602fc05980410b4200b407d404180821054464854f0272036c60340b38b42089c146864b1bd619a468e8553016502fe2f280be816722346f88a32812f01fc04d808b167e056c4ea85a1012e02cc45a82271446154c07dcdeb1bc902ce13788b4812f01fc04d808b0095009e00f807f0136022c55e858d06fa0de401384f880f301e404b80b3040d037e06a80de81e302bc01f4031806220ca000c0f100020aa41c8856081ef020c00340ef81c601ca075c01500220c3c36e83b107a500be0b2841500e900ae0c8802e804700ac01140a9805602a2017c02b005d000607f800081cf00ac52640e1844a0002030c02b00c1037e0158d4681b700ac07b40d98056181a06bc02b04610036015800c8127024c00040d58056182a04bc02b012d005e00b800081a700ac0a840d180560812066c02b1299032e0158194818f00ac393408d80560232062c02b1c4102fe3cb8000816f17d400040b580561412059c02b0ee102c621d8000815f00ac34f40ad80563702055c9e30001029e0158694814329d4000409f99b6000204dc5d30001023e2e68000811717b400040898b920002043c5c7000102162d98000810716c4000407f8b5e000203ec439000101ee015890680f300ac48b407580562442039c02b02f101c6015879a80df00ac3d1406d8a5a0002035c02b0471019e297800080cb17440004063805621d202dc02b0ef9016601588ce80af00ac4994053805624a2027c02b1255012e01589248093173c0004047831205ca022c02b041100661358269163e073c25c809b00310016000802b000614bc296826b04d22c7c3058239039e12e404d80d7000900fe015833e806f00ac00f8150806b080c0004033800200ac2f68439002a05140148b1f0bd607842b081cf0a3608140f840318056000400f88df122200cc4ea816300620f540bc87c3010e03bc0a880d3165a2ccc0d78b2a806700ac000801f11be00c41ea891104e2001c3e1844d02be03bc0458033049a190c3268ca913d100ce0158001000e1134045874104ee09ac0a880d3165a32ec0a38396806300c422b800e806300cc4ed8001138200c40014033805624444f487c3001e175c0cd402b84c60002013c001035236fc2cc8a7480471e8c11787ec803f0984000401d8e461872001c00700020074459801f0006352a00fcdad055e000c00e81510281007600085d100060abc0aa800100060abc0a88b1f1b5a001c2e685c9002200f400e853518c6340400f809b01be02ac703826719d6074403d8239015a0c240b7802302120b9c11d8033034a2b5a00fc9ab0022000c1578e19004e148c15180a116e2074a00ec001000e172401e80110b9a000c1578151073a297c002801d0a46007c30582ad1019007e00080070b9200f415780030b9a0e740028151003a297c0088e19003d008e11c80370295007e0118d7a803b000458f809b031a07440e7807b08d202b42b8816f112a2f8200ac001089e179c131801108d61194236800f0bae007c2e985970b5e11f40bc801d002a22dc2ba823d0a0a00d4015803f08e6204c4928a19116a06b4033403f973a2e1c2bb8b9e805700041318179144600ac3f640358bae245c4fb89fd13a227d4453898b13e2167c281822b01f500be11c80371775007e0048341003d00b60008263006d00ae20484731731007e000826308da11940bc80090bce089423580110792007411c802b02fa22dc6e38e05012a007a015c00108da002413185c90bce0894008826101ba221c0518195023e09aa00fc00104c6))) (q (ReplayFast.packedGroup 5 0x1cc5bf400b800a007c00680190016006c0158059033a018c01888a100f5006e00480650a1208bc00d806b003a007c4348199006e2f5200dc509003e00c400d802711b2312c35b81b70341006e00a8031001202240328199017a00944d78037058201245ed4019803e01bc00bc791017a1fa2005c00b003e00ac01380bd0049002e00f841500161424254801f0156014409e801700f601642af819d00c5005e020801f11b202f44d7400d800a1424254801f00ae008447c81bf119200c4003c00f037226ca002c001147a00540278a2b0a9e08bc28c8005009a00ec0144005802a28ac28c8005009e00a43f1810b000e09bc45f8031001e28e40c789a8800f1464117854f0cb1001600a8029009e28ac3f1885708c228f4251819a800300dc001800d07f6006c00087e30002017c00b800100b6001c00f80230f22092455c40018032001c0028489001a00045488073025609aa00cc003000e0014244801f001a0fec00d8e5f015e00fc00c800115210066001800d07f6006c00f8e5f04ee0182003c01f000d005e00f80b8800b007c05c80030072005c016801f003201ac06f8031008a001200cc039001a0fec00c87d9006e00d403980948073006406c8003002e007c00683fb005a020c0238067007a00e406f8004807300643ec804700ce00e2023c17d0033007c023805d003202e401cc00d07f600dc04a4019802e011c02e801900d229ec01b803880d30524033c01f192d017602e80d5003e037c6ff826a80bb007c05580c501a100660018015005a020c00683fb003603a4033827700ba01ac04e803d00310176006806700d209dc02e407180a204f2034c107006e2a42033c00d020e03a400f83fb006e019c0388a9080cf007c06f80d1011a0292023c003002e0f5400f800d07f6006c076867f0c2e00dc05c805b008e01863f1805f803e04cc55d80df00462ae2023c003002a011c016850107aa00341fd801b0fbe050c3f180f301ea12a412180c9033216ac52485930c6e008c0e1405b8006007c00683fb0036017c53c4017802e0022006c00d00ca0022006c0370006016c00d804f1586016c00f800c80b7000c00d805b15ca007c72f80df05cd016e001801b003e00dc05c8ac315060924017822f15ba33e40db8b00805f007c47c4015802a000a000c001005d006e00d80e080ab000459f40178002005a024c00105d1011e000813a808b0004534404180360bca01ac01b196d00ce0008e188063006c5d1402d8036027a015c00100e900a600089de804f000446f402580022792010c00113d1006e0478008802b019c0044013800200c2008c0bd145d00360cc80588017) (q (ReplayFast.packedGroup 3 0x28ca000c00100ae00043f68001000a002c00f8033034e23e400685090952066442f80030026057c007841514460e34003400f801201940098e7116fe26cc0498072801b00bc0df88c880030014005800d003e00cc0d38017045e153c009859f00020064450800e80330024032801f00aa02d40398b7f14ae06640cd8802800308bc00480650a9e004c2cf801f0002042c20a8019001e01cc47481990172010a007c003071a20a41388325001e060c3254019802614242548070801b000c00985090952007c0378033034e003420a804b071a003c0dc807a801b007c02c819d00c6066400480650026228403d8093016a) (ReplayFast.packedGroup 0 0x1932000c000806d001100060028001002a007c47780530022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22617 : (runProg 6 (evenMask 217) (s22617,get4 s22617 0) p22617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h82 h84 h90 h93 h94 h104 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have good : Claims4 f s22617 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4964,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),(R (R Z5820 u109 109) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z7715,Z2245,Z2245⟩,Z3337⟩,⟨⟨Z295,(R (R Z5257 u63 63) u127 127),Z295,Z295⟩,⟨(R u93 Z1591 93),Z6757,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2450 u109 109) u127 127),Z3733⟩,⟨⟨(R Z543 u76 76),Z5593,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1799,Z6880,Z1799,Z1799⟩,Z2666,(R (R (R Z4047 u63 63) u76 76) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5714 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2021 71),Z7421,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2904 u40 40) u64 64),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5006,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1183 20),(R Z5850 u120 120),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2261,Z7821,Z2261,Z2261⟩,Z3439⟩,⟨⟨(R u71 Z330 71),(R Z5281 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1674 1),Z6791,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u104 Z2498 104),Z3783⟩,⟨⟨Z652,(R Z5634 u117 117),Z652,Z652⟩,⟨Z1833,Z6990,Z1833,Z1833⟩,Z2683,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z961,Z5741,Z961,Z961⟩,⟨Z2083,Z7488,Z2083,Z2083⟩,(R u62 (R u57 Z2971 57) 62),(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5033 u109 109) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5869 u117 117) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R Z2292 u76 76),Z3572⟩,⟨⟨(R u71 Z368 71),(R (R Z5307 u117 117) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1729,Z6812,Z1729,Z1729⟩,Z2585,Z3832⟩,⟨⟨(R u7 Z720 7),Z5663,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1863 104),(R Z7211 u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2741,(R (R Z4588 u63 63) u127 127)⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R Z5760 u63 63) u127 127),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z2160 u10 10),(R Z7548 u82 82),(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R (R Z3093 u28 28) u64 64),(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5056 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z6705,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,(R u62 Z2367 62),Z3653⟩,⟨⟨(R u74 Z484 74),Z5476,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1759,Z6837,Z1759,Z1759⟩,Z2637,Z3876⟩,⟨⟨Z771,(R Z5695 u120 120),Z771,Z771⟩,⟨(R u104 Z1963 104),Z7268,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R Z2821 u117 117) u120 120),Z4702⟩,⟨⟨Z1087,(R (R Z5783 u117 117) u120 120),Z1087,Z1087⟩,⟨Z2210,Z7615,Z2210,Z2210⟩,(R u62 Z3193 62),(R (R Z4895 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2249,Z7732,Z2249,Z2249⟩,Z3382⟩,⟨⟨(R u7 Z317 7),Z5262,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6765 u82 82),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2454,Z3739⟩,⟨⟨Z555,Z5608,Z555,Z555⟩,⟨Z1814,Z6905,Z1814,Z1814⟩,(R u20 Z2670 20),(R Z4090 u109 109)⟩,⟨⟨(R u65 Z853 65),(R Z5722 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2058 104),Z7442,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u57 Z2941 57),(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5011 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1195 20),Z5855,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2269,Z7831,Z2269,Z2269⟩,Z3458⟩,⟨⟨(R u7 Z335 7),(R Z5285 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1695 65),(R Z6798 u82 82),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2509 57),Z3801⟩,⟨⟨(R Z678 u10 10),(R (R Z5642 u63 63) u127 127),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1842,Z7035,Z1842,Z1842⟩,Z2694,Z4490⟩,⟨⟨(R Z968 u84 84),(R (R Z5746 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2095 57),(R Z7497 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3022 57),(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5037,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1358,Z5979,Z1358,Z1358⟩,Z2316,Z3613⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5311 u63 63) u120 120) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1741,Z6817,Z1741,Z1741⟩,Z2598,Z3858⟩,⟨⟨(R u71 Z736 71),Z5670,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1879,Z7220,Z1879,Z1879⟩,(R u62 Z2777 62),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R Z1044 u29 29),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u74 Z2169 74),(R Z7562 u82 82),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u92 Z3106 92),(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5221 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z6718,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R u126 Z2390 126),Z3672⟩,⟨⟨Z493,(R (R Z5493 u63 63) u127 127),Z493,Z493⟩,⟨Z1763,Z6859,Z1763,Z1763⟩,Z2644,Z3881⟩,⟨⟨Z787,Z5700,Z787,Z787⟩,⟨Z1975,Z7287,Z1975,Z1975⟩,Z2829,(R (R (R Z4726 u63 63) u120 120) u127 127)⟩,⟨⟨Z1101,(R (R (R Z5787 u63 63) u120 120) u127 127),Z1101,Z1101⟩,⟨Z2226,Z7630,Z2226,Z2226⟩,(R u126 Z3207 126),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4989,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2253,Z7800,Z2253,Z2253⟩,Z3388⟩,⟨⟨(R u71 Z321 71),(R (R Z5267 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1638 92),(R Z6779 u82 82),(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R (R Z2480 u40 40) u64 64),Z3760⟩,⟨⟨(R Z571 u28 28),(R (R Z5616 u63 63) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1818,Z6926,Z1818,Z1818⟩,Z2674,Z4218⟩,⟨⟨(R u20 Z877 20),(R (R Z5728 u109 109) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 Z2071 104),Z7465,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u57 Z2946 57),(R (R (R Z4812 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5019,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1201 20),(R Z5860 u120 120),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2274,Z7852,Z2274,Z2274⟩,Z3495⟩,⟨⟨(R u7 Z340 7),(R Z5294 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1703 65),(R Z6803 u82 82),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2541 121),Z3808⟩,⟨⟨(R u74 Z689 74),(R Z5650 u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1847,Z7193,Z1847,Z1847⟩,(R Z2713 u120 120),Z4518⟩,⟨⟨(R u20 Z976 20),(R Z5750 u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2117 121),(R Z7510 u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3047 121),(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5041 u63 63) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1366 u28 28),Z6095,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u62 Z2351 62),Z3619⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5450 u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1749,Z6826,Z1749,Z1749⟩,(R (R Z2611 u82 82) u122 122),Z3862⟩,⟨⟨(R u71 Z745 71),Z5678,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1923 u109 109) u117 117),Z7227,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u62 Z2786 62),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R u93 Z1060 93),(R Z5771 u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u74 Z2180 74),Z7581,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u92 Z3117 92),(R Z4883 u76 76)⟩⟩,⟨⟨⟨Z267,(R Z5243 u117 117),Z267,Z267⟩,⟨(R u62 Z1516 62),Z6727,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2401,Z3708⟩,⟨⟨Z509,(R Z5500 u120 120),Z509,Z509⟩,⟨Z1770,Z6865,Z1770,Z1770⟩,Z2649,Z3967⟩,⟨⟨Z800,(R (R (R Z5704 u63 63) u117 117) u127 127),Z800,Z800⟩,⟨(R u7 Z1993 7),Z7324,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4742 u76 76)⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R (R Z5801 u63 63) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2237,Z7641,Z2237,Z2237⟩,(R u126 Z3306 126),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4998 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R (R Z5842 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2257,Z7812,Z2257,Z2257⟩,Z3425⟩,⟨⟨(R u71 Z326 71),(R Z5274 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1656 u94 94),Z6785,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u104 Z2489 104),Z3776⟩,⟨⟨(R u93 Z628 93),(R Z5625 u109 109),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1826,Z6976,Z1826,Z1826⟩,(R u20 Z2679 20),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u20 Z926 20),(R Z5734 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R u104 Z2079 104) u120 120),Z7483,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,(R u121 Z2961 121),(R Z4831 u76 76)⟩⟩,⟨⟨⟨Z88,Z5027,Z88,Z88⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2282,Z3515⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5300 u120 120),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1718,Z6807,Z1718,Z1718⟩,(R Z2556 u117 117),Z3828⟩,⟨⟨(R u7 Z710 7),(R Z5659 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1856 104),(R Z7202 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R (R Z2717 u84 84) u120 120),Z4582⟩,⟨⟨(R u20 Z983 20),Z5755,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2131 u109 109),(R Z7518 u82 82),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z3060 121),(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5051 u117 117) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u92 Z1375 92),(R Z6359 u82 82),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u62 Z2360 62),Z3644⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z5463 u63 63) u127 127),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1754,Z6832,Z1754,Z1754⟩,Z2620,Z3868⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1948 u40 40),Z7245,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u62 Z2792 62),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z1078,Z5777,Z1078,Z1078⟩,⟨Z2196,Z7605,Z2196,Z2196⟩,(R u62 Z3181 62),(R (R (R Z4888 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z288,Z5249,Z288,Z288⟩,⟨(R u93 Z1580 93),Z6751,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2423,Z3715⟩,⟨⟨Z535,(R (R (R Z5507 u63 63) u120 120) u127 127),Z535,Z535⟩,⟨Z1793,Z6871,Z1793,Z1793⟩,Z2662,(R Z4026 u76 76)⟩,⟨⟨(R Z807 u76 76),(R Z5709 u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7408 u82 82),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z2891,(R Z4749 u76 76)⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R (R (R Z5813 u63 63) u117 117) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2241,Z7705,Z2241,Z2241⟩,Z3321,(R Z4934 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4965 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1145 7),(R Z5821 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2246,Z7719,Z2246,Z2246⟩,Z3353⟩,⟨⟨Z296,Z5258,Z296,Z296⟩,⟨(R Z1604 u127 127),Z6760,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2451 u109 109) u127 127),Z3735⟩,⟨⟨(R Z544 u76 76),(R Z5594 u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1805,Z6881,Z1805,Z1805⟩,Z2667,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩,⟨⟨(R u1 Z825 1),Z5715,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2022 71),Z7437,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2938 57),(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5008 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1187 20),(R (R (R Z5851 u63 63) u120 120) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2262,Z7827,Z2262,Z2262⟩,Z3443⟩,⟨⟨(R u71 Z331 71),(R Z5282 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1675 1),(R Z6793 u82 82),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u104 Z2500 104),Z3784⟩,⟨⟨Z655,(R Z5635 u120 120),Z655,Z655⟩,⟨Z1834,Z6991,Z1834,Z1834⟩,(R u20 Z2684 20),Z4434⟩,⟨⟨(R Z964 u84 84),(R (R Z5742 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2086 57),(R Z7490 u82 82),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3018,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5034 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1251 57),(R (R (R (R Z5870 u63 63) u117 117) u120 120) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R Z2293 u76 76),Z3575⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5308 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1731,Z6814,Z1731,Z1731⟩,Z2586,Z3833⟩,⟨⟨(R u7 Z722 7),Z5665,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1868,(R Z7213 u82 82),Z1868,Z1868⟩,Z2744,Z4598⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R Z5761 u109 109),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z2161 u10 10),(R Z7549 u82 82),(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R (R Z3094 u28 28) u64 64),(R (R (R Z4867 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5212,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z6714,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,(R u62 Z2368 62),Z3656⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z5480 u63 63) u127 127),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1760,Z6838,Z1760,Z1760⟩,Z2640,Z3877⟩,⟨⟨Z774,Z5696,Z774,Z774⟩,⟨(R u104 Z1965 104),Z7269,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2825,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z1088,(R Z5784 u117 117),Z1088,Z1088⟩,⟨Z2212,Z7616,Z2212,Z2212⟩,(R (R u62 Z3194 62) u64 64),(R (R (R Z4897 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4985,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2250,Z7773,Z2250,Z2250⟩,Z3384⟩,⟨⟨(R u71 Z318 71),(R Z5264 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6766,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R Z2475 u40 40) u64 64),Z3756⟩,⟨⟨Z564,Z5610,Z564,Z564⟩,⟨Z1815,Z6906,Z1815,Z1815⟩,Z2671,(R (R Z4117 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R Z5724 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z2061 104),Z7457,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u57 Z2942 57),(R (R Z4781 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5015,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1197,(R (R Z5856 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2270,Z7832,Z2270,Z2270⟩,Z3469⟩,⟨⟨(R u7 Z336 7),(R (R Z5288 u109 109) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1698 65),(R Z6799 u82 82),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2512 57),Z3803⟩,⟨⟨(R u74 Z679 74),(R (R Z5646 u63 63) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1843 u40 40),(R Z7188 u82 82),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z2695,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u20 Z971 20),(R (R Z5747 u117 117) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2099 57),(R Z7499 u82 82),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3033 57),(R Z4847 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5038 u117 117),Z141,Z141⟩,⟨Z1361,Z6021,Z1361,Z1361⟩,Z2318,Z3615⟩,⟨⟨(R Z410 u10 10),(R (R Z5312 u63 63) u127 127),(R Z410 u10 10),(R Z410 u10 10)⟩,⟨Z1743,Z6818,Z1743,Z1743⟩,(R Z2607 u122 122),Z3859⟩,⟨⟨(R u71 Z739 71),(R (R Z5671 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1893,Z7223,Z1893,Z1893⟩,(R u62 Z2780 62),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z1050,Z5768,Z1050,Z1050⟩,⟨(R u74 Z2171 74),(R Z7563 u82 82),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u92 Z3107 92),(R (R (R Z4875 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5235,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6719,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R u126 Z2391 126),Z3675⟩,⟨⟨Z496,(R Z5496 u120 120),Z496,Z496⟩,⟨Z1764,Z6860,Z1764,Z1764⟩,Z2646,(R Z3895 u76 76)⟩,⟨⟨Z788,(R (R Z5701 u63 63) u127 127),Z788,Z788⟩,⟨Z1977,Z7288,Z1977,Z1977⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z1102,(R (R Z5788 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2228,Z7631,Z2228,Z2228⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z4901 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4990 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5836 u63 63) u109 109) u120 120) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,Z7801,Z2254,Z2254⟩,Z3390⟩,⟨⟨(R u71 Z322 71),Z5268,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 Z1639 92),Z6780,(R u92 Z1639 92),(R u92 Z1639 92)⟩,(R u104 Z2482 104),Z3762⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z5621 u117 117),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1820,(R Z6955 u82 82),Z1820,Z1820⟩,(R u20 Z2675 20),(R Z4242 u120 120)⟩,⟨⟨(R u20 Z880 20),(R (R Z5729 u109 109) u120 120),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u104 Z2074 104),Z7466,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u57 Z2948 57),(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5020 u63 63) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1210,(R (R (R Z5861 u63 63) u120 120) u127 127),Z1210,Z1210⟩,Z2276,Z3505⟩,⟨⟨(R u7 Z342 7),Z5296,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1704 65),(R Z6804 u82 82),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2542 121),Z3823⟩,⟨⟨(R u74 Z696 74),(R (R (R Z5651 u63 63) u120 120) u127 127),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u104 Z1849 104),Z7198,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R (R Z2714 u84 84) u120 120),Z4530⟩,⟨⟨(R u20 Z977 20),(R (R (R Z5751 u63 63) u120 120) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2119 121),(R Z7514 u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3048 121),(R (R (R Z4858 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z5046 u63 63) u127 127),Z163,Z163⟩,⟨(R u92 Z1372 92),Z6305,(R u92 Z1372 92),(R u92 Z1372 92)⟩,(R u62 Z2354 62),Z3620⟩,⟨⟨(R u65 Z424 65),Z5452,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1750,Z6827,Z1750,Z1750⟩,(R (R Z2612 u82 82) u122 122),Z3863⟩,⟨⟨(R u71 Z746 71),(R (R Z5679 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1924,Z7240,Z1924,Z1924⟩,(R u62 Z2787 62),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R Z1072 u117 117),Z5772,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2183 u122 122),Z7582,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3118 u122 122),(R Z4884 u76 76)⟩⟩,⟨⟨⟨Z268,Z5245,Z268,Z268⟩,⟨(R u62 Z1520 62),Z6728,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2402,Z3710⟩,⟨⟨Z515,(R (R Z5502 u63 63) u127 127),Z515,Z515⟩,⟨Z1773,Z6866,Z1773,Z1773⟩,Z2659,(R Z4010 u76 76)⟩,⟨⟨Z804,(R Z5705 u120 120),Z804,Z804⟩,⟨(R u7 Z1995 7),(R Z7398 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2876 u120 120) u127 127),(R Z4745 u76 76)⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z5805,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2238,Z7663,Z2238,Z2238⟩,(R (R Z3315 u120 120) u127 127),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4999 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),(R (R Z5846 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2258,Z7813,Z2258,Z2258⟩,Z3427⟩,⟨⟨(R u71 Z327 71),Z5275,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z1663 1),Z6786,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u104 Z2491 104),Z3778⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1827,Z6978,Z1827,Z1827⟩,Z2680,Z4330⟩,⟨⟨Z943,(R (R Z5737 u63 63) u127 127),Z943,Z943⟩,⟨(R (R u104 Z2080 104) u120 120),Z7484,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5028 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5866 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2285,Z3521⟩,⟨⟨(R u71 Z365 71),Z5301,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1723,Z6809,Z1723,Z1723⟩,Z2560,Z3829⟩,⟨⟨(R u7 Z713 7),(R Z5660 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 Z1857 104),(R Z7203 u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4585 u63 63) u127 127)⟩,⟨⟨(R u20 Z986 20),(R Z5757 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2136,(R Z7520 u82 82),Z2136,Z2136⟩,(R Z3069 u127 127),(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u92 Z1376 92),Z6509,(R u92 Z1376 92),(R u92 Z1376 92)⟩,(R u62 Z2362 62),Z3645⟩,⟨⟨(R u74 Z473 74),Z5467,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1755,Z6833,Z1755,Z1755⟩,Z2623,Z3873⟩,⟨⟨Z758,Z5691,Z758,Z758⟩,⟨(R u104 Z1953 104),Z7246,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u126 Z2815 126),(R Z4682 u120 120)⟩,⟨⟨Z1079,(R (R Z5778 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2198,Z7608,Z2198,Z2198⟩,(R u62 Z3182 62),(R (R Z4891 u76 76) u120 120)⟩⟩,⟨⟨⟨Z291,(R Z5254 u117 117),Z291,Z291⟩,⟨(R u93 Z1581 93),Z6753,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2432,Z3716⟩,⟨⟨Z538,(R (R Z5508 u63 63) u127 127),Z538,Z538⟩,⟨Z1794,Z6872,Z1794,Z1794⟩,Z2663,(R Z4042 u76 76)⟩,⟨⟨(R Z809 u76 76),Z5710,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7409 u82 82),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R Z2899 u40 40) u64 64),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z5814 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z7708,Z2242,Z2242⟩,Z3325,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4979,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,Z7727,Z2247,Z2247⟩,Z3372⟩,⟨⟨Z297,(R Z5260 u109 109),Z297,Z297⟩,⟨Z1606,Z6761,Z1606,Z1606⟩,(R Z2452 u127 127),Z3737⟩,⟨⟨Z551,(R (R Z5597 u63 63) u127 127),Z551,Z551⟩,⟨Z1808,Z6883,Z1808,Z1808⟩,Z2668,Z4062⟩,⟨⟨(R u1 Z827 1),(R (R Z5716 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2023 71),Z7440,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2939 57),(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5009 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1189 20),(R (R Z5852 u63 63) u127 127),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2263,Z7828,Z2263,Z2263⟩,Z3454⟩,⟨⟨(R u71 Z332 71),Z5283,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1689 65),(R Z6794 u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2503,Z3787⟩,⟨⟨(R Z675 u10 10),(R (R Z5637 u63 63) u127 127),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1838,Z7012,Z1838,Z1838⟩,(R u20 Z2685 20),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R Z966 u84 84),(R Z5743 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2089 57),(R Z7494 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3020 57),(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1341,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1341,Z1341⟩,(R Z2294 u76 76),Z3598⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1734,Z6815,Z1734,Z1734⟩,Z2587,Z3839⟩,⟨⟨(R u7 Z723 7),(R Z5668 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z7216,Z1871,Z1871⟩,Z2772,(R Z4610 u120 120)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5764 u109 109) u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z2162 u10 10),(R Z7550 u82 82),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R Z3097 u28 28) u64 64),(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5214 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),Z6716,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,(R u126 Z2386 126),Z3658⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1761,Z6852,Z1761,Z1761⟩,Z2642,Z3878⟩,⟨⟨Z777,(R (R Z5697 u63 63) u127 127),Z777,Z777⟩,⟨(R u104 Z1966 104),Z7270,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2826,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨Z1093,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1093,Z1093⟩,⟨Z2217,Z7627,Z2217,Z2217⟩,(R u126 Z3201 126),(R (R (R Z4898 u76 76) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4986,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2251,Z7792,Z2251,Z2251⟩,Z3385⟩,⟨⟨(R u71 Z319 71),(R Z5265 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6768,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2477 u64 64),Z3757⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z5613 u117 117),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1816,Z6913,Z1816,Z1816⟩,Z2672,Z4206⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R Z5725 u109 109),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨(R u104 Z2067 104),Z7461,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u57 Z2943 57),(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5017 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1199 20),(R (R Z5857 u117 117) u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2271,Z7850,Z2271,Z2271⟩,Z3471⟩,⟨⟨(R u7 Z337 7),(R (R Z5289 u109 109) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1700 65),(R Z6800 u82 82),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2518 57),Z3805⟩,⟨⟨(R u74 Z683 74),(R Z5648 u117 117),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1844 u40 40),Z7189,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2700,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R u20 Z973 20),(R Z5748 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 Z2102 57),(R Z7500 u82 82),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3034 57),(R (R (R Z4848 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5039 u120 120),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z1362 u28 28),Z6023,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2320,Z3616⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5436,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1744,Z6822,Z1744,Z1744⟩,(R (R Z2608 u82 82) u122 122),Z3860⟩,⟨⟨(R u71 Z740 71),Z5673,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1921 u109 109) u117 117),Z7224,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u62 Z2781 62),(R Z4642 u109 109)⟩,⟨⟨(R u93 Z1051 93),Z5769,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u74 Z2175 74),(R Z7565 u82 82),(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R u92 Z3115 92),(R (R Z4881 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5240,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z6720,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R u126 Z2393 126),Z3677⟩,⟨⟨Z499,Z5497,Z499,Z499⟩,⟨Z1765,Z6861,Z1765,Z1765⟩,Z2647,Z3951⟩,⟨⟨Z794,(R (R Z5702 u117 117) u120 120),Z794,Z794⟩,⟨(R u7 Z1990 7),Z7292,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z1106,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1106,Z1106⟩,⟨Z2232,Z7632,Z2232,Z2232⟩,(R u126 Z3302 126),(R (R (R (R Z4902 u63 63) u76 76) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4991,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2255,Z7804,Z2255,Z2255⟩,Z3403⟩,⟨⟨(R u71 Z324 71),Z5270,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 Z1649 92),Z6782,(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R u104 Z2485 104),Z3763⟩,⟨⟨Z599,Z5623,Z599,Z599⟩,⟨Z1821,(R Z6957 u82 82),Z1821,Z1821⟩,Z2677,Z4246⟩,⟨⟨(R Z889 u26 26),(R Z5730 u109 109),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R u104 Z2077 104) u120 120),Z7471,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,(R u121 Z2955 121),(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5022,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1222,(R (R Z5862 u63 63) u127 127),Z1222,Z1222⟩,Z2279,Z3509⟩,⟨⟨(R u71 Z361 71),(R (R Z5297 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1706,(R Z6805 u82 82),Z1706,Z1706⟩,(R u121 Z2547 121),Z3826⟩,⟨⟨(R Z702 u94 94),(R (R Z5652 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u104 Z1850 104),Z7199,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R (R Z2715 u84 84) u120 120),Z4554⟩,⟨⟨(R u20 Z980 20),(R (R Z5752 u63 63) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2123 121),(R Z7515 u82 82),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3058 121),(R Z4859 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5048 u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u92 Z1373 92),Z6307,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u62 Z2356 62),Z3632⟩,⟨⟨(R u65 Z428 65),(R (R Z5453 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1752,Z6830,Z1752,Z1752⟩,Z2613,Z3864⟩,⟨⟨(R u71 Z748 71),(R Z5680 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1931,Z7241,Z1931,Z1931⟩,(R u62 Z2789 62),(R Z4662 u120 120)⟩,⟨⟨Z1076,(R (R Z5773 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2189,Z7584,Z2189,Z2189⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4886 u76 76) u120 120)⟩⟩,⟨⟨⟨Z269,(R (R Z5246 u63 63) u127 127),Z269,Z269⟩,⟨(R (R Z1521 u26 26) u29 29),Z6729,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,Z2405,Z3712⟩,⟨⟨Z518,(R (R (R Z5505 u63 63) u117 117) u127 127),Z518,Z518⟩,⟨Z1787,Z6867,Z1787,Z1787⟩,Z2660,(R Z4014 u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5706 u63 63) u120 120) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1997 7),(R Z7400 u82 82),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2877 u117 117) u127 127),(R Z4746 u76 76)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5806 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2239,Z7665,Z2239,Z2239⟩,Z3317,(R Z4929 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5000,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R (R Z5847 u117 117) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2259,Z7815,Z2259,Z2259⟩,Z3430⟩,⟨⟨(R u71 Z328 71),(R (R Z5276 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z1666 1),Z6789,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u104 Z2495 104),Z3780⟩,⟨⟨(R u93 Z637 93),Z5632,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1828,Z6980,Z1828,Z1828⟩,(R u20 Z2681 20),(R Z4338 u109 109)⟩,⟨⟨Z956,(R Z5739 u117 117),Z956,Z956⟩,⟨(R (R u104 Z2081 104) u120 120),Z7486,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5029 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5867 u63 63) u120 120) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R Z2290 u76 76),Z3531⟩,⟨⟨(R u71 Z366 71),(R (R Z5302 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1724,Z6810,Z1724,Z1724⟩,Z2581,Z3830⟩,⟨⟨(R u7 Z714 7),Z5661,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1861 104),(R Z7204 u82 82),(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2735,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u20 Z989 20),(R Z5758 u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2157,(R Z7521 u82 82),Z2157,Z2157⟩,Z3071,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5054 u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1393 u89 89),Z6617,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u62 Z2364 62),Z3647⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5471,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1757,Z6835,Z1757,Z1757⟩,Z2632,Z3874⟩,⟨⟨Z765,(R (R Z5692 u63 63) u127 127),Z765,Z765⟩,⟨(R u104 Z1961 104),Z7261,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u126 Z2816 126),Z4686⟩,⟨⟨Z1081,(R Z5780 u120 120),Z1081,Z1081⟩,⟨Z2204,Z7609,Z2204,Z2204⟩,(R u62 Z3191 62),(R Z4892 u76 76)⟩⟩,⟨⟨⟨Z293,(R Z5255 u120 120),Z293,Z293⟩,⟨(R u93 Z1582 93),Z6755,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2448 u109 109) u127 127),Z3719⟩,⟨⟨(R Z540 u76 76),Z5588,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1796,Z6878,Z1796,Z1796⟩,Z2664,(R (R (R Z4045 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z810 u76 76),Z5711,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7412,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R Z2900 u64 64),(R Z4771 u76 76)⟩,⟨⟨(R u7 Z1135 7),(R (R (R Z5815 u63 63) u120 120) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,Z7709,Z2243,Z2243⟩,Z3326,(R (R Z4936 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4981,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),(R (R Z5825 u109 109) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,Z7728,Z2248,Z2248⟩,Z3375⟩,⟨⟨Z298,Z5261,Z298,Z298⟩,⟨(R (R Z1628 u28 28) u64 64),Z6762,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R (R Z2453 u109 109) u127 127),Z3738⟩,⟨⟨Z553,(R (R Z5607 u63 63) u127 127),Z553,Z553⟩,⟨Z1813,(R Z6903 u82 82),Z1813,Z1813⟩,Z2669,Z4074⟩,⟨⟨(R u65 Z849 65),(R Z5717 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z2057 104),Z7441,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u57 Z2940 57),(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5010,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1193 20),(R Z5854 u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2267,Z7830,Z2267,Z2267⟩,Z3456⟩,⟨⟨(R u71 Z333 71),(R (R Z5284 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1694 65),(R Z6795 u82 82),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2507,Z3789⟩,⟨⟨(R Z677 u10 10),(R Z5640 u120 120),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R Z1839 u40 40),Z7032,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u20 Z2686 20),Z4470⟩,⟨⟨(R Z967 u84 84),(R Z5744 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2093 57),(R Z7495 u82 82),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3021 57),(R Z4840 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5036,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1355,(R (R (R Z5872 u63 63) u120 120) u127 127),Z1355,Z1355⟩,Z2310,Z3603⟩,⟨⟨(R u1 Z398 1),(R Z5310 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1740,Z6816,Z1740,Z1740⟩,Z2589,Z3854⟩,⟨⟨(R u71 Z733 71),(R Z5669 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1874,Z7219,Z1874,Z1874⟩,(R u62 Z2774 62),Z4614⟩,⟨⟨Z1023,(R Z5766 u109 109),Z1023,Z1023⟩,⟨(R u74 Z2166 74),(R Z7553 u82 82),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u92 Z3104 92),(R (R Z4873 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5219 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1487 93),(R Z6717 u82 82),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u126 Z2388 126),Z3665⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5492,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1762,Z6856,Z1762,Z1762⟩,Z2643,Z3879⟩,⟨⟨Z783,(R Z5699 u120 120),Z783,Z783⟩,⟨Z1968,Z7275,Z1968,Z1968⟩,Z2828,(R Z4722 u120 120)⟩,⟨⟨Z1098,(R Z5786 u120 120),Z1098,Z1098⟩,⟨Z2223,Z7628,Z2223,Z2223⟩,(R u126 Z3202 126),(R (R Z4899 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4988 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),(R (R Z5833 u109 109) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2252,Z7799,Z2252,Z2252⟩,Z3386⟩,⟨⟨(R u71 Z320 71),Z5266,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1637 92),Z6771,(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R (R Z2478 u40 40) u64 64),Z3759⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z5615,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1817,Z6915,Z1817,Z1817⟩,(R u20 Z2673 20),Z4214⟩,⟨⟨(R u20 Z868 20),(R Z5726 u109 109),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u104 Z2069 104),Z7464,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u57 Z2945 57),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5018 u120 120),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u20 Z1200 20),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2273,Z7851,Z2273,Z2273⟩,Z3472⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1701 65),(R Z6802 u82 82),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2535 121),Z3806⟩,⟨⟨(R u74 Z685 74),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u104 Z1845 104),Z7191,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2706,Z4514⟩,⟨⟨(R u20 Z974 20),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u121 Z2112 121),(R Z7508 u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3046 121),(R (R Z4856 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5040,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1364 u28 28),Z6035,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2348,Z3618⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5442 u63 63) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1746,Z6825,Z1746,Z1746⟩,(R (R Z2610 u82 82) u122 122),Z3861⟩,⟨⟨(R u71 Z742 71),(R Z5676 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1922 u109 109) u117 117),Z7225,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u62 Z2783 62),(R (R (R Z4645 u63 63) u109 109) u127 127)⟩,⟨⟨(R u93 Z1054 93),(R Z5770 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u74 Z2177 74),(R Z7566 u82 82),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u92 Z3116 92),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127)⟩⟩,⟨⟨⟨Z247,Z5241,Z247,Z247⟩,⟨(R u62 Z1515 62),Z6724,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u126 Z2394 126),Z3707⟩,⟨⟨Z503,(R (R Z5498 u63 63) u127 127),Z503,Z503⟩,⟨Z1767,Z6863,Z1767,Z1767⟩,Z2648,(R Z3959 u117 117)⟩,⟨⟨Z799,(R Z5703 u117 117),Z799,Z799⟩,⟨(R u7 Z1992 7),(R Z7312 u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2874 u117 117) u120 120),(R Z4734 u76 76)⟩,⟨⟨Z1112,Z5800,Z1112,Z1112⟩,⟨Z2236,Z7639,Z2236,Z2236⟩,(R u126 Z3303 126),(R (R (R Z4903 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4994 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R Z5840 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,Z7806,Z2256,Z2256⟩,Z3422⟩,⟨⟨(R u71 Z325 71),(R Z5273 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 Z1650 92),Z6784,(R u92 Z1650 92),(R u92 Z1650 92)⟩,(R u104 Z2488 104),Z3764⟩,⟨⟨(R Z625 u29 29),(R (R Z5624 u63 63) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1822,Z6967,Z1822,Z1822⟩,Z2678,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨Z917,(R (R (R Z5731 u63 63) u109 109) u127 127),Z917,Z917⟩,⟨(R u104 Z2078 104),Z7472,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u121 Z2956 121),(R Z4829 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5025 u117 117),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1229 u84 84),(R (R Z5863 u117 117) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2280,Z3512⟩,⟨⟨(R u71 Z363 71),(R Z5299 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1712,Z6806,Z1712,Z1712⟩,(R u121 Z2548 121),Z3827⟩,⟨⟨(R u7 Z707 7),(R Z5655 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1855 104),Z7200,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R Z2716 u84 84),Z4566⟩,⟨⟨(R u20 Z982 20),Z5754,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2125 121),(R Z7516 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3059 121),(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5050 u63 63) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u92 Z1374 92),Z6335,(R u92 Z1374 92),(R u92 Z1374 92)⟩,(R u62 Z2358 62),Z3642⟩,⟨⟨(R u65 Z431 65),Z5462,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1753,Z6831,Z1753,Z1753⟩,Z2619,Z3866⟩,⟨⟨(R u71 Z749 71),(R (R Z5684 u109 109) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1945 u40 40),Z7244,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u62 Z2790 62),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z1077,(R Z5776 u120 120),Z1077,Z1077⟩,⟨Z2194,Z7586,Z2194,Z2194⟩,(R u62 (R u57 Z3130 57) 62),(R Z4887 u76 76)⟩⟩,⟨⟨⟨Z270,Z5248,Z270,Z270⟩,⟨Z1553,(R Z6750 u82 82),Z1553,Z1553⟩,Z2408,Z3713⟩,⟨⟨Z519,(R Z5506 u120 120),Z519,Z519⟩,⟨Z1791,Z6870,Z1791,Z1791⟩,Z2661,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨(R Z806 u76 76),(R (R Z5707 u63 63) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7407 u82 82),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z2885,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z5810 u63 63) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2240,Z7671,Z2240,Z2240⟩,Z3319,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5001 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1182,Z1182⟩,⟨Z2260,Z7817,Z2260,Z2260⟩,Z3437⟩,⟨⟨(R u71 Z329 71),Z5278,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1672 1),Z6790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u104 Z2497 104),Z3782⟩,⟨⟨(R Z647 u109 109),Z5633,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1832,Z6988,Z1832,Z1832⟩,(R u20 Z2682 20),Z4362⟩,⟨⟨Z958,(R Z5740 u120 120),Z958,Z958⟩,⟨(R (R u104 Z2082 104) u120 120),Z7487,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4835 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5030 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5868 u63 63) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2291 u76 76),Z3534⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5306 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1726,Z6811,Z1726,Z1726⟩,Z2582,Z3831⟩,⟨⟨(R u7 Z716 7),(R (R Z5662 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1862 104),(R Z7207 u82 82),(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2740,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5759,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z2159 u10 10),(R Z7539 u82 82),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3092 u64 64),(R (R Z4865 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5055 u63 63) u120 120) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z6619,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,(R u62 Z2365 62),Z3651⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z5472 u63 63) u127 127),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1758,Z6836,Z1758,Z1758⟩,Z2635,Z3875⟩,⟨⟨Z770,Z5693,Z770,Z770⟩,⟨(R u104 Z1962 104),Z7265,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u126 Z2818 126),(R Z4698 u120 120)⟩,⟨⟨Z1082,(R (R Z5782 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2207,Z7614,Z2207,Z2207⟩,(R u62 Z3192 62),(R (R (R Z4893 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z294,Z5256,Z294,Z294⟩,⟨(R u93 Z1590 93),Z6756,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2449 u109 109),Z3725⟩,⟨⟨(R Z541 u76 76),Z5591,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1797,Z6879,Z1797,Z1797⟩,Z2665,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨Z811,(R Z5713 u117 117),Z811,Z811⟩,⟨(R u71 Z2016 71),Z7419,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2902 u40 40) u64 64),(R Z4772 u76 76)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2244,Z7714,Z2244,Z2244⟩,Z3335,(R Z4963 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22617 ok22617)
