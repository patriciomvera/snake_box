import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s26169 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1080958476085461003) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651620) (lf 1035922479140782124) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761367) (lf 8855491107652069310536) (lf 1761367) (lf 1761367)) (node (lf 991349) (lf 7674611231267590848538) (lf 991349) (lf 991349))) (node (node (lf 253969) (lf 1008923970718318603) (lf 253969) (lf 253969)) (node (lf 30239992635415) (lf 8043645207327418089526) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 8634058128869695373398) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 15570813112) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1053928081825677340) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 1008916274136809530) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382426148) (lf 999883787524096026) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3506491)) (node (node (lf 14966579355) (lf 1035927976698888232) (lf 14966579355) (lf 14966579355)) (node (lf 1695823) (lf 9150539929242110165056) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 828753600028393480) (lf 15906726117) (lf 15906726117)) (lf 3441009))) (node (node (node (lf 872488965) (lf 116557561364538) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 131955757547606) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 127554489204772) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 1053967666459263076) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184567) (lf 119858981978166) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338079) (lf 9150612001129799385178) (lf 6510338079) (lf 6510338079)) (node (lf 3326221) (lf 127557309022288) (lf 3326221) (lf 3326221))) (node (node (lf 1220745) (lf 7896107269240841109532) (lf 1220745) (lf 1220745)) (node (lf 1026930679425286276) (lf 1008922871206674490) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 138004279902246) (lf 131407277777063) (lf 131407277777063)) (lf 3195211)) (node (node (lf 15101075601) (lf 1035933474257109032) (lf 15101075601) (lf 15101075601)) (node (lf 16040845519) (lf 8634085138372831739968) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090799) (lf 127555697967112) (lf 132507192090799) (lf 132507192090799)) (lf 3375485))) (node (node (node (lf 73735) (lf 1053947873035026443) (lf 73735) (lf 73735)) (node (lf 35737416572945) (lf 136350985551916) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709622493385) (lf 136354743648356) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056427) (lf 828759099599880230) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 981870486713860124) (lf 1204243) (lf 1204243)) (node (lf 864796144030826654) (lf 8412679167994082541622) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018385) (lf 9150639029324633423974) (lf 53332690018385) (lf 53332690018385)) (lf 3162395)) (node (node (lf 120407060603027) (lf 7896161312436369653788) (lf 120407060603027) (lf 120407060603027)) (node (lf 1646665) (lf 1117015860944044090) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 972874284387729456) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440987)) (node (node (lf 56628540153895) (lf 981902372551442472) (lf 56628540153895) (lf 56628540153895)) (node (lf 1080987069898621072) (lf 131954818023496) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419363561) (lf 828753600296828940) (lf 141303419363561) (lf 141303419363561)) (lf 819740897712504843))) (node (node (node (lf 614411) (lf 15301959780) (lf 614411) (lf 614411)) (node (lf 8855301943827497320592) (lf 9150593961442522431532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12765570287955625001034) (lf 8855419056655101018196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 25636487262) (lf 127555698245674) (lf 25636487262) (lf 25636487262))) (node (node (lf 1243039678052057092) (lf 8855211860285916020764) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526449) (lf 9150639002936354357302) (lf 12953526449) (lf 12953526449)) (node (lf 7181475939) (lf 138001461182484) (lf 7181475939) (lf 7181475939)) (lf 3195179)) (node (node (lf 14832345243) (lf 8634085118581622439964) (lf 14832345243) (lf 14832345243)) (node (lf 114912455598217) (lf 9150485886046581620800) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962027) (lf 15570813045) (lf 131407411962027) (lf 131407411962027)) (lf 3539301)) (node (node (lf 58827831861283) (lf 1080992560946429992) (lf 58827831861283) (lf 58827831861283)) (node (lf 51132995625029) (lf 8265123239698251857992) (lf 51132995625029) (lf 51132995625029)) (node (lf 974931) (lf 999903580276899852) (lf 974931) (lf 974931)) (lf 116553870016523)))) (node (node (node (node (lf 1138821) (lf 864791188308672523) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 7379562415175108132908) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104419557713788950) (lf 119860995244116) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 991351) (lf 8781415875692177211418) (lf 991351) (lf 991351))) (node (node (lf 1187979) (lf 1117010363385823243) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 109963377180726) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820701) (lf 8634085150467459645526) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 127556503666756) (lf 3547567) (lf 3547567))) (node (node (lf 10256777031044682629126) (lf 105563585773596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042021381) (lf 1117002666804314170) (lf 55531042021381) (lf 55531042021381)) (node (lf 1062977070778040516) (lf 138000520839204) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3408193)) (node (node (lf 15100797085) (lf 119852807700520) (lf 15100797085) (lf 15100797085)) (node (lf 6375989323) (lf 8486466149786613104704) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 7231889363602151653384) (lf 15906676909) (lf 15906676909)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 136347495383051) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 8412616112101741101100) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 126458467762266) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 101166881308708) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 1053968765970890854) (lf 5435957257) (lf 5435957257)) (node (lf 2039993) (lf 128655075131446) (lf 2039993) (lf 2039993)) (node (lf 123710025195735) (lf 9150639022727563657306) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260687) (lf 1044953873959813188) (lf 3260687) (lf 3260687))) (node (node (lf 14563844233) (lf 8486403079600620503068) (lf 14563844233) (lf 14563844233)) (node (lf 13893181635) (lf 1008923970718318650) (lf 13893181635) (lf 13893181635)) (node (lf 132506789404901) (lf 1130514568553513002) (lf 132506789404901) (lf 132506789404901)) (lf 3342673)) (node (node (lf 2886000675) (lf 14227767336) (lf 2886000675) (lf 2886000675)) (node (lf 12396644407632502259728) (lf 9150611986836148224064) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1080995317913796782) (lf 1044949471886704648) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3473789))) (node (node (node (lf 40134926016521) (lf 13422362635) (lf 40134926016521) (lf 40134926016521)) (node (lf 91882494649641645491191824) (lf 8634031084182186917932) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564368585) (lf 136355548954736) (lf 14564368585) (lf 14564368585)) (node (lf 892989) (lf 909828290939273254) (lf 892989) (lf 892989))) (node (node (lf 5570224147) (lf 1116978477548240924) (lf 5570224147) (lf 5570224147)) (node (lf 864796144030826654) (lf 8412697182392592056374) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401323098192) (lf 1130494775062216712) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375389)) (node (node (lf 981870491076804746) (lf 8486457122796149047324) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 48933703852041) (lf 1117019159478976570) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030211084331) (lf 12752191605) (lf 61030211084331) (lf 61030211084331)) (lf 3277151)) (node (node (lf 100067236438178) (lf 1026940568519524392) (lf 100067236438178) (lf 100067236438178)) (node (lf 5704933443) (lf 8265096218100487585864) (lf 5704933443) (lf 5704933443)) (node (lf 132507057856721) (lf 7969759128750899150860) (lf 132507057856721) (lf 132507057856721)) (lf 10470121500))) (node (node (node (lf 1663115) (lf 16107044875) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 9150638997438796218412) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287405265141786) (lf 8634085149367948017748) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248952545) (lf 972881984928546864) (lf 17248952545) (lf 17248952545))) (node (node (lf 117108525670547) (lf 7379517370382741323804) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033730115) (lf 954868679756480570) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 138001058545686) (lf 15504023779) (lf 15504023779)) (lf 3391789)) (node (node (lf 14832345229) (lf 9150638988642703196188) (lf 14832345229) (lf 14832345229)) (node (lf 8560262142083443753096) (lf 123158187999296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234498218) (lf 1130525565817438282) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3539303)) (node (node (lf 783720904639398026) (lf 7084369473998944649260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132995510293) (lf 8855419050058031251528) (lf 51132995510293) (lf 51132995510293)) (node (lf 13651122103079349665842) (lf 8781623033578455236620) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 128652189450280)))) (node (node (node (node (lf 1204363) (lf 1008906378532012043) (lf 1204363) (lf 1204363)) (node (lf 129753983303820) (lf 8043645201829859950636) (lf 129753983303820) (lf 129753983303820)) (node (lf 14564384919) (lf 128657088397396) (lf 14564384919) (lf 14564384919)) (node (lf 974951) (lf 999900282681540634) (lf 974951) (lf 974951))) (node (node (lf 1302667) (lf 1053962166686400523) (lf 1302667) (lf 1302667)) (node (lf 135802102669479) (lf 8265042165009354391606) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 9150621006130030886998) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 127557308973136) (lf 3227913) (lf 3227913))) (node (node (lf 14429905047) (lf 8265006121918684200988) (lf 14429905047) (lf 14429905047)) (node (lf 125907571876035) (lf 15033172026) (lf 125907571876035) (lf 125907571876035)) (node (lf 129757943210180) (lf 1130496976098770982) (lf 129757943210180) (lf 129757943210180)) (lf 3522881)) (node (node (lf 1286289) (lf 131948912001064) (lf 1286289) (lf 1286289)) (node (lf 1712335) (lf 8265123235300205346880) (lf 1712335) (lf 1712335)) (node (lf 7584211047) (lf 7231916385199915925512) (lf 7584211047) (lf 7584211047)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 12885426187) (lf 4630814725) (lf 4630814725)) (node (lf 12819226791) (lf 116559775957036) (lf 12819226791) (lf 12819226791)) (node (lf 123709622509781) (lf 125359358771296) (lf 123709622509781) (lf 123709622509781)) (node (lf 206716307144792) (lf 12752191524) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 11879456909) (lf 1117024657037197323) (lf 11879456909) (lf 11879456909)) (node (lf 1414163272302936090) (lf 8043735279319965663286) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 8265145767599913156766) (lf 9150612004428334268512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227925)) (node (node (lf 14564139145) (lf 117658213859356) (lf 14564139145) (lf 14564139145)) (node (lf 15503909065) (lf 1117010363385823290) (lf 15503909065) (lf 15503909065)) (node (lf 132506789404873) (lf 138004279935018) (lf 132506789404873) (lf 132506789404873)) (lf 3424597)) (node (node (lf 12013887651) (lf 16107044904) (lf 12013887651) (lf 12013887651)) (node (lf 132505178595529) (lf 9150666030031676768320) (lf 132505178595529) (lf 132505178595529)) (node (lf 1076488969238724782) (lf 6272586616372495335436) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3383707))) (node (node (node (lf 9740205152082650513412) (lf 14228217940) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132504104607919) (lf 8265105209906579554348) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950553) (lf 8486466160781729382484) (lf 16711950553) (lf 16711950553)) (node (lf 2056429) (lf 127555698212902) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 7379472334386467536924) (lf 12013756563) (lf 12013756563)) (node (lf 175926223011888) (lf 9150566945342316298294) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101305049) (lf 1130514566271811592) (lf 15101305049) (lf 15101305049)) (lf 3162407)) (node (node (lf 33537051025429) (lf 8043744272225569259548) (lf 33537051025429) (lf 33537051025429)) (node (lf 13490495625) (lf 7822320312737077985344) (lf 13490495625) (lf 13490495625)) (node (lf 13355938164705535475786) (lf 138003608961118) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3440993)) (node (node (lf 26940786663461) (lf 1117012562409111592) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698586323) (lf 8855392028460266979400) (lf 14698586323) (lf 14698586323)) (node (lf 9445818464107210014928) (lf 7969786150348663422988) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 1008892084880637963))) (node (node (node (lf 9887652990688889487364) (lf 981901276328181844) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388643) (lf 12214288438) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 8634103163766457532500) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 1044949474571059248) (lf 3187075) (lf 3187075))) (node (node (lf 14295474325) (lf 864776894657544220) (lf 14295474325) (lf 14295474325)) (node (lf 1614019) (lf 1026926274868150330) (lf 1614019) (lf 1614019)) (node (lf 15772475619) (lf 1130525562327777302) (lf 15772475619) (lf 15772475619)) (lf 3359031)) (node (node (lf 6375596059) (lf 11543085096) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 131954281152576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 1130534363252768862) (lf 1941613) (lf 1941613)) (lf 3457387)) (node (node (lf 1053937981793255562) (lf 8412535047308448284716) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102762974726248130400518164) (lf 8634085142770878251080) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023603) (lf 104465953882132) (lf 2023603) (lf 2023603)) (lf 819749693805658123)))) (node (node (node (node (lf 1597587) (lf 1080963975456096310) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 8633941012189639344172) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 123159664394326) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 7674755346455666966554) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 1026943867054456843) (lf 1695903) (lf 1695903)) (node (lf 9076653868811560468630) (lf 8855337975369133785142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 8855446081551400173658) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 130857454469230) (lf 3178765) (lf 3178765))) (node (node (lf 1237129) (lf 8855301932278463594524) (lf 1237129) (lf 1237129)) (node (lf 125907571875973) (lf 16107044922) (lf 125907571875973) (lf 125907571875973)) (node (lf 1612353544697692198) (lf 138001461329958) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3227973)) (node (node (lf 15101075613) (lf 954868679756480552) (lf 15101075613) (lf 15101075613)) (node (lf 14966972619) (lf 8855419045659984740416) (lf 14966972619) (lf 14966972619)) (node (lf 7449960527) (lf 104465953783816) (lf 7449960527) (lf 7449960527)) (lf 3506553))) (node (node (node (lf 10000375941) (lf 963875879145439243) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622121) (lf 125355869110316) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930391) (lf 136354475212896) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315186360) (lf 972888576092618788) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14026940553) (lf 864776894657396764) (lf 14026940553) (lf 14026940553)) (node (lf 4094124061) (lf 8855392018564662329398) (lf 4094124061) (lf 4094124061)) (node (lf 1004422578034032798) (lf 9150666047623862812768) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211543)) (node (node (lf 50031738724379) (lf 126454307012636) (lf 50031738724379) (lf 50031738724379)) (node (lf 126457663258818) (lf 1080983764853276730) (lf 126457663258818) (lf 126457663258818)) (node (lf 136904835899593) (lf 104465416757296) (lf 136904835899593) (lf 136904835899593)) (lf 3178841)) (node (node (lf 55528357437477) (lf 1008922871206674472) (lf 55528357437477) (lf 55528357437477)) (node (lf 1008921229322158224) (lf 123158724870216) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129722499121) (lf 1044919785340747788) (lf 62129722499121) (lf 62129722499121)) (lf 3506559))) (node (node (node (lf 1138699) (lf 14630871130) (lf 1138699) (lf 1138699)) (node (lf 132504104607889) (lf 8634058105779951190060) (lf 132504104607889) (lf 132504104607889)) (node (lf 52233044189211) (lf 8265123246295321624660) (lf 52233044189211) (lf 52233044189211)) (node (lf 140754267504860) (lf 855780697632538666) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 46731190509587) (lf 8043555121041219354652) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115691389105) (lf 9150593966940080570422) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821457) (lf 1130500272888872972) (lf 17248821457) (lf 17248821457)) (lf 3309863)) (node (node (lf 10478164998020038606860) (lf 8265123215508996046876) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15638143177) (lf 8412616123096857378880) (lf 15638143177) (lf 15638143177)) (node (lf 13355938164155175485482) (lf 138002266832970) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3391845)) (node (node (lf 1333091880732508196) (lf 1035953265466703912) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14430134467) (lf 8412679177889687191624) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464106941382832) (lf 882809989965053964) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 1080949679992307723))) (node (node (node (lf 702640716170477700) (lf 1080980466318344203) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12349489300) (lf 1116992771199549494) (lf 12349489300) (lf 12349489300)) (node (lf 9224362949183415074970) (lf 8855491114249139077204) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 111063426596938) (lf 3252619) (lf 3252619))) (node (node (lf 10537312389) (lf 963856087936090140) (lf 10537312389) (lf 10537312389)) (node (lf 1663171) (lf 13422362682) (lf 1663171) (lf 1663171)) (node (lf 15772442787) (lf 138001058578458) (lf 15772442787) (lf 15772442787)) (lf 3359035)) (node (node (lf 1564831) (lf 1008900880973791272) (lf 1564831) (lf 1564831)) (node (lf 1053955576127045770) (lf 8265096213702441074752) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194661) (lf 7231799291609604079624) (lf 7584194661) (lf 7584194661)) (lf 3309935)) (node (node (lf 59926672416811) (lf 954857684640153644) (lf 59926672416811) (lf 59926672416811)) (node (lf 990910679573217428) (lf 8634103157169387765832) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1859795) (lf 828753601236353050) (lf 1859795) (lf 1859795)) (lf 11543863340))))) (node (node (node (node (node (lf 548883) (lf 1116987273641295883) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651596) (lf 1053936877918699564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232775720983) (lf 9150639012831959007304) (lf 52232775720983) (lf 52232775720983)) (node (lf 958565) (lf 7969759136447480545306) (lf 958565) (lf 958565))) (node (node (lf 647199) (lf 1053959967663112203) (lf 647199) (lf 647199)) (node (lf 65424633159703) (lf 8412580088802280210486) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869853) (lf 9150566962934502342742) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 130854635896942) (lf 3326211) (lf 3326211))) (node (node (lf 47832446984211) (lf 1080949679992553500) (lf 47832446984211) (lf 47832446984211)) (node (lf 1613893) (lf 1026930672914726970) (lf 1613893) (lf 1613893)) (node (lf 13134604253569890156580) (lf 1130525562596212762) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3522875)) (node (node (lf 12819095703) (lf 1053942375476805672) (lf 12819095703) (lf 12819095703)) (node (lf 5436465227) (lf 8043744292016778559552) (lf 5436465227) (lf 5436465227)) (node (lf 15906726061) (lf 7231871349203642138632) (lf 15906726061) (lf 15906726061)) (lf 3457393))) (node (node (node (lf 1409359877) (lf 119852807700491) (lf 1409359877) (lf 1409359877)) (node (lf 11879702699) (lf 7896107278036934131756) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882121) (lf 136353804124246) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 104465013489700) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473613) (lf 1080989262411497483) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 123157516910646) (lf 16711622839) (lf 16711622839)) (node (lf 6376087639) (lf 8855473103149164445786) (lf 6376087639) (lf 6376087639)) (node (lf 3162383) (lf 127557845893208) (lf 3162383) (lf 3162383))) (node (node (lf 1515669) (lf 8043681221830785957916) (lf 1515669) (lf 1515669)) (node (lf 8412670170696942895236) (lf 1026937269984591930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1130500274902138922) (lf 16577798375) (lf 16577798375)) (lf 3244363)) (node (node (lf 1008911880251736208) (lf 1116998268757737512) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1712209) (lf 9150593972437638709312) (lf 1712209) (lf 1712209)) (node (lf 131407411994831) (lf 8191237149027105013768) (lf 131407411994831) (lf 131407411994831)) (lf 3391869))) (node (node (node (lf 188423) (lf 1080969471201902603) (lf 188423) (lf 188423)) (node (lf 62126769446953) (lf 7896161321232462676012) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930389) (lf 136354877866086) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056411) (lf 1044931881713664038) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 1008892084880736284) (lf 1543675923) (lf 1543675923)) (node (lf 105565935550638) (lf 8486466144289054965814) (lf 105565935550638) (lf 105565935550638)) (node (lf 12986944728738600517712) (lf 9150666050922397696102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195163)) (node (node (lf 711654513434574986) (lf 8043735265026314502172) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 48933703852101) (lf 1035953265466703930) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117024664621465800) (lf 1130525564072607792) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3490139)) (node (node (lf 88858040197222780681601030) (lf 1008923970718318632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 136352864600136) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 828755799320117260) (lf 132507192074449) (lf 132507192074449)) (lf 819740903416971292))) (node (node (node (lf 1155211) (lf 15435874315) (lf 1155211) (lf 1155211)) (node (lf 1080969475564880016) (lf 9150611975841031946284) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12765570287955625000986) (lf 9150566961834990714964) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018097) (lf 104465954111536) (lf 17249018097) (lf 17249018097))) (node (node (lf 1220755) (lf 9150359765465805717532) (lf 1220755) (lf 1220755)) (node (lf 17248559281) (lf 9150666024534118629430) (lf 17248559281) (lf 17248559281)) (node (lf 6778806339) (lf 1130494776001740822) (lf 6778806339) (lf 6778806339)) (lf 3244331)) (node (node (lf 86322065875085) (lf 8634103132980131954716) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107668906181) (lf 116561118134336) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407411765419) (lf 16846225598) (lf 131407411765419) (lf 131407411765419)) (lf 3359079)) (node (node (lf 90068884478223274941366282) (lf 1117021358502264872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076869) (lf 8412697192288196706376) (lf 51133264076869) (lf 51133264076869)) (node (lf 811091) (lf 1044946173620207628) (lf 811091) (lf 811091)) (lf 119852807553035)))) (node (node (node (node (lf 1204357) (lf 900819985864507399) (lf 1204357) (lf 1204357)) (node (lf 96768634470540) (lf 105564659515436) (lf 96768634470540) (lf 96768634470540)) (node (lf 14564384979) (lf 123159530176596) (lf 14564384979) (lf 14564384979)) (node (lf 8121147495) (lf 8191147086930162090010) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 1008926169741606923) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 7822320307239519846454) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 8855446079352376918102) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 127556906319946) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 7822284264148849655836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953868501719538221060) (lf 14227767354) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 129757943210210) (lf 16845881380) (lf 129757943210210) (lf 129757943210210)) (lf 3440961)) (node (node (lf 1581215) (lf 123151745237032) (lf 1581215) (lf 1581215)) (node (lf 7449731147) (lf 8634040102376557953088) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 7674611221371986198536) (lf 1957999) (lf 1957999)) (lf 3424627))) (node (node (node (lf 2483134469) (lf 136348770959418) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 8633977040986658373676) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 128657491050586) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988264583256) (lf 104465416192036) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436219409) (lf 1080990363735162982) (lf 5436219409) (lf 5436219409)) (node (lf 16711688377) (lf 131953610063926) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099727) (lf 9150666044325327929434) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293455) (lf 1044953874765119568) (lf 3293455) (lf 3293455))) (node (node (lf 1515657) (lf 8855337961075482624028) (lf 1515657) (lf 1515657)) (node (lf 14430052547) (lf 1026938369496236090) (lf 14430052547) (lf 14430052547)) (node (lf 136904835916005) (lf 1130517867088445482) (lf 136904835916005) (lf 136904835916005)) (lf 3342675)) (node (node (lf 11476983971) (lf 14630469672) (lf 11476983971) (lf 11476983971)) (node (lf 12396716465226540187664) (lf 8634112159970596012096) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8855513644349823500462) (lf 1044953869933281288) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506557))) (node (node (node (lf 9740061023700435124228) (lf 954873081494143048) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91882494649641645491159056) (lf 8855392013067104190508) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711885013) (lf 8043744303011894837332) (lf 16711885013) (lf 16711885013)) (node (lf 761917) (lf 936849888703545382) (lf 761917) (lf 761917))) (node (node (lf 5570256915) (lf 6715389547731715719196) (lf 5570256915) (lf 5570256915)) (node (lf 105015575691422) (lf 8486484158687564480566) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321437) (lf 1130496974085505032) (lf 15101321437) (lf 15101321437)) (lf 3490077)) (node (node (lf 981871590588432522) (lf 8634031075386093895708) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14027399365) (lf 1117021358502264890) (lf 14027399365) (lf 14027399365)) (node (lf 59930565173291) (lf 16845881528) (lf 59930565173291) (lf 59930565173291)) (lf 3318163)) (node (node (lf 126455515504802) (lf 1035947767908483112) (lf 126455515504802) (lf 126455515504802)) (node (lf 6107619411) (lf 8412670170690432434248) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314385) (lf 1044928581433901068) (lf 141303419314385) (lf 141303419314385)) (lf 954848888546885643))) (node (node (node (lf 1155085) (lf 16643981323) (lf 1155085) (lf 1155085)) (node (lf 1499315) (lf 9150666019036560490540) (lf 1499315) (lf 1499315)) (node (lf 121510733373595) (lf 8855446078252865290324) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248952513) (lf 7674728336952530599984) (lf 17248952513) (lf 17248952513))) (node (node (lf 14295408787) (lf 100066027552796) (lf 14295408787) (lf 14295408787)) (node (lf 5570601027) (lf 963875879145439290) (lf 5570601027) (lf 5570601027)) (node (lf 15772459235) (lf 138001461198870) (lf 15772459235) (lf 15772459235)) (lf 3457325)) (node (node (lf 990878240020267148) (lf 9150666010240467468316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 125357211287616) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1130534361910591562) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359083)) (node (node (lf 8633859947400709554314) (lf 7379517379178834346028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400632900) (lf 9150566955237920948296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056439) (lf 1071984264059142156) (lf 2056439) (lf 2056439)) (lf 131950724382760)))) (node (node (node (node (lf 1335435) (lf 1026920779927552054) (lf 1335435) (lf 1335435)) (node (lf 129754184654988) (lf 8265006130714777223212) (lf 129754184654988) (lf 129754184654988)) (node (lf 14967038103) (lf 131955623329876) (lf 14967038103) (lf 14967038103)) (node (lf 974935) (lf 127555698114586) (lf 974935) (lf 974935))) (node (node (lf 1433739) (lf 1053962168901124186) (lf 1433739) (lf 1433739)) (node (lf 105015642742935) (lf 8412616117599299239990) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 9150639020528540401750) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 999917876880851032) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 8412580074508629049372) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377182403) (lf 15301640250) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1130500274633703462) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 1581213) (lf 136347495383080) (lf 1581213) (lf 1581213)) (node (lf 14966989007) (lf 8412697187890150195264) (lf 14966989007) (lf 14966989007)) (node (lf 7584211023) (lf 7674638242969750470664) (lf 7584211023) (lf 7584211023)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 12886040640) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 117659287601196) (lf 16040452263) (lf 16040452263)) (node (lf 119311441764553) (lf 126458870415456) (lf 119311441764553) (lf 119311441764553)) (node (lf 141303956185305) (lf 15570763812) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14026940557) (lf 1117024658312331376) (lf 14026940557) (lf 14026940557)) (node (lf 1414162721943142426) (lf 8265096208204882935862) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708973726) (lf 8855473106447699329120) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3277077)) (node (node (lf 972878684649324680) (lf 119857237147676) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15503909059) (lf 1026940568519524410) (lf 15503909059) (lf 15503909059)) (node (lf 136904835915977) (lf 1130534359763107882) (lf 136904835915977) (lf 136904835915977)) (lf 3490133)) (node (node (lf 15235113123) (lf 16643981352) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353737) (lf 116561655005256) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 855768600991186956) (lf 1974385) (lf 1974385)) (lf 3408255))) (node (node (node (lf 9740205152083120300038) (lf 14362001419) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 106114751766673) (lf 8265123224305089069100) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885001) (lf 8634040113371674230868) (lf 16711885001) (lf 16711885001)) (node (lf 2105581) (lf 1071957877524906022) (lf 2105581) (lf 2105581))) (node (node (lf 14161240211) (lf 94568469331996) (lf 14161240211) (lf 14161240211)) (node (lf 21475369020) (lf 8412724203990356328502) (lf 21475369020) (lf 21475369020)) (node (lf 15101305041) (lf 1130488178260787212) (lf 15101305041) (lf 15101305041)) (lf 3211559)) (node (node (lf 33537050976269) (lf 8265105201110486532124) (lf 33537050976269) (lf 33537050976269)) (node (lf 14564335817) (lf 7896107289032050409536) (lf 14564335817) (lf 14564335817)) (node (lf 13355938164705535475754) (lf 16846225592) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3490145)) (node (node (lf 22542605918217) (lf 1035951066443415592) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 9150539933640156676168) (lf 14295916739) (lf 14295916739)) (node (lf 9445818464107210014896) (lf 1044931879968833548) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1026906483658555403))) (node (node (node (lf 95118293082253) (lf 1026937269984591883) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 954863182198292534) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 9150611997831264501844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 1044953872617635888) (lf 3195139) (lf 3195139))) (node (node (lf 1220741) (lf 900805692213379100) (lf 1220741) (lf 1220741)) (node (lf 13624713411) (lf 1053947873035026490) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1130494776270176282) (lf 15504007363) (lf 15504007363)) (lf 3408183)) (node (node (lf 6375596055) (lf 954857684640038952) (lf 6375596055) (lf 6375596055)) (node (lf 129207314800843) (lf 136352327729216) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194667) (lf 7231754255613330292744) (lf 7584194667) (lf 7584194667)) (lf 3506539)) (node (node (lf 1417261) (lf 9150404810258172526636) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 8855446071655795523656) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056419) (lf 882809990501924884) (lf 2056419) (lf 2056419)) (lf 94561892663307)))) (node (node (node (node (lf 1597603) (lf 105557411708939) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 8855301941074556616748) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603593) (lf 125358687682646) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 8191291202118238208026) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695919) (lf 1053965465221333003) (lf 1695919) (lf 1695919)) (node (lf 12953526455) (lf 9150485880549023481910) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 9150593986731289870426) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 999906882167226436) (lf 3195149) (lf 3195149))) (node (node (lf 1515671) (lf 9150449837458353291292) (lf 1515671) (lf 1515671)) (node (lf 125908377182341) (lf 16643981370) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257891) (lf 1130514568285077542) (lf 15638257891) (lf 15638257891)) (lf 3260741)) (node (node (lf 1581201) (lf 963875879145439272) (lf 1581201) (lf 1581201)) (node (lf 16040714443) (lf 9150566950839874437184) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 882806691161735176) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 981890277923356683) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605737) (lf 126455380754476) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272279) (lf 126459138850916) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315055288) (lf 1071975465952673828) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1450129) (lf 10469310492) (lf 1450129) (lf 1450129)) (node (lf 4362575917) (lf 9150539923744552026166) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 8855473108646722584676) (lf 1843297) (lf 1843297)) (lf 3227927)) (node (node (lf 50031738740763) (lf 128653330300956) (lf 50031738740763) (lf 50031738740763)) (node (lf 126458200129730) (lf 1117012562409111610) (lf 126458200129730) (lf 126458200129730)) (node (lf 136905372803273) (lf 138001461411888) (lf 136905372803273) (lf 136905372803273)) (lf 3277145)) (node (node (lf 10773096719422698307588) (lf 1035944469373550632) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1080978823360086160) (lf 125357748158536) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1657386792662171728) (lf 104463000174604) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3539327))) (node (node (node (lf 106507) (lf 15033171979) (lf 106507) (lf 106507)) (node (lf 864788446912544912) (lf 8855419034664868462636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133398278171) (lf 8412697198885266473044) (lf 51133398278171) (lf 51133398278171)) (node (lf 210014640652382) (lf 7969786166841337839658) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 46731190509573) (lf 8412490002516081475612) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953575609) (lf 8855464076158700388406) (lf 12953575609) (lf 12953575609)) (node (lf 9445746397716005191888) (lf 138001058463756) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3408169)) (node (node (lf 85837127663780156267462668) (lf 8412697168098940895260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15638012041) (lf 8486403099391829803072) (lf 15638012041) (lf 15638012041)) (node (lf 131407546245347) (lf 138002669486160) (lf 131407546245347) (lf 131407546245347)) (lf 3424613)) (node (node (lf 1333091880732491784) (lf 1053968763756265512) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569923) (lf 8634040106774604464200) (lf 14698569923) (lf 14698569923)) (node (lf 9445818463007429755056) (lf 909831587729326092) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 1116978477548142603))) (node (node (node (lf 774698310208405636) (lf 1117009263874179083) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1458324) (lf 7379562420672666271798) (lf 1458324) (lf 1458324)) (node (lf 9224371956382669815962) (lf 9150639019429028773972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 114361961480272) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670533) (lf 981870486714007580) (lf 117108525670533) (lf 117108525670533)) (node (lf 1728707) (lf 954873077803057210) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 138001461231642) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 1826975) (lf 1116987273641295912) (lf 1826975) (lf 1826975)) (node (lf 1053962173398212746) (lf 8412670166292385923136) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7584194605) (lf 101164196855816) (lf 7584194605) (lf 7584194605)) (lf 3342703)) (node (node (lf 24741897609229) (lf 963864884029112364) (lf 24741897609229) (lf 24741897609229)) (node (lf 972894631594852500) (lf 8855464086054305038408) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859763) (lf 6494019610548032061466) (lf 1859763) (lf 1859763)) (lf 1008900880973791243))))) (node (node (node (node (node (lf 548899) (lf 1116987274916986924) (lf 548899) (lf 548899)) (node (lf 90673421238059478307602444) (lf 1080958476085575724) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641470487) (lf 9150666034429723279432) (lf 52232641470487) (lf 52232641470487)) (node (lf 958549) (lf 8191120065332397817882) (lf 958549) (lf 958549))) (node (node (lf 647215) (lf 1053959969877868630) (lf 647215) (lf 647215)) (node (lf 1396180759362289702) (lf 8633941017687197483062) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6510321749) (lf 8412724221582542372950) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 936856486981271620) (lf 3482023) (lf 3482023))) (node (node (lf 47832447049751) (lf 1116978477548388380) (lf 47832447049751) (lf 47832447049751)) (node (lf 55531042021443) (lf 1035937872303685690) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604257418382180388) (lf 1130534358689366042) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3350935)) (node (node (lf 14966841503) (lf 1116992771199516712) (lf 14966841503) (lf 14966841503)) (node (lf 6376005711) (lf 8265105220901695832128) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 7674593206973476683784) (lf 16175177957) (lf 16175177957)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 128649974464523) (lf 2483101701) (lf 2483101701)) (node (lf 11879702695) (lf 8043681230626878980140) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332425) (lf 123159932829786) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781943) (lf 972870983906312228) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 1117018059967332363) (lf 5435957261) (lf 5435957261)) (node (lf 1581241) (lf 125356540198966) (lf 1581241) (lf 1581241)) (node (lf 6376087583) (lf 9150621008329054142554) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 127558248546398) (lf 3211535) (lf 3211535))) (node (node (lf 1777813) (lf 8265042150715703230492) (lf 1777813) (lf 1777813)) (node (lf 1026937276495052932) (lf 1080980466318344250) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 138001058709546) (lf 16040911015) (lf 16040911015)) (lf 3178833)) (node (node (lf 1335331) (lf 13422362664) (lf 1335331) (lf 1335331)) (node (lf 62128917192777) (lf 8486529200181396406336) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407411994799) (lf 1044942874816839688) (lf 131407411994799) (lf 131407411994799)) (lf 3416479))) (node (node (node (lf 319495) (lf 1116998268757737483) (lf 319495) (lf 319495)) (node (lf 91880723694654925561987088) (lf 8043735273822407524396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272277) (lf 131957099724906) (lf 15101272277) (lf 15101272277)) (node (lf 958573) (lf 104465954029606) (lf 958573) (lf 958573))) (node (node (lf 1812111379) (lf 1053928081825529884) (lf 1812111379) (lf 1812111379)) (node (lf 105565935550622) (lf 8634040096878999814198) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457348696) (lf 9150666053121420951658) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277083)) (node (node (lf 8043492070650799079562) (lf 8265096193911231774748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535120437257) (lf 1080989262411497530) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664621449416) (lf 138004279984176) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539291)) (node (node (lf 88859811084653856798556166) (lf 1117010363385823272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167571) (lf 7896161336625625464904) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 855777397084340236) (lf 132507192074417) (lf 132507192074417)) (lf 85765799510027))) (node (node (node (lf 1269899) (lf 15704342539) (lf 1269899) (lf 1269899)) (node (lf 1080969475564863632) (lf 9150620983040286703660) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12765570287955624935450) (lf 8412724220483030745172) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018081) (lf 972878686393663536) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295408787) (lf 819740897981153308) (lf 14295408787) (lf 14295408787)) (node (lf 1153027620231119024) (lf 900825483422728250) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778806307) (lf 1130496975025029142) (lf 6778806307) (lf 6778806307)) (lf 3260715)) (node (node (lf 10537312397) (lf 8855464061865049227292) (lf 10537312397) (lf 10537312397)) (node (lf 128106595131529) (lf 117660629778496) (lf 128106595131529) (lf 128106595131529)) (node (lf 129207851638955) (lf 138004682752110) (lf 129207851638955) (lf 129207851638955)) (lf 3424615)) (node (node (lf 129204361732267) (lf 1117024657037197352) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133264076821) (lf 8486484168583169130568) (lf 51133264076821) (lf 51133264076821)) (node (lf 811059) (lf 8781587004781436207116) (lf 811059) (lf 811059)) (lf 123151745089547)))) (node (node (node (node (lf 1335429) (lf 12214951990) (lf 1335429) (lf 1335429)) (node (lf 129754184655018) (lf 7822284272944942678060) (lf 129754184655018) (lf 129754184655018)) (node (lf 14967054551) (lf 125358553464916) (lf 14967054551) (lf 14967054551)) (node (lf 8121147479) (lf 104465953931290) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 1008926172627337306) (lf 1433745) (lf 1433745)) (node (lf 105015777091751) (lf 7896107283534492270646) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 9150593984532266614870) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 1071967774337515594) (lf 3178761) (lf 3178761))) (node (node (lf 14429642899) (lf 7896071240443822080028) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565910645915652) (lf 14362001466) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 127558718603460) (lf 138002265882660) (lf 127558718603460) (lf 127558718603460)) (lf 3473729)) (node (node (lf 1843359) (lf 126450682773544) (lf 1843359) (lf 1843359)) (node (lf 7449862223) (lf 8855401031261475225664) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929895) (lf 7969759126551875895304) (lf 62129856929895) (lf 62129856929895)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 900825483422728199) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 8855337969871575646252) (lf 12819226795) (lf 12819226795)) (node (lf 12691792317210438565960) (lf 131956025983066) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 206716307161204) (lf 972874282441244708) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9731940489) (lf 1080992560946429963) (lf 9731940489) (lf 9731940489)) (node (lf 1414163272303001642) (lf 136351656640566) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610245099679) (lf 8486529217773582450784) (lf 122610245099679) (lf 122610245099679)) (lf 3178773)) (node (node (lf 1777801) (lf 9150485866255372320796) (lf 1777801) (lf 1777801)) (node (lf 15503794371) (lf 1053959967663112250) (lf 15503794371) (lf 15503794371)) (node (lf 128108608659657) (lf 1130522265135022122) (lf 128108608659657) (lf 128108608659657)) (lf 3375445)) (node (node (lf 12013854883) (lf 15033172008) (lf 12013854883) (lf 12013854883)) (node (lf 12396716473473078771728) (lf 9150620994035402981440) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1080995317913600174) (lf 8781623031379431981064) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3539325))) (node (node (node (lf 9740205138888510980100) (lf 1026930675532202056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751783085) (lf 9150539918246993887276) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930377) (lf 8265105231896812109908) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711431637323710524) (lf 972878685722574886) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10403094675) (lf 774704901707366428) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 8634058111277509328950) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 138001058430984) (lf 15101321425) (lf 15101321425)) (lf 3522845)) (node (node (lf 1286173) (lf 8855392004271011168284) (lf 1286173) (lf 1286173)) (node (lf 14564270277) (lf 1117024657037197370) (lf 14564270277) (lf 14564270277)) (node (lf 61030076801067) (lf 138002266783818) (lf 61030076801067) (lf 61030076801067)) (lf 3342687)) (node (node (lf 126456052375714) (lf 1053962166686400552) (lf 126456052375714) (lf 126456052375714)) (node (lf 102157552558725185994768402) (lf 8486457146985404858440) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419314353) (lf 855780695619272716) (lf 141303419314353) (lf 141303419314353)) (lf 963856087935844363))) (node (node (node (lf 80999653353768227677749252) (lf 16644137080) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 864791188308705334) (lf 1466531) (lf 1466531)) (node (lf 122610245066955) (lf 9150593983432754987092) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248821441) (lf 7969876242132420296752) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312389) (lf 7822239228152575868956) (lf 10537312389) (lf 10537312389)) (node (lf 5570650179) (lf 981890277923356730) (lf 5570650179) (lf 5570650179)) (node (lf 15369789635) (lf 1130514567211335702) (lf 15369789635) (lf 15369789635)) (lf 3178801)) (node (node (lf 1302559) (lf 94561892663336) (lf 1302559) (lf 1302559)) (node (lf 12175256455500754599946) (lf 126456722931776) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224435015574619766954) (lf 1130525566220091472) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3391851)) (node (node (lf 1053937981860438154) (lf 100067101294636) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 102762974726248130400632852) (lf 8412724213885960978504) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 104463537045524) (lf 2023651) (lf 2023651)) (lf 136347495235595)))) (node (node (node (node (lf 1597579) (lf 1053942377691824182) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 8412580083304722071596) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 136353669906516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974903) (lf 909831588668850202) (lf 974903) (lf 974903))) (node (node (lf 1695883) (lf 1080983764853276683) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925142) (lf 8486403093894271664182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 9150666042126304673878) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 127557845844056) (lf 3293449) (lf 3293449))) (node (node (lf 963870386419851410) (lf 8486367050803601473564) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 125908377215173) (lf 15435874362) (lf 125908377215173) (lf 125908377215173)) (node (lf 1612353545167495266) (lf 101166210785318) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3178821)) (node (node (lf 1843357) (lf 900825483422728232) (lf 1843357) (lf 1843357)) (node (lf 16040730831) (lf 8486484164185122619456) (lf 16040730831) (lf 16040730831)) (node (lf 7584210991) (lf 7969786148149640167432) (lf 7584210991) (lf 7584210991)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 954868679756480523) (lf 10000343173) (lf 10000343173)) (node (lf 16040583343) (lf 119858310889516) (lf 16040583343) (lf 16040583343)) (node (lf 136903762043093) (lf 128657893703776) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956185273) (lf 107764890763300) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187977) (lf 774704900767809564) (lf 1187977) (lf 1187977)) (node (lf 4362575931) (lf 8412670160794827784246) (lf 4362575931) (lf 4362575931)) (node (lf 1008928926708908190) (lf 9150621011627589025888) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293461)) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 15503909071) (lf 1035947767908483130) (lf 15503909071) (lf 15503909071)) (node (lf 136905372803301) (lf 101166881873968) (lf 136905372803301) (lf 136905372803301)) (lf 3359063)) (node (node (lf 1017911383730471075) (lf 963886874261880872) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 132505178546321) (lf 117661166649416) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946257) (lf 7453178237092054122508) (lf 62129856946257) (lf 62129856946257)) (lf 3441023))) (node (node (node (lf 13490004101) (lf 14362435670) (lf 13490004101) (lf 13490004101)) (node (lf 132504104607917) (lf 8412697176895033917484) (lf 132504104607917) (lf 132504104607917)) (node (lf 9150593986187843240136) (lf 8855401042256591503444) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2105565) (lf 7674728331454972461094) (lf 2105565) (lf 2105565))) (node (node (lf 7748434236364146507923) (lf 7822194192156302082076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223011888) (lf 8486511180285328752694) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101272273) (lf 1130494775330652172) (lf 15101272273) (lf 15101272273)) (lf 3227943)) (node (node (lf 10478020865789331144716) (lf 8486466129995403804700) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15638077641) (lf 8043681241621995257920) (lf 15638077641) (lf 15638077641)) (node (lf 13355938164705535279146) (lf 138004682702958) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3514795)) (node (node (lf 26940786663433) (lf 1053965465221333032) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 8043744296414825070664) (lf 14295916691) (lf 14295916691)) (node (lf 8892402629997261095088) (lf 104465953816588) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1053928081825431563))) (node (node (node (lf 95118293049477) (lf 1053958868151468043) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416606357) (lf 981884780365168694) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675162) (lf 8855473099850629562452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 1071984266475061296) (lf 3219847) (lf 3219847))) (node (node (lf 14295408773) (lf 10469457948) (lf 14295408773) (lf 14295408773)) (node (lf 14161584323) (lf 1080969471201902650) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1130496975293464602) (lf 15504007331) (lf 15504007331)) (lf 3424567)) (node (node (lf 1302683) (lf 963864884028997672) (lf 1302683) (lf 1302683)) (node (lf 129207314768067) (lf 7896161332227578953792) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742821) (lf 7674476113383164837896) (lf 7315742821) (lf 7315742821)) (lf 3539307)) (node (node (lf 26941055131685) (lf 864785690750566444) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 9150593976835685220424) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056403) (lf 828753600967917590) (lf 2056403) (lf 2056403)) (lf 864785690750451723)))) (node (node (node (node (lf 873787397950750852) (lf 475147) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3154468903) (lf 9150449846254446313516) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 126458199326806) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 8781650062872800903194) (lf 16712130791) (lf 16712130791))) (node (node (lf 927837191354318986) (lf 1080987063388209163) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1515703) (lf 116560447045686) (lf 1515703) (lf 1515703)) (node (lf 6510338139) (lf 8486529214475047567450) (lf 6510338139) (lf 6510338139)) (node (lf 3244301) (lf 127556503715908) (lf 3244301) (lf 3244301))) (node (node (lf 1777815) (lf 109961632350236) (lf 1777815) (lf 1777815)) (node (lf 1026937276696404162) (lf 963886874261880890) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135805726957799) (lf 1130517866820010022) (lf 135805726957799) (lf 135805726957799)) (lf 3342661)) (node (node (lf 1843345) (lf 981890277923356712) (lf 1843345) (lf 1843345)) (node (lf 1827023) (lf 8412724209487914467392) (lf 1827023) (lf 1827023)) (node (lf 132507192090855) (lf 936849886690279432) (lf 132507192090855) (lf 132507192090855)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 1008911876090232843) (lf 13221666949) (lf 13221666949)) (node (lf 62125695672361) (lf 128654404042796) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043081) (lf 128658162139236) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531562716496056) (lf 130857453862948) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1712273) (lf 954848888546983964) (lf 1712273) (lf 1712273)) (node (lf 4362575901) (lf 8043744286519220420662) (lf 4362575901) (lf 4362575901)) (node (lf 53332690051161) (lf 9150621013826612281444) (lf 53332690051161) (lf 53332690051161)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 131951865233436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 126458200178888) (lf 1026943867054456890) (lf 126458200178888) (lf 126458200178888)) (node (lf 1117024664621465828) (lf 1130514568956166192) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359067)) (node (node (lf 1368103) (lf 1053958868151468072) (lf 1368103) (lf 1368103)) (node (lf 1080987069898670224) (lf 126457259802696) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1657386792662171696) (lf 972854491231846412) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 85764591550475))) (node (node (node (lf 221195) (lf 15033524320) (lf 221195) (lf 221195)) (node (lf 1080969475564880044) (lf 9150566939844758159404) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232909905947) (lf 8486484175180238897236) (lf 52232909905947) (lf 52232909905947)) (node (lf 25636552814) (lf 1044931881982099498) (lf 25636552814) (lf 25636552814))) (node (node (lf 1243008891726479364) (lf 8486276978811053899804) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953575601) (lf 9150611981338590085174) (lf 12953575601) (lf 12953575601)) (node (lf 1859683) (lf 138001461116940) (lf 1859683) (lf 1859683)) (lf 3522857)) (node (node (lf 10537361557) (lf 8486484144393913319452) (lf 10537361557) (lf 10537361557)) (node (lf 119311039013061) (lf 8633977051981774651456) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407546245323) (lf 138003206357080) (lf 131407546245323) (lf 131407546245323)) (lf 3457381)) (node (node (lf 1400875) (lf 1080990361923141672) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 8855401035659521736776) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 936853185493598220) (lf 958563) (lf 958563)) (lf 1116978478823964700))) (node (node (node (lf 774704907479523466) (lf 1117009265149542484) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1507476) (lf 105565330604086) (lf 1507476) (lf 1507476)) (node (lf 1810525) (lf 9150666041026793046100) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 118760007991384) (lf 3285391) (lf 3285391))) (node (node (lf 14295474325) (lf 1026906483658801180) (lf 14295474325) (lf 14295474325)) (node (lf 1859779) (lf 963880277192015930) (lf 1859779) (lf 1859779)) (node (lf 59930162520133) (lf 1130514567479771162) (lf 59930162520133) (lf 59930162520133)) (lf 3440955)) (node (node (lf 10671579287) (lf 12214255656) (lf 10671579287) (lf 10671579287)) (node (lf 1053962173196812426) (lf 8486457142587358347328) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315693613) (lf 104462731739144) (lf 7315693613) (lf 7315693613)) (lf 3375473)) (node (node (lf 26941055082509) (lf 1008900880973905964) (lf 26941055082509) (lf 26941055082509)) (node (lf 990909030104334484) (lf 9150611991234194735176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1728691) (lf 828755800259641370) (lf 1728691) (lf 1728691)) (lf 1035922481624170540))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100059450884107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 1116987273641410604) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856315822162) (lf 117661971955796) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2023543) (lf 1044928582373425178) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 1080981565829988363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1396180759362289686) (lf 9150449851752004452406) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6510321693) (lf 8486511197877514797142) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 972885284000301124) (lf 3514795) (lf 3514795))) (node (node (lf 10256632915856606773254) (lf 7379562406379015110684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042054213) (lf 1080973869248479290) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425541) (lf 96764875374628) (lf 128108474425541) (lf 128108474425541)) (lf 3375425)) (node (node (lf 1302685) (lf 475176) (lf 1302685) (lf 1302685)) (node (lf 7449747535) (lf 8412679173491640680512) (lf 7449747535) (lf 7449747535)) (node (lf 16175177901) (lf 1044926382142177288) (lf 16175177901) (lf 16175177901)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 131948912001035) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 8265042159511796252716) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 125358956118106) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 127554757672996) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473609) (lf 1117018061242564708) (lf 3288473609) (lf 3288473609)) (node (lf 16711688377) (lf 126456051843126) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 8855491117547673960538) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 1044949475913236548) (lf 3244303) (lf 3244303))) (node (node (lf 12416360585) (lf 8412616103305648078876) (lf 12416360585) (lf 12416360585)) (node (lf 1026937276696404100) (lf 1117009263874179130) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870068535266394278) (lf 138001461362730) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244369)) (node (node (lf 2885984291) (lf 1117002666804314152) (lf 2885984291) (lf 2885984291)) (node (lf 53331750363153) (lf 8855464081656258527296) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080995317913796814) (lf 7969903241739952013320) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3441021))) (node (node (node (lf 1122313) (lf 1116998270033264704) (lf 1122313) (lf 1122313)) (node (lf 91882494582086001678942224) (lf 8265096202707324796972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136903762026697) (lf 136355146301546) (lf 136903762026697) (lf 136903762026697)) (node (lf 893021) (lf 882806693175001126) (lf 893021) (lf 893021))) (node (node (lf 1812127763) (lf 1080949679992406044) (lf 1812127763) (lf 1812127763)) (node (lf 105565935485086) (lf 9150548930943806783542) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457348688) (lf 16845881461) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293467)) (node (node (lf 981871590655615114) (lf 8412670146501176623132) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 48933166948361) (lf 1117018059967332410) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 1130534360165761072) (lf 1925227) (lf 1925227)) (lf 3244383)) (node (node (lf 127005875298467) (lf 1008926169741606952) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 8043735289215570313288) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 7453250294686092181516) (lf 132507191877809) (lf 132507191877809)) (lf 864776894657298443))) (node (node (node (lf 1400971) (lf 15704612970) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 8855491092258906521644) (lf 1466419) (lf 1466419)) (node (lf 12765561280206010400794) (lf 8486511196778003169364) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249018049) (lf 127555698294832) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312403) (lf 7084369465202851627036) (lf 10537312403) (lf 10537312403)) (node (lf 1597507) (lf 12885426234) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1130500273559961622) (lf 7181492323) (lf 7181492323)) (lf 3326251)) (node (node (lf 14832345237) (lf 9150611967044938924060) (lf 14832345237) (lf 14832345237)) (node (lf 128107668971721) (lf 119859653066816) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224444023324234498250) (lf 1130517869235929162) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3457383)) (node (node (lf 129204227498147) (lf 819749694074175532) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933972254741) (lf 8634058121173113978952) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 1044953870201716748) (lf 679987) (lf 679987)) (lf 126453166161960)))) (node (node (node (node (lf 1597573) (lf 981884780365135883) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907596) (lf 7896071249239915102252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16577667287) (lf 126458065109076) (lf 16577667287) (lf 16577667287)) (node (lf 8121147447) (lf 909828290133966874) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 1026940568519524363) (lf 1695889) (lf 1695889)) (node (lf 105015777091735) (lf 8043681236124437119030) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853149) (lf 9150611998930776129622) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 972891881070067792) (lf 3211529) (lf 3211529))) (node (node (lf 14429708439) (lf 8043645193033766928412) (lf 14429708439) (lf 14429708439)) (node (lf 117111478853827) (lf 14630469690) (lf 117111478853827) (lf 117111478853827)) (node (lf 129757741859012) (lf 138003608223780) (lf 129757741859012) (lf 129757741859012)) (lf 3506497)) (node (node (lf 15101075615) (lf 128649974464552) (lf 15101075615) (lf 15101075615)) (node (lf 14027448523) (lf 9150548936441364922432) (lf 14027448523) (lf 14027448523)) (node (lf 7584211051) (lf 828759097586614280) (lf 7584211051) (lf 7584211051)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 900825483422728203) (lf 4630683653) (lf 4630683653)) (node (lf 16040452267) (lf 9150485875051465343020) (lf 16040452267) (lf 16040452267)) (node (lf 12691900407449987498056) (lf 136354072559706) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1693419988264583256) (lf 127555160375332) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187981) (lf 1117021359777448042) (lf 1187981) (lf 1187981)) (node (lf 1414163272303001626) (lf 7896161326730020814902) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1008928926708973774) (lf 8855464099248444571744) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3195157)) (node (node (lf 1777849) (lf 116558702215196) (lf 1777849) (lf 1777849)) (node (lf 14430101705) (lf 1080981565829988410) (lf 14430101705) (lf 14430101705)) (node (lf 136905372803303) (lf 1130525563669954602) (lf 136905372803303) (lf 136905372803303)) (lf 3391829)) (node (node (lf 15235080355) (lf 15301640232) (lf 15235080355) (lf 15235080355)) (node (lf 101553901350691461298454544) (lf 9150639008433912496192) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1080995317645164718) (lf 1071984263790706696) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3359103))) (node (node (node (lf 79791760605864921497911300) (lf 14227767307) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132503030849709) (lf 8043744281021662281772) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272265) (lf 8412679184486756958292) (lf 15101272265) (lf 15101272265)) (node (lf 2105595) (lf 999900283486847014) (lf 2105595) (lf 2105595))) (node (node (lf 10403111059) (lf 7084324429206577840156) (lf 10403111059) (lf 10403111059)) (node (lf 175926223011888) (lf 8855419040162426601526) (lf 175926223011888) (lf 175926223011888)) (node (lf 17248821471) (lf 138001461084168) (lf 17248821471) (lf 17248821471)) (lf 3227941)) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638012101) (lf 109964048269376) (lf 15638012101) (lf 15638012101)) (node (lf 61030076604459) (lf 138002669437008) (lf 61030076604459) (lf 61030076604459)) (lf 3408225)) (node (node (lf 126456052433063) (lf 1080983764853276712) (lf 126456052433063) (lf 126456052433063)) (node (lf 14430150867) (lf 8634031099575349706824) (lf 14430150867) (lf 14430150867)) (node (lf 132506789224625) (lf 7674638245168773726220) (lf 132506789224625) (lf 132506789224625)) (lf 981870486713761803))) (node (node (node (lf 9887580933094851559428) (lf 963886877818667092) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466515) (lf 900819985864540214) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 8486529211176512684116) (lf 122610245001371) (lf 122610245001371)) (node (lf 1157561459784024256) (lf 7969930285327948841008) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1286293) (lf 8043600157037493141532) (lf 1286293) (lf 1286293)) (node (lf 6644392003) (lf 1008911876090232890) (lf 6644392003) (lf 6644392003)) (node (lf 15369789603) (lf 1130517865746268182) (lf 15369789603) (lf 15369789603)) (lf 3309873)) (node (node (lf 2080595991) (lf 864785690750451752) (lf 2080595991) (lf 2080595991)) (node (lf 12175328519692063694858) (lf 128655746220096) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9224444022773874507946) (lf 1130534362313244752) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3441003)) (node (node (lf 1053936882281627786) (lf 8043600165833586163756) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 102762974726246480931749908) (lf 8486511190180933402696) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 828753600833699860) (lf 2023635) (lf 2023635)) (lf 136348770959400)))) (node (node (node (node (lf 1335443) (lf 1080963973643681803) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 8486367059599694495788) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 119861129461846) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 936853186433122330) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 1117012562409111563) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 8633977046484216512566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008927827197329564) (lf 8412724223781565628506) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326217) (lf 1071975470918910040) (lf 3326217) (lf 3326217))) (node (node (lf 1237141) (lf 8633941003393546321948) (lf 1237141) (lf 1237141)) (node (lf 117111478853765) (lf 15704342586) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 138001058676774) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195205)) (node (node (lf 15100780689) (lf 12885426216) (lf 15100780689) (lf 15100780689)) (node (lf 1695947) (lf 8634058116775067467840) (lf 1695947) (lf 1695947)) (node (lf 7449960551) (lf 1044931879700398088) (lf 7449960551) (lf 7449960551)) (lf 3473785))) (node (node (node (lf 13221568645) (lf 954868683447631936) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 14564384981) (lf 131956428636256) (lf 14564384981) (lf 14564384981)) (node (lf 1153058410315186392) (lf 118760007204900) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 11879456905) (lf 85765799608348) (lf 11879456905) (lf 11879456905)) (node (lf 4094124077) (lf 8486457137089800208438) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926440472734) (lf 9150639026026098540640) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162391)) (node (node (lf 32437539397651) (lf 125354795368476) (lf 32437539397651) (lf 32437539397651)) (node (lf 117661570236610) (lf 1053962166686400570) (lf 117661570236610) (lf 117661570236610)) (node (lf 132506789388489) (lf 138001058758704) (lf 132506789388489) (lf 132506789388489)) (lf 3490135)) (node (node (lf 55528088969251) (lf 981901273039798312) (lf 55528088969251) (lf 55528088969251)) (node (lf 1080987069898670280) (lf 119860189937736) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 8191048000041778364428) (lf 62129856716849) (lf 62129856716849)) (lf 3473791))) (node (node (node (lf 109960827576452) (lf 14630469643) (lf 109960827576452) (lf 109960827576452)) (node (lf 132503030833297) (lf 8486484153190006341676) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 9150548947436481200212) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 1071984265803972646) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 7895981168451274506268) (lf 1220629) (lf 1220629)) (node (lf 175926223011888) (lf 8855446061760190873654) (lf 175926223011888) (lf 175926223011888)) (node (lf 17248821465) (lf 792710508083281932) (lf 17248821465) (lf 17248821465)) (lf 3260711)) (node (node (lf 10478164998020038606868) (lf 8855401011470265925660) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14027399305) (lf 8265042170506912530496) (lf 14027399305) (lf 14027399305)) (node (lf 13355929156955920744490) (lf 138001864179780) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3375461)) (node (node (lf 26940786647049) (lf 1117015860944044072) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698602707) (lf 8265105225299742343240) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107209818288) (lf 909828289194442764) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1053928084040663068))) (node (node (node (lf 6346382602072256233604) (lf 1053958870366240852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1507506) (lf 1026920777309962294) (lf 1507506) (lf 1507506)) (node (lf 9224371956933029609626) (lf 9150621005030519259220) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 107764891713604) (lf 3227907) (lf 3227907))) (node (node (lf 1745045) (lf 954848888547131420) (lf 1745045) (lf 1745045)) (node (lf 15235326147) (lf 1116998268757737530) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 1130500273828397082) (lf 15772442819) (lf 15772442819)) (lf 3522871)) (node (node (lf 1302679) (lf 981879282806915112) (lf 1302679) (lf 1302679)) (node (lf 981897982089117834) (lf 8043735284817523802176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742765) (lf 1044916486537379848) (lf 7315742765) (lf 7315742765)) (lf 3285391)) (node (node (lf 26941055131661) (lf 11543199788) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217476) (lf 8486529204579442917448) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056371) (lf 104465953898518) (lf 2056371) (lf 2056371)) (lf 11543085067)))) (node (node (node (node (lf 1089541) (lf 1138746) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 109962706092076) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348809) (lf 128657222615126) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130775) (lf 101166210138148) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 1117015860944044043) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 117659958689846) (lf 16711622839) (lf 16711622839)) (node (lf 6510338135) (lf 8634103167064992415834) (lf 6510338135) (lf 6510338135)) (node (lf 3260685) (lf 999913479236993104) (lf 3260685) (lf 3260685))) (node (node (lf 14563860617) (lf 7822320292945868685340) (lf 14563860617) (lf 14563860617)) (node (lf 954873085387358340) (lf 981901273039798330) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 1130525563401519142) (lf 16040927463) (lf 16040927463)) (lf 3162443)) (node (node (lf 1843393) (lf 1026926274868150312) (lf 1843393) (lf 1843393)) (node (lf 1958095) (lf 8486511185782886891584) (lf 1958095) (lf 1958095)) (node (lf 132507192090831) (lf 972878683709308936) (lf 132507192090831) (lf 132507192090831)) (lf 3219847))) (node (node (node (lf 882786900221427845) (lf 1026926274868150283) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 62126769446957) (lf 131952938975276) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711885015) (lf 131956697071716) (lf 16711885015) (lf 16711885015)) (node (lf 1153058409375531192) (lf 828755801064947750) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14027202705) (lf 963856087935942684) (lf 14027202705) (lf 14027202705)) (node (lf 4094009373) (lf 8265105215404137693238) (lf 4094009373) (lf 4094009373)) (node (lf 53332690051153) (lf 9150666049822886068324) (lf 53332690051153) (lf 53332690051153)) (lf 3326231)) (node (node (lf 120407194837147) (lf 136349911810076) (lf 120407194837147) (lf 120407194837147)) (node (lf 126458200178882) (lf 1053965465221333050) (lf 126458200178882) (lf 126458200178882)) (node (lf 1080992019110461640) (lf 1130517867491098672) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391835)) (node (node (lf 30239321546787) (lf 1117009263874179112) (lf 30239321546787) (lf 30239321546787)) (node (lf 8855446076609906933904) (lf 128656283091016) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1657386792527724592) (lf 127552744357900) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 774704900767711243))) (node (node (node (lf 352267) (lf 15301640203) (lf 352267) (lf 352267)) (node (lf 1080961229026328720) (lf 8855446056262632734764) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909840411) (lf 8634058127770183745620) (lf 52232909840411) (lf 52232909840411)) (node (lf 25636552798) (lf 104465954062378) (lf 25636552798) (lf 25636552798))) (node (node (lf 10182981046450943836164) (lf 8633850931400998748188) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 17248559295) (lf 9150620988537844842550) (lf 17248559295) (lf 17248559295)) (node (lf 6913040483) (lf 1130514566540247052) (lf 6913040483) (lf 6913040483)) (lf 3162411)) (node (node (lf 10537361549) (lf 9150566931048665137180) (lf 10537361549) (lf 10537361549)) (node (lf 128107132035269) (lf 8855337980866691924032) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307900137643) (lf 138003609010270) (lf 130307900137643) (lf 130307900137643)) (lf 3506533)) (node (node (lf 58827831877675) (lf 1117019159478976552) (lf 58827831877675) (lf 58827831877675)) (node (lf 1744981) (lf 9150548940839411433544) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 972881982512627724) (lf 958515) (lf 958515)) (lf 3892641803))) (node (node (node (lf 774704907278172292) (lf 981902375839809622) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 7896071254737473241142) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 8412697199984778100822) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 122058542874718) (lf 3293443) (lf 3293443))) (node (node (lf 14295408773) (lf 1035913683047759900) (lf 14295408773) (lf 14295408773)) (node (lf 14161633475) (lf 981894675969933370) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426180) (lf 1130517866014703642) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473723)) (node (node (lf 12819095707) (lf 981884780365135912) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478159274122) (lf 8855392024062220468288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 127552475922440) (lf 16175177963) (lf 16175177963)) (lf 3408241)) (node (node (lf 59926672416781) (lf 1026915279751823404) (lf 59926672416781) (lf 59926672416781)) (node (lf 990910679573102740) (lf 9150620998433449492552) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1126035161941164210) (lf 855777398023864346) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1053936880133685292))))))
set_option maxRecDepth 524288 in
private def p26169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6940f7424982fa09227d1c0650c8600840118cdd19c203340b181489f3709a41574f798c8208d41ca85c30b593dbe3d887af1e711abe357879f0d1d340e66a8d0299eb33d42a78cfc9a0717dc13b44a5827612946814f5f8c86193c32886411dae0e842ed85ac9eab0e5404e4f0587123e9a6a7c0cd1ebd33ce11a8219008a19040d48f79070216c42d685130b663c147c346df8f3a1b7a66ac29d1ea933262a285268cf3190c3208f091a5119c6022821b010e1a9c33c86d50d4619c43768f871ea609fc16182cd0b22092a533c067045a19040f681f103e606947bc46918f1a1a4216dc04503aa3e6a147c28f0342353c6648d550ca2193c321864119c60b6c0b6816f02e633cc68f8f6100ca3b0c7ba8ed7013608b400c8f6f19aa175c68e8d1106fe07dc2db8d1b0a9e299a6a7c64100b2017402f8cf31a2205fc6a742db8342338c7d180431aaa3ea410d80870d4e19e435d82db058609fc0834fa98c8619041c58fa79e12346a085c043010e1bbc0854cc9814e04ac6644fa38182031c7d14fa58f621be27d1cf5f19e53e8604c82ca9f3f190c3208f9d80d20dea640c40319013e6e011804a9f3317dc2f581791ec20a5c1654f978f3e1a6a7a6cf4d048d3e56768865e9f27180479c8ed18c9a3b443d74f919d7e1d5a7c7cf431ad93d6e28085e91eb61d5a665c1831e8634bc22f817100c2011433a8087014e0464665467580c2011435286a70cea19e439086d5038a00141b646d380be01140d48f8703c61b4c3cf86e09e870e747a14cd19a3633447c380a71e093e3605181fd048d3d461c78f509f171a9c0434f87835207127a8c0630c8619041bd4f438c8633a26a7cec3045a349600b81f099b709fc66d82c299d3104c25c4cdb85b634da52fc6430c820e2c7848d3c849301947a841a19e863dbc7ab8f871a4a3e2c6aa8f431f0e3dbc1188179058e0b2c1498cdb19d23e340b78043014607dc166821f00be3e3c0d0809d0702021c35186710dda09242db83911a9d0686328864f0c86023c05e81a10bae353c25a85b71aa2296c24e8a5e9f1f190403487ff0a9e35327c6c5f719f23da40ae82789f173e1c69b4f89871e02727c3c2311ec119f633e80869f0b1e3435d46ef8d761e34353467d8cfa1aa2340c6810ddd3e0e02e805f19e93e0667b816f19cd339667a816f19c93dfe3ce86b69e873d0c11885f71efe07227a5c0871e961a327a1c5f71e863dfe14682769e870034328823100c63dfc1068f4300f53dfe32081ab03e13df61a583209ef70b6414682c28cfb19f435e81069ef3086402280871e9e1a9c166867905861b5413f81c29eef05bc0834f7582be3da27b9c2451e06070a7b8c79f0d853dbe32882129edb1e7c3524f6b82f2089c16e82c69ed3190c7b3c065028d3d96045825a9ec719c4346804a9ec305e416d82c69ebf05fc7614f5d8f3e1aba6aacf5d054a35527aec2c3053a35527adc7b10f0d3d5e32080671ead1db63d2876c9eb31b6404386810d553d463218f509eaf08b40f6428f851e3d5616d82c29ea706a40e14f51819e052a7a7c2451e9b021c3768f4b8f3a1a8a7a4c6430c820e247a3cf091ad53d1621d84149e87022c04682ca8f071edc2de86858d0a1e0a760c6090cba3b0431540b9806e02e2761c6430def01940a542c58c123b0a161c2c5012e0b0a344c6890ded3d060d681af0bfd3cfe29986368d0f1a1c3cc4f3d8e0e0b4a79dc111052d055e09c81569e73182432f4f1b9e361be279bc26b04f13cd6310829f0c750a863108667054218ea799c70f05a53c663318f188d171a2c3834f318c2a197a797c3cf1e453cb616982871e571c1c378c7b10de13ca60c282c89e4f0aa413c4f25879e10dc791c4951e4303c41fc4f1f8c3e10fc33382a70c751e2e3c585e88e631e543984f1d8e861d54380473d8f621cf278dc7b10f1d3c6629786369e2f02ec12d4f158a7618da39ac7b10e69094612c825101393c4e22186650c6d16ee32d85bb0f5e1ec43be475189860f063c987950ea10ede1db808f07813c46284865707ed3c3e30a82849e1b181420d83c507d53c2e0058019063d3b7617c8edc9e1301a41cb82f906fd3c1e332863e9e0b091c781c6d10f3a1bb2780c08b011e12d277fc3390c460cda77ec7770d793bee04a801c9df319343ad87950f4d3bde311839706713bd61cb83369de70e8404e4ef18bda17e420a4eef8cce18fa776c61d0c793bae1c183ac9dd3113431f4ee7899a3b961c983be9dc7025c0d14ee186ca015a76fc2290b5d3b76034839706ed3b6e2f584151db5136626c84d30cb13b6e3208b2c9db3105431184b29dab01a41798ed489670e441a584af85e20ce21b0c4b3013212ba05cc0b906c2015a76bc17b099a0e4c25a4ed5871e0dda769c64d05a21e8c3d287089da31ec43d04ecf845e07b2766c1ab03d13b2e300862d0a023b263c887598f4a1d62763c64d0dd61e143d44ec588fe118a761c62d0cba3b063c78ebf8f621eba75ec665054631ae228863a98ab3154635841d19153156210842718a93aee300860f0c5d2bd657a82b5057a240a57ac91905722bd275cc2bd057e286a75bc9190576238275ac3d307aa0072759c269056a0ab2758ceb10842108c5ab4eb196a610ac5c24eaf9d5e2a342158abe9d5f10842118a9083b307040ec462b8c0218aa756c3a51871) (q (ReplayFast.packedGroup 6 0x23c131428f851e345a149c6410c863c241494cd3804201c2149c45f05063d240b8805d1ad60a4c6698d291ab208c411382ef1a99334e149845f1a190bbe0538cd285270a0c22f8d6b05de34a410f8f4902e201740208293010e029c69e8f6b1ab10a4e141845f1ad60bbc694821f02e205b402086a70f1a1aec36a8d5905960b1c13f8cff0526346a177c28308be35ac7a4817100ba337c67b82ee99bf029c0508d3d1f9a337a6a6cd1b1a7a07543384d0d845a3562177c0410c82019c59681f11a36006c0d282211a1a021c0e980250d4607143ce851305dd33fe0208f5303aa353416c8d3c99ef0254141845f1ad63d240b8805d00822cb468d82211a1a021c0e980251eb133d61cd8f9e99e307541258f031ea533b616c8d5085270a4c7df8cec99b3029c0508cd899a73dac69e437b8ca2190403381ed06f60272141c28319a608d46af4cd39abe3d846a842838c861904141845f1ab208d47b08d4c99033dac6a1437b8166084a141c06907360dea0b6c641012e02640ba816d014e0284054828319ee334c67f8f510b8e33d2141c17902f6357c7d7809701320a0c2928cf11f3e05ec0bc81770c8617ac32085f519d635946ac854f1f0610546408d5c9f0705e404c816d01523e0c6ad4faf850605e47eb4f8381160d4c26a83b899e305ec0bc816d015202846af8d5b19ba117c7d7416d8506026404b86430c8205b4784852519e905b60ba82831f8e3e0c0b68099012e0104678817902f63f947e980870d4a1e7c39085250c82190c7f1cf091a4e35943638d589f573c247d54cf182f205ec7f14ced99e2117c6764fe59fae087c2928d649a6719e41c58d329fa7026404b86430c8214947a48fd3198d3d1e32186411e8d3f8e32186411abe3c2422f8d589fc3349c10f8d649a0b01040844cf585063f1c0ba814719ea34121b8c54f06e13f7e13f81c89fbb35546b24fdb8802031c0844f7b9ef635427ecc6910e4d149632085249faf3f1c6934fd58d46021a7d7cf511ab13d8e7ea8d269eb33d8c3514f4f8a3e35127a5c6430c820e247e84d0b9aca088468c4cc79e1235a2177c68d05dd1b1e2a7836e850705dc14141c59eb20712141c283012e3e6467542839e963f7c14182cf83a6342a141c1751fbe33ec7a58101012e05ec7ed82831a960b3c36346f98a9e349a363c6430c823c246ac845f13390b3e0ba8cfb00ba3ebc0b680970122010432082e11a76029c10c82cf1aca0e347a781f303da349c33fc1f51a150b3e10c8099012e19042d885ad0a2616cc0e28f0304950a0e0808175012e05ec1418f9919f50a0e7a58101012e0a0c0e98f991a150a0e04b81011fb63d2c04c80910c8617dc2f586411fbe0a64141821d1a4e07c400d837f1fba3562141cfaf018e01740b680990082190c32082831ab602a41c280870d461a94353879d0f3e1e3434686730d861b540e285131e12356422f813d029a0b3c173800105df0ce41a0804e859f022c04880411fae001a141c97d1a960a0c1408faf018e010417781c50db21d2c33f8d590712117c167467f8c86190478442ef8132144c6b183550df20cf2176c0fd07f90b3e663805d02da0104355867f0d8e021c09e80a7029a0af47ec82cf000e1c2417682ef0f131e943c485e89fbf040404b8f989fbb117c4d54fdb9f32357a7a5c101012e3e6468c40539e96014a7ecc08b01223f5e00f802100f233727d7c097012219040d281a91f5d3f5610b8d3a9fa7026404b8641071635c4292c5250b613c1632186411e093f467848d589e930e347a44f6d800e021c7b686729f9f08a42d847198f1a1c627e6c0630c82081c0f64fcb8d4a021a7e4c2290ba13f1e0338b2c9f8b02c412d4fc380820284036804d1f831a4434e4fbf818e041a7ddc47f0796126c2314fb9844e0b1a7a2c17f05312ebe3008bae967f0aec21dc23b05ad051e59f80650876190c2fb8175028e057414e82789db70ad41684d4f8ca219041098211044607c2596c641165933e63d986fb8f4a1bea372c7770dc92e2e39487050d412cfe21d829d19f12cde7db870a965b06ac11581f0950b08940e447af8c5a1e4e32687910f4a1e8a37cc5eb0bea046c09784148b8f171c2d646878d0e1cca317c3c1098910ee37c86430c8218bc59b85f519aa0924663810105522d2c5d7878f0f621ebc79c8499094612745968edb08762cfa317c6410c5e2e2c3c98a84975f18243164b8b8c5e1e4c1618d4b0492040466386150c820aa45d78b8b09323ce47dd87ae9717190c3208b970bd617d46af84a3093a2e2c7a28ba0851f0a3c6894ae1854a09da562c7b30e7f1e9439f4793854a1be62fb8d4f1a9518be16682b50586092466381011a9618bc13482af0df21c0c3d887130f1e1eec3c982a915892b3612182d0958b3cc43208643195217ac2fa8499094612746498f45196d1e4e307862c8c5f19043218acd059a0b0c1248101198e0ad42f585f51f722b8430482d30e161c443ca87130f261eec3178f39082e1264251841515893ef67c286e29f771ec43c7862c9f730b3416182a91a953cf67cd86f90f623cf27dbc7950f253ed63558086849333ec1248cea9f67035c13c472f8f4a1cba7d8c0ef04f1353e13c8d4f19f13ebe0f88d268d170b4434586f89f5b184c24f865e9f5735641c58d649d87019432081ef03da005c04b8ec29f4f) (ReplayFast.packedGroup 6 0x1b84390867f0d46356c7ee8f091ab21be42a783710006001409e81e3029a07cc0fb8cdd016601f2351cfd7038919fe0e181c50c8208cc6ad83950b6214846b141c583860b642cc805300ba010432186410cfe342c04386a50d4e1e7c3c687210daa07146ad8d191fba3c240ea8d591f0e0dc428982e90ce312cc6ab41c583860b6402e80410cfe342c04386a90eee1d24351879d0d1a1664000805302da356c3388d191a4e0dec0ea808d038a12cc6ab8027009e0d041a3833d1aba0ee4200840d0976129c6af41c580ce17cc2f586410a26149c0e28355034a07bc0f98f4d0b660eea1afc35f07751b1e1cf800102da0a4c69342d99ad60b62327c1c31ab51666000885919aa34da292c22d06f5070e00086430c820e8c0e18381070e0e0c7a38f491fa1070e1d1800100a6190c32786511902175c29281a11aaa070c2db89cf051f075414741c38002320429281a11aaa091402e813502da010468981c3010e05c47c08f431a85070e0b680410c821a94353879f0f1a1c8436a85991a46019c11681f1059634240d2827f03a6070a2ccc6410c863c2469e805300ba1b1a292c3a30002193c3288c810bae014c42c8cdb198e05b432189e11902342c42c83a30002193c32885d700a6017402086411fba34642cc85b70a4a075403385131e9a07140f98fa6998f21641d180010c9e194464085d700a6331c66dcfc70b33190c3208fdd1a4e16dc7848598998f0e7416c86410c86014c64083a30002193c32885d710b23c24685809b012a01740208fdd1a3235642db81d5194e3d342a781f303da349a640c3a3190200041cf8f4899030e8c000867f14cf0e7c4c8467f82da190c1cf867f13c305bc16c8ce919d519fe42c839f000201740b680410c82346414981d50432349c0d48cff0b4e16cc33f8f4c8a4b16dc29249918c9e19443208cf690b3000469d45999ab2153c65345258c8619046538597194509166858d511aa90006029816d0c8619040008225048a0e0442c85251fba0e2c4c880bf013a166444949919f3e359a42cc381070e0e0c6868f468e4b0e841ca8d6c848b0914000822500a605b432180bb10b20272122cf6b048a0e7416c424580023f1c1228fe100a6017402086430c82021c352879f0e423f8a16cc1711abd09166a5808f00020894170824504c50b1630082c480033dac32186410002356c16c83810b8e3eaa16cc00105b235ac6af42d98002356c05f805300ba05b402086430c8205c439285c71a163f7404386a50f3e1c847848d590df2027411182d88df3190c32080670df2224a2e3c6410452171a392c0010ce30e446ad400180020e041c383831ae23d1a000c00100ba05b40208643073a12e46b884011a163c0a173c79f0e410b3e033822301390006029805d0082190c32080010ce2357c68c81711e1235643928d0b010e1a8c35286a70f3a1e7c3c6868d0e421aec1b682e700060b3c1a08349066e35742008411021233aa392c641045209142d646718c8619041c28383198d0a0e12b809c8003014c02e80410c86190404a809b0702357c0b88f09073e35646858fdd010e1a8c352879d0f3e1a64390836d00020a0c16cc6c71a4d0a0e320828303da33740f98070859f010400082cf009d09162e28d62821733741418d2680a7091402980a7015235ac7b58d1a80a7091432089e105b2014c0858231034216c42908f5e80a7014c6b4824485b3014c321824509321c944c882d91dae01740b686430c82347469f8cef03aa3c240b78d67071619c45338d2a85b32644321824502da278425c85f70bd6089c16382cb05b23cea4c8c7250b16190c3208fab1eb11c96029824513c23f746b4810b1e9204ee3218ed6821709146b5805393c2014c6868fdd070e042c0d08d3b04363d3a085c053044a3dac4f080531a1a3f741c38fe51e9d014e1d18643048a05b44f084b5097612e4200864f0ca2014c7ee83871eb23dac2eb8d511e8610347cc822d021616dc392816f0276338c0ea89908e4b16dc1c3805d0082021c35186a70f3a1e3439286bb075e32041a481d50ce234b2085c05d026a3e0467380c719b6042a7accd0b1e9f0914321816d13c212e4200805d00823c0e7a18ceb018e05bc377c0870dde0422029c3a313c2193c32886411ae2014c10a8f0280a727846b883a30c8619047a480531e120e0c6ac4f498c9e194432082351e0716b42d8851f0bb5014e122864302da278425c805d0082346469d81d51e8610346758d5d02de0d240294d718c8208a42d685c51ed6358a6b5c6431dae356a6b4c6431dae3dac6ad4d658c8619041bfc06906fd27861ce824493bb27742cb89e09aa3086c1108d129a9b2c5c2cb8b149a37190c76b8d3e99ef08cc67b85ac9a1f0d141d44d0d84661492677cf8f19dd33fe0208513038a07547a74cf78b6214842ed4ced8f66196a640c16d0082190c7a1839d19c63f6c25c44a581760272149c64f0ca2190411785ad0b62147c1bd85da848b190c3208f09052609140538d431ed6357a141c2231f99091614182931ae235a41c58d5f048a34bc2a784a51a3e3dec0d044a585060a4c6b882451a5e017409a86411902350c0ea8671094a263a640c16d044e33b4163424582da01043208067165a08b47ab8d1f03e20b2c16381f30442069413f82cd1a1e074c0e186d10f3a1bb41228c8099bf))) (q (q (ReplayFast.packedGroup 6 0x8a42e2825e8eb700cc03c47558e3a01323a9c21f1f151d3612d874b81360ee23a4c03900f11d0e131873b8b0e0842395c1850e551cde278828e8e67167c04e472b846a3bca394c4eb051d1c962bf828e8e433f641d4471f80a604f238ec68f1f2e01ba38bc391066d172e0848efd08e917262e485ca8e270e441dc45cb815e0eea2e4c5cb0b921962388c08d01160b1a382cfa509491c0e178831e8df3006c19046f587ce037a376c1790581013e348804e895f0e7c25746eb82ca02bc03c46e98b060832372c6a70acd1b861d985da8dbb15e426b46d9806602bc03d46d7816601ea191c2f106450bde2b386a705a50bd617b82f50bfd1b56292868309851b4e05e83b88da33bdc20a46cf8152343a366c05b1f851b2e02d8cd28d8f0874369404f8082013a025c041009501460208050809b010402645038c06140a038c05b00e1078e02f81e2827b017409e406d80b601b2084c04302110db6030836c86df01841b7406f80b601ba1f8c60507e10fbe30283ee87db18141f6462d8c0218b2318c6010c610fae30283ea8d8b3ae475b45058c06141227fc60309fd140630185008d871e543c546c18f2a1d9235ec7950de91aee3ca875a89af1e9426b46b78f4a1ba2239c78d08e51ace3c686ce8d631e3435846ab8f3a3f52354c79d0e3d1a9e38987108d4b1c4c38146a38e261b7234dc7130d991a0e3aa87528cff1d543a1467b8eaa1cda33cc7550e6519de3aa86ca8ceb1e143b846738f0a1d9a338c7850eb911de3d884768c9f1ec43b5464d8f621d8a1e6c705079917a6382877a8b8f1c143a645998e0a1ca22b7c7050e3915b63a587788ad71ddc39d437d8f3e0df22b4c79f0e2d159e3d6864c8a4b1eac32644d78f461932252c7a10c9911ee3d4864c88f31e9c32644778f0e17a21e6c72b0799001e341800688eb19ec00344738cee001a1bec673000d0dee06380431eed0de63318f1486ef02f4773437180d20dda03fc06300fd01ee031807a85df01a41bc42db8c8215a20f8c06703e107a603381e883d7019c0f541ed80ce07b216cc0671d9907be03381ee8527190c23a428f8c8215b2146c64308ed09263218478848b190c239407980c601e203bc06300ed01f6031807c842f19042b541c58c8215ba0e1c6410acd05160328144828701940a1414980ca05220d2c64308f5068630e8f1882ef0be477a416d89ee00720a5c7850dd5051e26884d70cb104ee0bd84b8821712d425b83d708f1041e37286c48183195417240538f3a1b02000cd4b0002014a043c001199902160bb809c8107019c76740538256333a024c53100ad011e66780019a060002002c7770d650006000816d0c86190467d806502960064002837d1ab10016000824919f6190c032816d0296030400b8005008e051c03080491a323f1c6938f630a9e3f74119808300a605cc6af83a11dae2642029c04100a6021a041c3811a19014e02086a70f1a1aec7ef8106809301840008cfb0c8601940b6814b019a33847b4814d000a011c7d18d3b05b61a3c3cf869b1eea01bc66e404782da3dd466c40058002051c3218641008e3f74002854f1fa1001600282231a4d011e000816d045233ec032839f09490016000816d0c86190467d8d2700ca34940a5400182da190c32080530002027c05380a9000a020c66c8d3f00c63d4417780851aaa0e442928d230a9e2734024804717cd021611a8f5481073dac002c08300a6000405080a9000a356c321864119ba3f747a88d590a9e273404180051fba014c00080a10152356c66e8f511ab2153c321864100922f9c1aa8d62810700040538d3b0002028408540058002029c00283950b8e34ea023c3551a89001600080a91ab50006029816d000200141c080850526020c6aa81a1048a0a3c7d485251a6607540234083852600141c081c3000205b43208235058e0b2c2d682cd04fe16cc0d280831ef233d414680850276071410b8f051a3d085e0208cf0838b34f41c48d42810700040e180050526069432083810106014c02e86431a7e264468e81d519e626240ef89cc834b0e040b681c5042e069467a8d29071204ec6974293800a0a4c32186411f550a4e00283811a1a193c42c8293000a020c042838102da01043218f4b1a32357c0ea84b90826100467580c71a0a1adc35e879d0eee1a3436b804b1f0e009c28986708527001432186410d8e3eaa147c0050386190c3208d6f07163c246b3424594be351a10bc3810525071669f8d23045e0dea002c00100a6166400281c51aaa06841228217051e011e02080470c8619044c489cd0b2e077c2a7858f1e12334210bc001000a07140d082451aaa16640e1805300ba04d40b680410c8619040d282170a4a34440ea89cd0b2e19e46658ce50cea021a10bc005038616641c881a59a5608b40d241c5800a070c000816d046a0b2c0e282171ef20b64146c28d1aa50b6600280010386071410b8f791a41085e5338d1c838b16640e2821702da001411a82cb04fe0b1c16681c300ba010432081d51ea61b64368874b0f3a1aac3768087049605c42d987250b5907160b68005046a16640e18001034a0e547bc85251a6106960b682cb04fe0b1c16680410c8234ac0338b2d1eae07c468e81f3034a075410c8f72800b16640e1800100a6017402086430c820b640e28fc71ec6021c352879f0d86) (ReplayFast.packedGroup 6 0x18146ea85250d063f52438cfb31ae121be2fe8278887310e47c048678c1a107466348618f2218b2008c011033e21721f7c5e304fa035c1f748138cf20faa406c5850cb1004600881930f9100464068813090e12ec3fc82b70c0221842be856709ae1a943c880111d761084437886710e204e47cd486780d201941eb8f8f0349004600887f91026219c3008487056e21842be84a51d7e159c35282690c1e0abc09c87c31be23eb443f4df18f8612ec04a809100d2019c21b84b51de219742c581c491430a3c0e2857f0b5d219e3008487056e21842be85670d4a09a40a688670f8621dc6f882ae90ef09a47b148679ec621da430c60100d2019c4308269090e3d8a409c4870ff20adc300806900ce109c43388130c1e18ac3c8878f09ae3afc2b885770afa228410b858b0cb9204e21384870c02204a7eec59d0ba5219e2138487056e1804433881390263f6e26b8fd78f2218c2433c06900ce1ca415b86011d761e4426b857710cd3f56034806501ae09e426285fd093206927cfcf9f0acd3f4e03180671fa316241084fcd80c6019c12a8fc29f8f018c032849501fa05aa7d5c491086234126e6c1fb03ea37327c5c095012201a40328f8b096e0a326ddcdbb03ee38aa3d7c6010f5d3cb627085009be33eac3eb4dd580d2019c2bb857d10c11f761e383ec8f8701a4032848d07a20922008cfc70126024479687c305960042080c101050d00460088091022a046c6f887dd022e37527e3c7c31e5a00440488115023621b40488089087e3e0433281a29f87161c1074fc18cea1bfa7d3c47b0ce213fa3e1cf2d103e04047d387c31f7f183c13482871f2618b27d7ced10cb93d8e15b8f629f4f024404982cb1f4d2186433872910c13eae09c88929f5317ec13d4fa7822e046c6eac06300ca37527ccc60f1f313e8e37d86f29f3f1a947cd4f99850e18ac7c9c6890f351c1609c8705055d204e03480670aee15f440988149f1f12647c94f8b80d201947c3c3d704913e0e010804d1f821b2a796c81f02023cb47c148138e52204a438c871084e2232796c193101a20cc15a860f04d23cb27c1c0110122047408a806300ca045c08d816b0caa3e0443646878d0e0fb27c0c61f0c753dee36187b49ef3024c044825e9eef1a1423d4ce799ce11e27bacd2d07d53dce3008cc69be3187c21f86670c7537567068dd5029e37c27b7c22b0356072a7b5c03b00f53da62bb859709ae1ecc7ac4f638aee077c2528fa5055906c60d881b30bfd3d8605f83bc8ee30bc43b84f5f81760b8412d4f5b818e1bba7acc6110cb93d5e05d8f5582f202727a9c0bb1ea305ec04e4e879d0e0d147474f4f873e0cf27a5c5791b9d3d267b7878e9e8f3b243164f4385760b4a790c49308620f3c7904f2b8c021e4e75d82bb0f253c6615d823f1da51dbe3b785529e2b16f4788c6850f2d2b1656284629e0f00840374f0588be0db22f4c5e90dcd1a7e34f806e9e07089c12d4ef7844e0b2277acfc100d93bce34185249dcf02a41c186ee8deb00bc37a4ee180ce08b404e4ed7891e05aa357c34707ce013435780de8ddf010c37744f389e618942ff4d37811e02342d6417d82fa033c08a4265872e34da12ec265011a0972671cce31d753b3e20c8e7c9d9b3afc32d4eb988a23c1a75bc5f1055209da746c8f7057a2ba26e7c4df0a0135c61e2841907d935be75f8fac8e63192c1e287309adb137c7ad4d6b898a35a634187b88e6310647d683ed0e621ed26b3c2a91f61358e33386589abf124432c4d5b89220fda6acc3d70525355e06681429aab163c32e4d538be23c9a6a8c3f70bf214226a3c3d107ed35162218d229a870ad41584d3f8afe196269ec3a10b5d34ee1c780b3077934de17c8338864f198c32c431d863a003c1934d3388f61a142df4d318a6a332a697c5fb0a1d34b633c85249a57199432c4d29855218ea693c7b90cbd349624e847f0989348e24683d107f134863c88bae965b15d45964d1f8e5e1d6427f85e307d53476251846899ef15cc67b4d1b87a20ff268cc5370a11344e152827c9a23189c14a4d0f862a34361e783fa9a170c541ff455788f619d42ab4d098bf2142a682c3cf07f133fe24c829299f73edc3164cf78b1e155267ac6690cb133ce27581c299e30c547884cef893a1192675c60919d319e43cc862a99cf1cc41f64ce58c1218ac671c78f1d7e197a670c22d058d337612185be99b703ec1fe4cd989de13b400e4a67890e299a66ac3d104890a0e1278282939f12044e74b37966e0b4a0cbc19703120272669c0fd04f5334611f8202999f052c37f4ccd8d36159a665c4eb0a15331e3c9862a9903111c1bc4b2d80c2017c52f476f9f6e1dba533c05d00b60af40ac4a5f89c2155a4f0c66d0cb1273e1e384669323018c057809c90b30bc41a683368f6300ec03c47ad815202840538dce8f5713c40e147a989560f5c12247a782fa033c0a147a581a2050a05bc0b70f4700dc77047a187ae122c25482448f3f03340ba815d02851ca62c0872882db13e40b6479d80c605aa3cac4950cb10bee17e82fb0bfd1e360b480788dd700e4375478b80761c0a3c3c2f5063d0b8e17186588f0b026c1de477b87220ce23b5c22701761daa3bcc26b04ed1dde1c38e8d0a3e1dc61a783388ed70b7412d475580420d143aa47679e560b423b2c4eb0a111d8e114825a8ebb)) (q (ReplayFast.packedGroup 6 0x3be42805089846a175a843c139124d421630984a31f29420e6b484c2a103127c63f4cc78c1a331a83fc22303e10dfe00b801903e2026c1bf506b812e0264835507d845a41ee0bf82c6a0f315e47ed5077802e1bda52fc57514bd41d630a865ca0e7061c04e5071826a05aa837c4e70c161e24430506d9e3a273a0d9c1b30a1541ae0f8801b06fd2fce213842917e541a62c88ec0a0cf02f41df4fff8a563ffa832c6110b22196a7a5cf4b0b7a074428b5063817e098a830c49d093e312a82fc42108562f1282ec49d1fe1416e65b849d19513a1e7438d9ea0b315d45ce43c189920f04318455989ce165c2ac44c5893e10647d68d690989415e1838f0ca0ab14cc29350538b1e3b02828c42508322f6a827cb371d7541360ba809ca037095480d504b89ae3482824c425084e24b2823c425084e2ff2822c6090f5d410e1218d32a083088c13145578c06155a629c41f18a540fe212842708322f7a2f2c6110382179281ec175034540ee2c782c4a05b33e432e45578aea13842ab5001845e16b2663c421198d013e054804e99c718546714dcd805e40b238cc2e90e3136ee6e68dba85c302ec17044098c1a10220abc2b902ad00ae0159000914315d44505019814a01ba7abc2271ead34761e58d1c99df11fc67746e18cd21b823aac0a50ea91b3601086cca01b0e0c80c4fe783023f9a784c181201934c62c28d308f1b02bc3c646cb81421b2a774c6651dd133f602e86410c8601847848cfc9ecf190c7b3817f000133ce2c08cf28873199421c4d2d81de221216cc0331a59082611582d883d7157c104903b00f6003400781eb01360bba81dc08d011e07ac81cc01b05dd40de117809ca06b0e7420688589d8f3b1c101503388660fda818c6b70405373e0dc857d1b9d40be11281cea05b0f9c07042e185c2068a788c4eb0b02142a2dfc5bf1e2218c2815c0b300f93a3674682b50572242a814c2b505722432812c4812049409e81390290af230f2814cc45204f15cc2ba8c3e881310741e28408a04b1224499502389220fe277ac30713491d6e0108ef4815b02b43ad502187a20a4a80fc1811aad055e24181569d9b1824766501d85e21c5a80dc66b0bad4066174836ca02f147c7304ef581423bd402540d381a611c437b4fe787323f9a80ac66320270aa431c501184b6161c13145a989260b263348fee8307060c16445a78b4e026c2d445e58b2219743da86bd0d820a142f28516a01f12041e383ea9de73bcc264500d88de0512805c4991fe14026169870b1f6e2eba803cd23063d0b5e11f82bb05ad401625b8244a007057c0a2500183fa01c27ffc4e90a113ff625385c70d7d3fee34286a70b7a19241684ff983be3aca7fbc5911eb13fd6306862a9fe707747594ff19e922eba7f7c5870cb11f7624087dc9d9b18ac766878e9fdb1e4439783f09fd713842ba85009b2f13a42854d879b2e361a7f4c6090cb53f9e23784b49fcb10dc18f42ed892a0bb27adc16f1eb53f8e2bf82ee898b121426248558afa21527f0c47f1f290df6184837c9fbf162432c4fd5878a0faa2b4c56906151f5e3eb85f1024a3c9a7dacf311f670b447c7c6a70f75365e0e88d969ec7123c32c4e2983aa074c7144ef18b123a6669782769d17162428847238bf217f40da404f8752013c393471987060db418587190e4539861cf83389c23023c04685b09be30bcc1b84dd59e8207226b8c04302e63ed22ecc46f1db917562ea86530bb134b60568056915704d415748a98c4e17fa450c3071127138427f4885853a3cda40fc1791dc120661838d1e902b13a469640eb84de03ac13d47ff86220c6400e42058afa0aec0dc823b04091fae2228d2280ff00ec03f473780d2019c39b47e9846e16f2009c0111fa60a9400880130fd2025400980150c3e0cfa3f4cfcd0cce1f5c31d84530a7d14f62cb8516802700447e680131fa614f23f3ce3f1c92153c72940138126004c0e480111f9a0a943f388190fd6207c45547e780223f34152806300ce1ffc40a87e7012a024c3f485ab0b1a3a623ffc0111f9a0a9404a809300d2019c3ff8e611d1622142d588a90a9e3a623ffc09300223f3415280950ffe22142d547ff8126004c0e4881f0ffe3a62442c06300ce20562c182108fff01a4033858b0b1a1ffc40a481f838239423ffc583042d1ff630e87d78cce18e225cc30307f512c6300842b090e331a008c81f054a12c433680110972114431d88a10ffe151c04a8093012218743fe85b10596165c74144b9854a19b40cc80930122019c25c8df10fae077c6b844b9854a19b421c80950122019444984570272114431d88a1097238446ea81df094622126eac06700ca37f2449c2a50cda37540ef88931be331ac450c095012601a403385ed0c3a2282449c06900ca224c24582490bde31aa6eac0930122019c6b8c2cb1cbd0046008886c9a5b14b42844877890a181443b488d8a1621fe2fd827689630044258886c90ab06e428244b189623c7c42a4871887a3e0242ec61d0c7112c620082a5012a024c048885d09620b2c73f849f0946223242ec2a500d201943e1887f049217f43fc88511baa0adc42e848510e121fe42e87f9054a199c2008df10c76105c43f48718c0a34b4438487f9baa0adc23e87c310a21814292867910fe35c26f8c095012201a403285ef096e069243fc2b708fa) (ReplayFast.packedGroup 6 0x2a426cfcd9f1cca075472651c18b160b6a22ec6fb0f1211741574d1194b2165c52b411182223cec68891bf8462072a646cc8d049146f61ce8338a33346642c2850f237717ec8a75193a3723d0c8c951b9856a0b4a8dbc2b51f3522a613588a8a36b0adc7cd51b3891e0f740a091b3225209228d9c48f22fe0a4c17781411df546c609f829295232a2c5488427153546862ed91a10ba538a63028f689b1f0bc48d24d7b9b1e35ec7148e1ea35f10ac57d51ad851e16840f451ab8a1617ec27684ef04f646a6073801ca34f289c2138a20a34b09b4137801ca34718047ed427384e209ca517ca2f14c2109452651939402165c501506f8c0241ba52eca61093a29726c7d1931b1d46861ca83b884e709cc00e519f87260ee2830c2330395320e24f8c82989b4184626519d893245fa5a5cb4b1f6b3fc45568b1b056a3ed28cdc2b50cbe33e415851998076018c3c59197862603c48cac0eb04f609b400e4b4b9fe22dca5a4cb4b0b2e2d228c9c1d703a236028c8c2b5209d463e07e827ca31b127c7f84e679b42399c0ea8e50a317125475a801d01d20fe267ac49319e942ee0b581870ded329685d83d9067119863308f59194a127465a4f3b8c4e3cea82fc0ef04f940b615a902d05612b6656c8aba98b331645b08b81084a2e8a62cd05f0852109c5ab4adfa0ea19743088ade989b31342518c589b1f39047148d8ea31302ec131518782d219628c2c6bd0f69460e2498d2aa2db18248b65181892a04bc1fc507382f612da0c8c19120e545fe2478244a2fb0c9c2478370a2f709a40e08f0ea2f3090c7da517787ba0a4a8bac3db05dd097e111825ea097180c7a383e3209545ce5a8842316e938ee31185268eb707f43ad4e399c4a38e42a78e3aa2e30bc419d516f878e0f145c1446388c612928b6c6130c2a2b1a8b5cf8f0cb93cfe30e8665089a3cfa562c61309460f2c562865a9da33b447fb5169860e2f0a8b3c49507f1459615d90d8a2c7450c5ce4c4f8842313a663c601198d458627a801ca2bf183c866c4e10aea4332521c421084e290a8aec30307fd44ae15d912a9d9315d476450c5886634123abd0c50ead456635b87089e9b1a1c3184f2d815616dc10d8f4c9d9318ac7648f2c8ec31cbc8ac83ec8d470c1c5dc41d98ec21a8c0ec50c18b1e43028adc6130796128c562865ea173198c310829f2171456606b827a8dcb0aec3728f4286f3187c21e8378a2af090c2de514d887a18f2882c49d22093be677c88929d8f08fc76350ada29a0b42405c4e70c32163428bc1c10a2d0a2e022828b101530f68568c3ca2ab035c20b83eca2a710541ce84b4a2a3023c25b514f81de09ea8a6c6850e19452e04c83b88b7f090c2df43bd81320ef28a4c2431411451e8a18ba0a28b08fc11e899ca2870a947d851398a7244e28a0c23d0b7944fe2c79100a27b0a7c79b44638e7a118a89dc0f904f544e622982ab1ddd44de24f9064a26b090c4bb5133807605aa898c7ff0a1144be2c79074a25b0c64286512b84763ed2676c4d719d944a61cc82ee99d318346748f0c9a33161468c51278b0a4252892c5850a21447e865911ea24730442bb8a30a243003400d831ea23f302c23f8c08a23b30d42bb8a368edf1dbc3164ad995b2109454d4ed9822e3b6288cc4850902326a82fcb7908562d4281fcab308522a42646c399096d315e1e28f7497af2f5c81f905f18ad2f5e88c8bd71919446e23f8c62a2333134636842317912f5e20e842917ad32365fa841b1919315e62b841f17a5445e1cc910aa22b06447b5816aa227139c2c685528f3b01943ce4ee780c23b9a53fc62b0c1e183453f51118136023c12f510f88fe2a82886c60d0c1e2afa885c2f305dd311662285770ae628fa884cc470aee2902883c49501e211241ff5105893e2e0a881c585064d3ece7d9865ca2033c545d750fd873e0cda766c49f08423b32776c4531dd9311687e8c44a1ff121c49d50fd8af628f287dc03900ed43e623f8c2aa1ef162c2e95081893a420227ac62509ea17fa87ac4a3093a3232879cb6908fe2d9a878c90f08fe2442877c4a3190943b6764862aa1d712341e883f71a460bcc01e8320a1d3161427485290a113cce33b8f32a1cf24fc2438c38a1cb11241fc50e3a09e438625e90df85a63e3c79850dd9862121c49b50db96d2121c48450d984763b4a86bc5751819406e2c3901aa1ab162c11b85d68ea31d443184f478aea3d1c44948138afa135a3afc3071142204c3af50d3860e2efa868c425060e0faa867c5970c22196a866c1b91d95432e2408485184918fe331853b0c7d43262138ad2a18f14ec229863ea18b0f1423b50c3893e196a85ac58b21693f267e485daa1833ecc83a4fcf9f9e176a85fc67b0c2642f61e2849f080d3dd63028f74a177189c0888414a17314bc31c50b78c1618b285ac2370ba942ce20e8427190942b62ba90aca157026c04790aa8aa3139c2cb8550a16302fc12d50af8766174261ecc3d0afa28f2856c577147142ae12d9090a153143c2858537063d429e853892f090e302a853c485091224d2852c2370419428e2ba8b6aa1430744168509f8aea30c284ec5751881426e0598078a13315d449b4fd79a3e3f5a84bc1351ab1425627490938a52142a848c38f0736175a658c38f05dd323e6588419191d423e17c839705dd423620e8952a117)))) (q (q (ReplayFast.packedGroup 6 0x473607e8d22a39313c429350919d6a0fda2cfd0910b3e070a8e0c6730f6d46ee1ba8244a35b120c8d0c2b909ad0a6e14d877882230a7408850f5883a43d43184f8982ea019405e8f88a3333d040e64f0982e6100c8e340cf819e3c22357c0230d5d40062b19000a32f02cc1c78079001e0dc28bfc4eb05b540862469020a2ef3e3c8dc48ab84d222aa7ddc1391f75439624a80f121c9032606480c307d945ce2248d22a0171124805515384ce11da343c3c50d0e18aa8a5c269050944162c3866b04aa174a87ac79121531cbc7ea50958c22424e2c88ff71e97137c2bc87b30f6a1edc3ac86c10d0a3d2a83bc23d0af6440282dc60b0c5a1e3c75f8ff6a0170c546a34fcf84863b6a532c1b103e1224e2bf8a64814715d4449402b814600aa681c48b1a0529762478a5c9f6b162466b4d47891a351a75ec6211d7919f6021867c8eef0e0c3bb4fb1868a009c0264f5b80ba3d6a409c60310253d4e2618d690cbd3d0e30184d69cd3090c7694e5b81ee38b271bc03d063d045608a826f04f138b62229022966f2cdc3164dd184523d4a665cfcf0ba12b7e6238573189109361098211049a07c256cc49d1e6116b604b80990b59295e2478a56952316146654185830a0b1a52bd17f04921ea40c0809c849f2ecc2428bb883672a4456c4167a332059c7e9824f14ae32a40d94a57892a16140b390952332084c56f85c5049e141c52b8dd10b81353e0bc8ce099af13bc2854c9b82ea1bda641d0f51906326a2e6ce4503a636620d9c5850422093c2e6850b036613ac2e045cd8b0a084403382130a0e173452b8d4f0cb12d262778a568dab074c726424f8b0a0844109850f049e13bc27581f08b830844109824f03e113ce24f86d482cf161484a816682d709ac279416799ae17040b38193233238b40ca8c59145e0aec0778d2d02d62b6409a8f430e121c1c37d8ebf1f3641d42c5826519e62d22716c1950b82064c62c8baf0f361a9c8dc8fda9c47168433085d69b93077c1004dbda2e610742148b529a0712a46ac45c18b8216146818cf49a8307d416845c18b82335e2c2816701fa1e746548e6507f932a618d9196994b0c4c1e983fc94d315dc58b4a658b3a0b6a2efc57716dd17062c2909514d216142889199032617042ef8a6514d2059c2c2850f0be617ec27786591b7a07bc2e68d1094d316145348adf994a32a2534c5852332064c0b385c10bbe2994785850714ae07bc5b98a690c8619642e68d11025e417a534cdbb221226cc11d8cd715a21bdc6a04a65940e29345308a1d14d229943028485056a18442cb865d0f66442426b45df8b82161427591270a1e059c0c991990b0a2b7c2ef831f05e646b22efc5df007a44ec13e826b025e0b0c6e44adf89d628744bd8d2d14ca281c4f9917b0de61a2437d87bb1d662b7c0ee91c09b7730542428c3894af161485446e5a0ee07a22e0c5c10b0a46ec28545c19c5a14a42e086e5032646642c2914f0bfa17ec136826b0a1e07bc1618ff1060612648bf8a571b7639646e281fd1c4538b629482648b83161427590930b81389603491cc8b8313ac2c2850b0b0a059c32086590b8237461328cf29b9338dc73481fd1bbd36f60978fb09a23344472d8dd103f638b2688cd1103ea07f46e44d119b7a07dc7124a578c621e3c75f87910e5e3fc47da8a571a223d627dad00f093a291a681cd0300013d967c3828d1a130e4c25b4b4b890a2d8a372c167032646642c286e523aa1d345a580010cb2173484a8ad11a8234243a6833900321bdc805917e9a8303bc0b54d078112024c12d4ca98a1614442fd913b063d2d2e2c28b4b05de3296276850a969716142e686590c863e7252ec14122ed1d3604d91d08dcb059c2ef4661844608a416d45df89d619042c286590b9a142a264c22303d1059e24a849302ce064c62c848f08fa1954264874d224e452c517910905760b4c37286610e1218142ef8b490df631ec0ef82ac8e9b31642c291cf1eca1b4c2eb858b058a198451744c998b22f5c20b8585046e1d345688f1701363f2425a8529194a474c7da914b145e442482d86e50cc2165c3028c7682cf059c0c98493091e19542648a5d22122dcc4d98a41047646846a0812f1a6929762c291cf1eca2dcc52086d30bae162c330c6611f1e3d0a264c1670326124c24a848f046e474c6968a5d1695059e2c286550926059c8e4847d0991059e24991c902ce064c247847d0caa16143a68ad11e2e3f247f886310f361a9c294827b04fa17f42f8812f023632a48a98d072209472624a848f0caa064c8e984eb0b0a46b48e4850ea34311f48b28b72a327181460a514b975e1e6c3538d07a3260b1266bc2bb05a23b4c38486050bbe341c66b86fb164e07ec1564fdd8116452a708ce1123413d962c285291fb92b4604b8f6494bb30e452e849d15a147563888f028e9b02fc3a651d389d61614287850b0b8a33cc16d82f304460dc48e8c08f04b540660169018a39f16142cf909119e54736179801c899318c43cc86830992472e2c582c48993175c1d184c9195344746548b10a3930bcc8488370a35f0a9482f4fdb9fb62c042148b209fb7109c8d74ca98c023f6c15b8a3695a32cec6548c6310ee2b428d6ccf30b0a13ac8d690a9801a006c85451c7818604228e2c2550425470e11a82caa07f0bfc1b84e658bf2143a548d03f0856) (q (ReplayFast.packedGroup 6 0x190469f463d88a6188431e47338cd6161c12a85da8b4316843994f51a34a09ea79dcfa90a19389e2fe827a9b9713a4296912c9b7f0a743bc4cff84d60a7479d4cfba15a16f247dc2bd056a23ea491c4891245313603483991ea107d67138dd31b7e07d46e5498b8ca60b92430c5ef0bfa0a5236fc25505c9181e21b8d048a9b0c4c18d83f52329039e13780e704f5148e2b9911289cb0c541fd85f91a3104162c4850e8207446c08140df8d62037a081d1190c4617c42f78103020a148c272848f0dbe153459088610c0e3cc43dd86a71f26497452347939e22445a303c2690c0e17bc24c840305260a1c09a86f30df646d43c948618c621e4437d92650f273e4c523454da232041420e86310f1e3afc798849909ca123c2f78293026a041420e86310f361a9c2f886232232040c36f85230a9a3e4c4fe914315de2cfc4c5454d883a3b042c586310f221bec1e286010c0e17c41348f9b0f120acc15a81dd0a9a0a248a346df891e319459e90b30c6233943c884990df60a4c09a8f9b056a458a272c1050206188c2728c65192e42cc284c4a319c913962918f93020a446436f84e514a6128c67144e58c46446436f84e50a46041486586010bda43d418185090ae21e4c43382b724c11b7e08291190c461074272d267148d041e3cd86a7237104160818623190a3d545c281050a522ebc4e18c8b0f36090c3538edb165104163118103190a270c0828f9314a104163118f55170a181c15d843b19f61c2a081c60710c244640a686010c46181c37d872f24c63134588826924be10741e286311f32339476087890f1e041408184a309c2139437882850442041c3258f1b21ea0c2406e86ad0dbe014c0f1813d0565041e8fc8f9b03c6041c09e4c4d99fe31347f84cff8df62c84134848f0be217bc8a18b79056a0abc09a8cff1fe1498e9318c0aa4d3077c13482b70559499e2f88c4d22862de489589b8a4c71bec88c85ef24be1074931881308fa2c448659265a36a04d467f8ce4a4c70adc58852618be2450c577525f8c46306292ed14316f22cfc4dc511b8be2334a3f4c583241208342c587e8a23318945514f558be2450a72ec0ff04f531b688c911b18d938be11a8f549c4f389c72e81fb1c5d389e0fe81f71c4d32c636b800f1961496e2d385af07360a3a92cc421084e2dd292bc2f1066d40be14d902ea4ab13ac287524985e24922929c39908de0dc2928c4571db91c5e1aa87168d170ad4345524f89e2158c2934025814e009219fc39f067d1afe2cc86bea49b02ec04245e9843e078c2f4859aa4970d4491c5249869e405a207cb9d084e2dea205c40f081617fa087c10f026546c624791b09f0702847c1524781520d241d78fd900990eae5c583aa802b0af400a52458c3a47262ce91c89c6738cc72881d31b41490e81781ab11254906308916aa47f12d47c5809ca47b15fc33085a10ba548ee15e82b511e5234615d82bd11a148e601b8056a46f142c18e52358912303a3e4c47d0f9203bc3ce523380d2019c3924ed780c6019476b4f1b878a10741f64d5f9d763c6c75948518cd2357a3e4c7c909122142220c4910882342a39dc06300ce1cea918c441204548be154914ca45b122c32c522b8b061cda7e1cf1d08cd229e2bc8573114e1ca44574f198af63c62779c06300ce3f0a415c1df105502460498091058d00562438ef2801300540048320a0ef163c83b52298b0e0c9a913cb79090e242a876d0ed01452c7e58f8483090223da58fc8fb09122c7a878d0f1090e120c5c850f9a1f230d2394c06700d21ca2912c211244702c403c52218ae63dca8b5d16b2371487e15f848709ad487626d86570ba1486e2bc8f72a4333f340085217833e115290ac0c302e604223b4c6890ed1484e05983cd871e0eea003c3cd000d3ec60548fb09df315d477c52118c1e2cda907cdd10ba148361da85da9c7738ec1988544a417185415c8fae9f2335547c88feaa413160c903c4f105b5145e30c85168edf139c2c6876ea40b0ad475982d1214b0774852407380e6084a0e4c2b51da506b60e481ad04ed480e20681769bab08c46ea501fa03e09126e4c2b71b911be600686f8a40309b413b51ff84ba3e4e2c48d969cdb16242854e43868a39b26e8c3a11ba138863078d871f262eba6c3c1c1229535fe7108d871afd388671081d503a638ba710ce2103ae390a848c495212147f6450842921d947ee01e83f6a3f309a4156489389e2224a8fbc49507f940ce1e79032a3d716743d54e0780be01747034f41845e07c219ec39106791a2e3458eb28523181424484d6804b00948f5406d839e072c1488f408043008403651f5818e04228f9c0c7027947c60d881e8a3df160c4f051ed8c5215128f5c1d7009540761a5901ca3d3008402651e78af615e4514510b871e442a8f1c00b23c5479602f805d1b61478e00c83209e5b0e1c0fe8f2ca3c315bc35051df924a1274491422b89d214ac28541ab835608ac0e451dd995a31bc2138cbca2ff0e5c17c833e9ff716447fb82430f6e3fec3dd51178602092414991170a190a262c0917e808b010c0228288a3b7194c10651d98b0e0832119c233039d453630f914ca3af469400e80e304f13d361e2841d1e99475607b844907f50c062fc829304920c048944f7b9ef6197a8e9c643091e0c9a8e8c2bd05a5473e2fe85f10829) (ReplayFast.packedGroup 6 0x4bc62be857914594bbe2408bb6a5db0ad415c8906a5d7122448e52e98912121449252e78c1a0f147b9862b0f221cbc93284fd1fa9411e8238beca5cb15f42ba8a2a9247120449151559e6a455489e42618cc202c413052e381ee0ff2970c5430a154b7e5e9916917f946ee17f91bb003946a607c91a8a08302ec82050af8cd242ba96ec3c519cd22362c4888c88b7116c13d4cd381fa334c2fe91f686cf0d9c72852db8b060b6a96cc27b0bfa408a96bc48b222d346e2468d1aa5ab19a440652d3826a46da968c45706e1116e2fe83fc800f116c0034d418576350475952cf8b06196278ac60b0ae6163478a462f884218ba966c60f0f5d4b2e2248f239e4617f466952c9857a4022963cebb258b1e6c35391d0a5831224960486f81fa21bc8fb50f5891243d2961c49109b54b0620e8fd48fd703dc3f55133807a44ca95fc2b70572238a95ec571045e30f295dc0f71a2508be0e1828f045e47c295cc22d0301354657c83a5163133c64f382bf11c9194e0bb8cf2888f14e418a84470c6e194c32a8d5094a312541ff4a438bda17bc2238cf08a2f19cc28b49599486294420e8a46806b00d402b495392b2128c4a9504d80ca413295bc1c304994ad622a8e9597ae3a525eacbd5093a2ee2038c071075936d602d80611b6911b62368399207d4ace09c915aa56308ec1218a6a9717180c3028c7280e32e2c03852af89220ffa956c32d23494aae1e58b76a4f701a40b5927a925f190c2ff82ff87ba0f6c00e416b85fe05aa433c92f127e24c48128866a553107421389c2a54f0af417b52a593ca25ec11f89a2a0c7482417743af870e16dc1d740bfa0c6026c05f476f8c161dba10ec1a9043a078a951c58309f2079c16d52a1927a121c61b4e2f880647d23d2c17f0f490ce60458099077d0306060819b1c5d07160e2833904ca085c32b87a8a53f10a42138a26a53b0f5c20a529b982a122449f41c589ee0dd40e25299857e27e294bc0dd0d621a7403740bf817e0efa288c5890a6e14447da87fea52b17c42fd8526a52731042be8a40836b079c0da47678ece45ea7d1cf9b1f4645ea77cc6031df13b1637d873f055e179c7624f1d9e3a33ba799c48317c1055e7998156872b0e541df50d18a5a365a675cceb21a142261d28014858f0e6c1b84227858e089c84440d58bf617e408980d4a52315e4589528f83ba224a946c5a50f5544c67da9130a44f121c17b50599622121c47a4d279cf6398c2db8e8284930f5c1244ba1a44e122424289108da32c2c2138b108cf730442b98c128603143c92a83008a1341645d04249848a0f5c6ac87a70da106062f885f70bfa29920a4c181049103460688148880f4a3422284370896105c2848407082e127467244079846126c1e58613080e19ec69345099872306420b8508a51b10dc224833702ee0e74222928d19aa3092946c437089205dc19b839d08964a3466a8417086e18c43c78ebf1f5a305a946ccd5185d4a0e1d28c2481eb039407a801ca4fb02f493e51818c2214f285fc41b217d0d7e1c7835ea1a3121486850c38c26430a6e4c5771b91167e2bf859e802f005c8c0435386a64a32713c449250518f6151863c9ac719046b140ff81fe389a8a3c585228d49162979244a3d302848f451d984aa4762800c39b2001343e2198d0ea38b161c8e24cd5891a3352066c15d01991d962c08764a3d715fc8f551e580b647928d9c0b30f61219e30288668b83161c2e0517d9fc645f2145c04305151dde1c08776a303002c8d94e2381e2460227ac57f1c4509c613884f4a51b0e4493a4bd597aa127c5f04ffd9ffa471a945c4c11cf540de0e1828f073e40da936c0af0f611c4e1a58712a3eb05bc8fa402183ee0082770c17f1dc10bee2f685fb0be60bea7bec66724d9342e1788f7c8c0f03dc30344358892342a1fbc43507ed3d4e24f8f52a513161c3ca4f8f893e3e3a943c61b09be48360e0851884b319ac12c85850a6e48327fac49f1f2918be3178ff48ffb14cc3fe528587a24392941c0f5062e0fea673c60519cd118e241813908c53c5678a862c902b0c0c40a52819dda41d293fc59109be145a93ec3951c5d1c1613487049db30af423c4d5b9db2356a7c7cf311ddb3e3c8e84cc38a663bb236fc66b0dbd33066608cc30b2e3312660c58f0b22330293dc29d23ae03cc79b453d89ce14f252bca5706e602748d8c4ad236149e63018605179549de14781c3045e16ba907d20f0bb549d626a86d29db33b6426d52738a6a161428552718cc6498a937c29f0ef149b615382770be218ea935c6330cb10fde1e78d0507ee00f41788320a4cf0b0c73152558b024952932c2690f114786016830b23c201ba083c1070c61498e21f8f80a4c310847fa525f84d617fa290c66b1a7d08ce290823291e323c446782b5119923c615d82b711e1497615f82bd142546d615f82b9140d06060a181490302091277ac9af1dea26a28b1c0af00f9458629b8f10a28f14dc285512d86aa1c4a782c0c50d5d361e1c48f048a47077c29147699b0e1da428b4d638b06358a80fc26b02d645827c3d01f1f0d426e66c8104999b0ae46668156867700e484d40cd819a052217dc2fb06754466133827a8a9b195c2a68d2f9a5e09ea88bc6691a7d444e147839b1be1432e2138f72a15b0ae47b94e579cae38f40e98dae9eab15fc76e91ea9a7f))) (q (q (ReplayFast.packedGroup 6 0xe347cc8173093212ec23984a1091635640bb828c89430ae4307860112462f1c85682b325ce15d410e84a70b8e1b9a239c2b917962f8c148845d8c86122c2b889e087cb032491d9009169d0df67de91f48193064c06442b3856e204a068c37503850326064819501a240245ab918d1e4a2d4a068c19501a2032415a8b5701fa463464d843716a503460648195160246347928afc81932a243078af9032a034406482b318b22d5c671862b231a126424e879116a62d5437d848f060b22ac6ac42b385662f248c68bc51fe2126424e8f3d178e04d42478d588567413c0ddc42717710326134860f0c92192c98382b5105e20b462c8b5719c618ac7cc918d0932127425087910f1e2d4c5aa86fb0e5e1bc42478d5901920a1409a82b30352042435c8d1f060a0df2068cbcb25ee2d64823904e803f034400f8bfd180a2a6c58486030af206ec49682b902a22fac1f184a5090e1fac5fa43e39d7e3e94798849904923e6a0ddc0d1257606ea0e9c49d1fc106ee00f8b6101a22c240dd8bfd180a15e43018a9b03a60a2e86f8f3d0932092609a902083a72fac79292f108fe06545fa41bb856a4aec5b0401f81a24aec00f41518272120c7cf401f9512054400f80d103764bd40e9921116bd074e07b8579082e348c96c8ff1208a12f479991de83772a24307815115f2007c068862b0f221bec7cd813525f6339424c9021037624ac09c8be8837718042bc904f2359054606892bb03a6034400f8af902a203f40dd860f0c561e4437d8f9b026a413c5af8ce50af212648d1902108b22d520e9c0d1003e4aec9824151a5764bd200fc0d1003e4aec91d401f81a2054432480fd04922be415a82b7003e06ee20b8c9a803f007c95d8b5e803f09a47e380fd0c1e41a43188ec119ca414c3c8878f0b16165424c87590df63afc378911b05160f8c1f283d1239a408466a91f7026a0bcc18182b30a0a13fc13d805f034e078c09684e3234a1b8c00f86b308e606ec7cc828503a6030c2a28d7687cb28945f283e517cd0f8e56c84a307c6289c5f78bf107cb482427881ab19910f8e24a8f2117b62d4c511864123dd092695d92f682a3034453782b5257629ea068cbc3176603441f1815108ba212c304841724f210741248705109a2fcc1f28bdc909b15e442686a525d6159a426c4271f3604d44268489208921364908d0312491c1620b81b3151a0f9624587048493105c0a880d117f6411c1f28bd909161ecc25487a1049235541ba8bf89097105c57d8fdb083a122c57e870589521e8417c824888bb18c43c883e517662f042bc92eb23450f965e5892725e60a421f1c19302a20f8c545921116a10f8e22e83e3032a2fca1f1c45d0e0a054497a82c30af20c7496680ef07ca0f8c6f94705832a06ca22ecaf901a2054422e86310f1e3afc3c886fb091e2a247cd8f31026a126414985fd2285117657c815108ba2a648278b5e88bb18c482990690f221e3c3cd86fb0de21a9c3048b4f151247e4168914b048608fc363415188ba054457c445d88ba2c245fe8bd30e0a151418e91691d111c1615a82a516c111760688af9056a11740c9819518b1117615b848f0c621e4437d8705109a212c5458bd1144209a483490531d8233945e6845d179d21365448bc119ca1264760858b0c9218c43c8864b1a3e1e3c75f86fb056e0ad4247906920a62d3c869884d04d2287c5de8bb924123eb40ee8bb5212e0aca426c64313c2160c50f47058c621e4437d848f109a2fec5498a2904d241a48298ec119ca2fdc5fc845d8b16126490492a314ba07748dd82b300ea03e483840d1a0f20344584892d05723a82068c0d120f2248c636927908ba23a45478aff16062f445e38705123d2c0e30484271606067c5f94b03924615e42528fa51f362c0c0cf8be09607248c7ca8139033e477a57fc92324f22f8c7cd86a525e6159a547cc6d20f20344843845c91d32c0c5838579208911764919279151e183c47482691ee618c43c886fb1f362f8c2bc8bd108ba2fa2474cb0324362c1a068d07918da034447482b9123e41240cf892491d3067c7ed40d1a0f203440a8c2b91239034683c88e90c1e18ac3c8872f18da2bec4798aff0fba035c0a882a504f203442a28e1291d329bc15c88e8a0f3064c636445d99ca18ac3c8872f201e120422e84fd20892a3e93c8a9915262a3c83c5087833e06ca5f1d08717c531b6636923b1d4248ec977492392464c0c48f4ea1a4f22f4c5fe8c0515362c245f5892d12461c162bc87049d3b46843c84c6d85863a8474e9279032a31649778bfd180a269c63685791cd14bbe9778bae9d3b15140ca8e9c9d430b0c2a28ea3025e3a0274ed2f7260e0c741db8b4f1d3a3a8415a8d510d454c2611f82d0951f2a2c2408a8ea5df1e4493c92f309ae4bbc5d9530795f60ad45a852f197d642145ef51e7a5e2479c5fd49219242247a982ca9b201229ea981c48909062f1a2d2c5a30b4a0272980c1770f5506c60d881ee9f4f180c7d352ff89062eda97ec0f711094bee91d92f4a5db24742438bb8a47748ec9768ae4a35b241c57291ad16a93b8e0468ee2a5e74bcc5dd52f9801a07a264dc4951a460fe41ff83d507a6326c8998320a5ef2c0c15a8b58816302c413152f597fa2d649088a92924324b420e892083b306e46e7823b03b14bce2bc8bc09413234448382bf1411) (ReplayFast.packedGroup 6 0x114065800685030f1430782809d8b3aec3c8872f0c1e48847ea8c209a433f4c2c4850b0bf632a2669c57713d927ee79591a3056a27ea28cc2bd05762352204cd2119910a06273906f0a320a042044ca9a27646aa5dbcbb711d5239615e82b511c9232e15e82bb11952e16507890d170a15dc90f4a0394d2280a627cc4f126503ae0758d5b020a17ec72e43af856a3e8a055c0ab075d008605080208edf15cc3b74be39952334a3e1c53717c503d63e180f4948714e452140178032005a6dac05d1b692e2e3008b8a9d5f444c16d47698c321da21e0c64b07813a8624290ca94af0f5c52b4e1387ae3e1a523c669243904461358110945f291c5174d659aca45f26bbcfd30a99356e7e9909a948f469c94f842b148d1cce39984270842250247bc8f705724a6247bc8f7056e235269bcd37057e0adc4804d478572232a69bca030572237a4dcd02913722baa3afc64b23fa17843af4ae993d2283415b8ae893d30aec15a89f891cf239c15f89e8922349744884d21941e0afc486476189c21d82575d02915d532a67e38ca88ec30f148a9876095e7347c50c82b715e5347e15d82b51405338e50682bf1215336e15d82bd11a5245e66d8a19057e245a66dc2bb057a237a64dcc7915ce0ae448448198c561e44325864921da206455c82b516c531e615e82b511e92f7688f91a293ab326c4ea4b259ee64b34757447797c211da55cc307161511de5ee8a0a87c318042708f4707c211da525cb7f157231e45258b571649252e6348487129531b68298c6c91db23b4244848111dd23b6558848311d9244e48984871739335e3d98d5499932dd4148890c993740ec5fe4c87a5562dd2636cb6f261228f25afc93b090630aa4ffd0ff186925b65af88b7057e25b24a6c94d057a2dfa47ed1851aa9236e46d88fd057e27fa46dc2b70572236a502ca0512060adc4704a0585720afc5024c6796d60af449b4a01892a2802511ca2313512de62cb8ec096b322b459688a288c70f2c251846295672de449b4aaf955e2d645594aaf884e10845574c518cf6109c61b4ad795ae109c55c4867a04a219c2418c08980b301445d4c4f88fe24d2602c4831355300691a893897fb24ec2448c1090cf192c43349d593aa304a0a8c2b902a12fee306860f158125565c482bd12a92fe624a80fd08b60c5c187919497c70c548924a27a102289a5acc41d157d2c762888a1501c609ea56ac42716452a3e5ac8a8e95872f8c6064a8b95162c74633491fa166247a549c60b158528562fd826d04de1ffc68c4a0181fa43122e3c5c7186123fe5498a151225237647f88dd0572280247fc2bf056e23fa55bca1711ba0aec48a4a17857a0afc50b47a595aa109c55b427987ae423c122417f8f4a05fc6ab827895df0adc5774bf7862e0c3c8d24bf39546121454e40f984ee09f407c91a494db46a413d49e794da0aec15a89e694db29b415b89e897df23ac2438aa297d32d8c244890897cf192c8714be3891224da5f0cebb0f361a9c76090b505a12f76573926916dd2f4e07b917297a303cc8d24bcb953a12244754bc99352122445d407fa05601fa561c60d0c1e2b0a5e3c4a9026d2eae5d58577142d28b62488606925728b415f892a978b287c2bb8bbe803f18a400f4a29a5ca28a42bb8bf8976f120c5504a15857e28525bcc483184d28ae5158c010aee28b2515c5730af628aa4eac489127925be15f82bd12dd05262458148918b27544c788c507ca27325afc2b9056e22d25acc2b5057627fa5abc1df1abd094633582e503160942112cf6f04492d462bd8a3a963b10746434a8d951a30ca583cc13090a30da581c589042508960e5822504191e16046878491d34aa447443959a6e0e522eac4b30ba92c06213841d18312bfe58e842116412bf692c8b85083a2de24a2d11d084e448a399d08d128912c66198647096224e214ac5fb0bda0a5214bd1050e6649f436f4295852e2bf414a406d844a01b257eccd7237d2a66047809903452a4e15d82bd11b501fe03f86d906d12a3e50a82b715e12a362428c0e951710842138c5081eb112469180f51a8d23c6187918a909723c442589f585720afc4fa4a27a1de325a512c3d72361288e24289ac9443022c8a849e18afe16742e843fda4620fec1fe8433091a0d824dcc2bd11f126d632183d10bfd249e1d883b50139248e1818fd4923f313c63248e9936a10844dc484d857627f2425c2bd11e10c8619083fa905f47ec1fc482d892a17f4139831719b51c1606b88848dcf08ec76d40f5861e03d2359c4890902256a2e3c485181912868c68b8688e70bfc80f445d857a0a42218d2ff123910161818cd287cb0ae456c849d02723b143d942b3803e2f0a0ddc499026d007e1f292bb003d04de1e784911f5610c46ad401f95120f94064801f026e06ec5d94137923a2be409b8489176504de3008d212342117409b41c58c86122c4f0413785721bec7cd8139176d007e544860f07ca032400f85b30c621e443c786fb1d7e1bc448e8af904d2338c15c8ec11f320a147cd91f9026e11cc0e282b325d2121c5e442b383520e340b9860f0c0242b41598575043a17a437184df1f0a49942028108838b1bec15c91f903ba3e6c2c58bcb17da2f8c1488fad0a922f645fc8893038911ce31887910df60ae48fc8f9b027204d4134878f0de2183c1428ce31d82)) (q (ReplayFast.packedGroup 6 0x15d464d87ae830f032c03f87c3030e0ca68c88b12830f03bc307862d0f361a9c3c8876d0df61e3c2ba90ed0f5e2f7451181871dae09ec13383e10652233e5668b068653161c194920515722bea3e1c07f056a2c4c03f80cb0c1e0ad4325862d0f1e1e443008b0b0ec22c32194c26d0be217f424785870b8201d48d287c3041a0ca414147c38c8607745328a5f01360dac80240cb8196101607b844525b1032e03f860f080a2f8c3e180f701d6032c3d788b98aee10d68c889f68197183c316840517c61f0c07b80eb0f361a9c23e8435019631b4950445b994a116c18d9194819701fc06590e90a5240745f047c381ee1f0a437c12f1e45101620280f71936183c316878f1d7e214486e87af213e3eb460d48518c1e15d487692cd060611f422d440580fe183c2028c1b2322125407b860f0c5a1e3c75f845b06063d1c7d68b3c8ebf18a44a0842312411b164ea92cc8a7b302c2108c0687f7105c25c8315086a0fec32b8e64897312e42158423183112e65da842117711286307862d0f2e19cc607853d181e07044d440b785b202dc1094409881232142158bd88813108c7d68bec87db30c42108c1a81ff2c4c5ab8a3880ff183c57784a10ebe0fb407f862d0f2201fc50d8409097227d414844b996fe283483b89988813246443788b882a71204487407f80fe36f4307862d0b1224240a984e90a1e0c0c5b1848921ea2e344dc922082a71e5c3398b87119d01fe307862d0f2e19cc3c8872f089e12e44868a1b08121b142968be900fe1ebc671841d1e36054c6f346c59436214414886c512de202c50b490d8b12434442884892102233e5c69079133522867e98ef104ee0c4418c91a4897324344858919117212e420e852d1f26233c12e823d1ce503fe222849101ee408c65280ff10664652428cb7f16fa202c4cc43ed90a212843af892315de449c3078dbd0c561e5c3398791122a0fb44508a0f0aee1022450c60f0c561e3c39a87970ce6244c24488a11ee60a0455b48a185022eaa1f6c60f1b7a18ac3c8872f059222845c38b75171212241f6906f01ae44625c3c7970ce61e44397860f122612249608b859e360c0c06b8aeb9f520412491cb1d124521463af8585094211142fac0f7204617d442849238b0a19a41d985370dc23f2478b49159172411c48a475f96d6183c27085750c5a1e443af8aef0c02248c13d82670f122e1457549238c1e15d431687910ebe2bbc4918aeb95d63322491c60f0ebe035c577862d0f221cbc5f48f1b12452e161e289238aea2fa4488ce8d0f5d22868b78c868ebf128422280f709220ffc30783031e8e2daa250c4a11d622bbc30786010c561e443cb878f0f3219cc39a875f11422e844918b8512221ebc2bb8a1b119e283487a8281060643a45d5491199c6244485f8a0892472bbc30784a11d6218ac3af88a117421e5c339892313722e1c9108b8c970f449c5c4904713352d4e1818d5a92471d7c577860f094222845d08b5312462dee79587ae92472e84758862b0f221cbc5bd827b0bf63a34491810496f72e84758862b0f221cbc06b8f1b1d192d4e3af858915de183c2508eb10c561e444508ba10f1e1cd43cb86730e5e449c84b891321ea3c6c592c30301ae34ba489cb7d20522662450c0f721b622843e18b24914303ac7b747c3909603ae6bb8fd301d609ec652831b23491d7e30784a11d621f0c31587910eb21d7c5a98b8711422dd23afcaef0f862e8430784a11d6218ac3c787350ebe2c942ba8509217a2dea3e1c60f09422bbc07b891319361f0a489d0f11a360c0c7a389128f87428c59244a189422bbc30786010c5a1e443cb86730f862bf483f8f33171a2e142c4899b21a241e2799cba10c1e18b43cb86730f221cbc8408f330e5e2e8442590819fa6420413d85fb04de421a840c0d701e6038c78d9080a0ff2e843078b1d1ede18ba58ecfd316391f0e2508aef0c1e2f4c83f87c321e2286c317c84b0f5d1286577860f0c0218b43c8909b174218bc26b857509421422317cb650c1e426c5d090a5173a127c31750a597422bf4307862d0f221e3c30087611d19426e31687910c0203dc2248b6b014744640515097921a242c14089149adf428c26b44b9917224644058914814713843ac878901460f0c25c4aef832a35ba3afcdbd0ebe2daa509caef142542367e980e704f617ec843c26d0ffe0412840c589106e3364288913116fe2664296880b16f935be6b78b688ebf2d8c3af8b4e9adf420457e860f0c561e3c6b78b64a1032f8c5b5860f080b10147a3507f862a03aa83cc80b17110b26321848b0591350659f8a48931f35044c7507183ba47e2437d077119d0c4e4378fc7062603e2824c21120fe084a823c1c1230140ee18991a4a053139c906501f8a6e059a7f0d0d716460ad49664ae983aa398a175cbc90372234c22e8a308303161c04682570063060410640078c1e43b475d87910c0213843c482eb0f1e15d400383e11e424b32003cebb0f221db4596860f21da3b2401884e10aea2ba49668007144606e44fc4fbd932e06e45054f87890e468a78ad0a51e29286e2bb857314353b662b98ed89edf15dc5054f338f5e48842bb8a1a9e5715cc5b84f21856a0aec4fb4b79941612c615b8ae683c347f45a740cb8c1e4bb45bc84b0800f3aec3c786f10f221bec307860104d246dc6af81e124ca) (ReplayFast.packedGroup 6 0x3dcc2bb87f90a99001e02a80a31d761e6c35380471e4a001c7908017014622e402ac0a31d761e6c35387910df601541408589240a4b1c47a428180aa028c75d879b0d4e183c14082eb214e3dcc194d1d121310bae75d879b0d4e03dc42891d1126d0a0664d8055808e028c75d879b0d4e1e4439786fb0c523c9407780550b1204c413d92050bf604141818b0b201e2c3a02ac055008e3c940518ebb0f22183c0f08281223e3dcc2ba8c27078e0f042a542818146011c792805503c203bc3078ed7065215d48768ea1060600fc35141e1a1ae302c5f392cc80ab011c051860f00aa032615a8b128147183c0518f6f0192436c4258f728193028c7b780470c1e3c940f080c916c507865bc80a38146078486d860f05023dcc4cb8f2b224e2db47108ae68503326c0f0c0470146183c3148f2501de09ec2fd862b020a1e4418181310e5e2d8c8078b66826303bc13d85f7211a1624247865902ce19ba064cea116d101ce39d828300e60272051c0a301922daa065ca8f1ee503263078fbd1d91028e30780c921b6028c64d80c996d603242ba80471e4a03bc3078f7321da11f4181879d007e07845b140c9808e183c02a8b6a807f03bc01f832b1ea1015631587910eb2192479280ef0c52138427f830310320324195803f1ea2019c031808901261d0c105403f80ea015401f40a38c0218ac6b7879080ff15d48254047808e01fc06580a30262065414082eb0aee448c20e8a3285d701fc02380cb02620654051828106ba18a436292cd0cd211f4175435d857a0aec28c841d11ad0a0620b80f71a4611041ae82810aee2f142118a3286bb0af415d88d10846235a140d2cd0862108c4988483182d04c606580470c1e01fc31687910df604c44ac8ff9030f2c0457f41318146011c07b83fa8147032c023860f00fe18b43c88c3d014610140ca8131030e2b0c1f08bc8826311742df40a38146247c4ac915f11d1028e20b860f0c5a1e4430080f701460fb2065c0470c1e01fc316879101960a041ae841d026211742b98c208263011c1ae8429083a032c307862d0f2e19cc0988195050203fc2c4862912ae248445f857321a2202c4aa86c486bb01fc02380cb0c1e18b43cb86730262065414080ff0b1219ec36282bd129a1d7c45e90d110162522140c0ff163a449c250841d08522ed2098c0ff0b1218a45eb8b1d21a23154474880b151503fe07b80ea8197011c20b807f0262409c06580ff05021b1415e835d0b7f1074498435d8c1e18b43c78ebf225e2532140c0f725b103fe0ca80cb808e105c30780ff08fa032c14083ec8197011c07f864b0262105c307807f0c5a1e6c35380ef01963d1c1818a5111d22b3462a4131808e105c03f86290b0e04c416481950bea0d74204c64710cd0d76307862d0f220d7420e893108ba15d460d435d8c1e435c4884131808e105c30780ff08fa04c486e8281a14e3d1c07b915c8263011c58084170c1e01fc316879b0d4e1e4437d80ef01963d1c1818a51240a2bfa07fc047082e183c03f862d0f2203fc1f685750f5e0af4399860101ee028a07fc047082e183c03f80ef019615d47a387af06060ad452886d08197183c316878f1d7e1024965891e808f01fc2df8047050203fc06584890c1e18b43cd86a70262414c59f88c68263414c47040cb808e03fc0659053149503fe14081310b7e03fc065866908fa191c31482eb90ce190c4064281808e16fc03f8281188a0baa140c131008e16fc07f80cb00fe248c307862d0f1e1cd43cb86730f221cbc0c382eb0aee2f145198f0d05020c0c8748a3a85d7183c66d87ae830f448c28c87ae826316fc06581310c8e011c307807f0c5a1e4456182eb1d9104c602385bf0c1e30f431740478b7e032c03f8131008e2754307862d0f221bec2c4879b0d4e48143978fb7030e18041ae8b2f1db223e20c3c60f0cf62442023c07f026203fc0658047224e183c31687910df616243cd86a7240a1cbc250835d161904c607f8187008e16fc06589d4808f11f43348fef0586352c6ae8131008d061e2df80ff0196183c03f862d0f221e3c0c390270f5e0af43c4876120a625923b0c6010ec224c23c4c60f204e1ebc2df80cb1d19061e307862d0f221bec164818718ce4b3484c854b184e04e48db45bf832a03fa2a5c575162511de962862c8783183c300854a830f183c316878f0f2218042ba92cd1d1a1d844dc40ff819601fc30780ff030e429c1e0884b0b7e1eba1e0d0a70c1e18b43cd86a70f1e1cd43cb86730f221cbc37d8589240a0f049108b0d16162c64893828116290f0674689b906bb2e147ea418781fe032c307807f0c5a1e6c3538187078216fc00bd2cd17ba288c00b88cf0c1e18b43c886fb0c521f240b38537142a0b0c89d847719b23a8c1ae8d188b7f183c31687910c0215dc8918a3313ee0f142a5cd5f0a9649921e0c18700fe192432589fb05760ad4307862d0f1e3afc7d689fc830f03bc07f80cb0c1e01fc316879b0d4e1e4437d8629211a162413d92050bf6143c1818167030e0f043238a23160e16fc6a88b108783183c3d78ec50cf5061e31687910e5e192c0c38d510781061e5908fd5165103fe065807f0c1e061c61e8007214e18ba003cc3d01fe03bc307862d0f221804270827b04ce001c3c483c513d24b3451183e1a2be28c20c3c0cb00fe183c0c390a70652))))) (q (q (q (ReplayFast.packedGroup 6 0x103e30d8ff4880b114c7be43fb87f62dba1ffc3ff17b62f3c20c8bf087ff0ffc828841b19110ffe6298c6887f70f0462343ed8fae3bba1e0c3c11ef90f861e2873119cd0f06152812504f90df6302847b0ce20c1c27f85e31ee90d762c685148653190c2478fde843b191c32584b9189e3e1c2418c24840b234c2418a3483672c3c24188f483032d9c241890882a7230424088bc8263242c2418b7681e31acc62d8483128d03ae2418934808f191c2a890cf06d64672003c047000e2aa2023c0f1000e03ac02340f1800e03c40c081310c1206ca078c04701e2001c0ca8bcb008e0654003815306520f020a9c007008e054c2c280f1163a0b24304862d0f221cbc54e8aa1043a2a220d9c2050f5d03c60a98047000e065407880ff0fd6334c5db9044830315cc5554153800e011c0a980eb81d62f2c098c195008d03ae3f58195176d015615a8a76808f001c1be804717e62f8c5f74047800e03ac1ae800706fa03ac0d98629234618c42b8857319a61e445558a9d0e5e015413d8b49008e17ec0c085c11542041409887b0836703ac1be80070c520f8455781b307da0ca42c48b1d06622b5c3d28f150edd0fb64f380ef21190f863188007040a1e4439780eb06fa001c31489e70b120f8415a8a73008e04c453a43e1800e29f2075c0eb06fa001c07f83c199a64112075c37d000e03ac078c0ff065103ae00380f101d6279a1bec00702a62fcc5f78f2501e22a7c306837d1a46346c20b830321da2a921bed10f15450d7654e842715450ca646588e6840b239453e4153840a001c0a99044840b001c53e82b514e107e68648ab482a715d4552400783f2054c003819517fa1fac5af4153800e054c4ff82048503252c242848912c10816102800702a6245c3078b3702a6001c1028a190bbe0f820a9c00702a607e45f1832a83f308140038af30502183c316879b0d4e1e4437d92cd14063acc16881f914790a06102800715e6183c50c85df0f5d054e102800706520df448b815312c60a04244848318e21fac64f4281987a4b320a9c205000e0df4194860f02a618b43cd86a70f221bec3ac8c3d07da11f41e083fb06ba122414043fb81ee11141ff83030a0a21544c743ed800e08141be83e1922e4b321e0c8df0912120c52487eb14b10df60ca832982a608140038329122e4842194c205000e0ca40a9435d8c1e18b43cd86a71a8226f2194cd1f0c1e30f419487af065730442428c34865330f468f918f259a43e4175c3d11c450a0630780070c5a1e6c35391b9120108762148046840b054c00382051276183c23b4205832a08147928401000e054c307862d0f221e3c37886fb03e630d46088427162e09a48db8eb322963e641be821c840b183c316878f1d7e001c61a8fad183d054e0038b6e8147019c031821080ff109c827405581ae03cc0718b5307e1011e3ee8b25201d005e2448152800f011c003801700aa06541408c450c1e01fc3d74017800e011c51680550c1e06540f080170c5a1e6c35380a31096081481289a9167e28c2102c5850c1e18b43cd86a70f1e3afc33492cd0aee41d4168858b0b2e08dc51d85290ba5028e307862d0f361a9c3c886b70eb230f466d92cd156640947f582d1146207f410289a880ab011c003860f002e18b43c8879b0df61a9c02a8589032a4814051828105d64b342b98b1885d7183c31687910df616243cd86a7240a1e3c75f82bd225e240a051c60f002e18b43c886fb00aa16243cd86a7240a1e3c75f91271a9a41d202ac60f0c5a1e3c75f8047000e028c813805505024b348978af4850328b44ea40a38c1e005c316879b0d4e001c16481950502409463c80a28503011c00381950cd2161c51690d71d1a4b3423e865904f30b0c0004017802e001c307807f032a2fa45bd8279224e265c5b690b709ce165c28b879684f301fc00b827900aa2fa213cd0a32599078624584a904f101fe64d8055832a001a00bc007145a011a003c047000e005c02a884b00fe251485392cc80ff01fc215911d259a039623e860680ff03dc303847d259a30f46878bc480ab005c00380470c1e3c9402a862d0f221bec072807f146d0396307862d0f221bec2138a3100ff3fe43684055800e011c7928054807f284c15a884c802f001c023803f002e01fc07290a7259a15d42b98c5103c230c46058b1d08522ee20f0c42b084e2ecc58e90d681cb183c316879b0d4e03fc303847d01470ca4966407f802e00fc02380070c1e436c02a841701ee03fc686830300fe14243d7407f9df201fa00bc03f000e011c3078017057a028c49a84271d19005e00b860f1d1a028e20b80f71a1a0c0c07f8f4718cd01fe20b842b0f5e3cac5b58833169e144407284e4807f011c003860f1e4a03bc051862d0f221e6c37d86a7007e01fc2c4908d240a3f6a03fc60f0c5a1e6c353878f0de21e443ac81e1213e4b34511828100fe30c2140cc6516423fac850914a83c3109c0f0403f814603bc0238f25000e0ad401f908d1fb500fe05182b51622028c15a80471e4a001c7ed8007084e028c15a864b0c1e011c7928fe11e4a3d1c1818821007d028e00380471e4a03bc3148c59211a103c00b80471e4a183c41b8f47060600fa02acb63002f109c5b44007808e183c0518ebb0f361a9c02a80071096005c8538f730aee474446940178c1e03dc303847d05d6) (q (ReplayFast.packedGroup 6 0x54e0a98483091226da291c23d0b1a16f43bf87810eda1b04291880b14f11d0e3a18a1c8eaf2d442bd89ed1c4227da375c6eb13611d0e5438bad171e2bdc134861909be1d5c6e7473b9096238c50e922714c11cd647489d7138a10644df4731969207a2362c6c514811bae2bd89708b8342ec2e091148da31b4448d82b915ed1b5604683be8da7120c666464f8af61814252864f25ba32445988523192504c609892de8da30af415a890489ef0b6c10b84f706e11b162bd8c488d6f41ec0c2829281a30fb4033816d01a200721d0c3a124ed1ace466848913f11206240848909062912305c60b0c1e1e922e0c03b0b81120646a848111b11a8e11b90f68d0f29f48fc8ae68cf74274623462f85a2153e2be8a0a883b10742a78a1c8c37300c2cb8bfe8a9f10742a7460da37245ac384858b0df63fcc14445bf8b7e298a2fac265095e070a2f4c58f188d16fe65f8f19175116ae2df85aa849713e4125431b863640ea2efc3e315cd092e0b6824b00ce0fb22adc55b1635170685d807b01161bda2dfc2b705762bda2d6cc7d25ba32522d5ca07056a28722adcb73155a29047fc8c46888331ec2208b268a8b190c7b14395872a151465f424b8b4e05b42b0855b0126092a2a8cf2116f1153e15e88e28a9730342be8a308a8b15e4624451ba44a0832098c51b0a8a31ca00bc017026115161838c408a370c1c60a451990562012270cead178512e622583f90953195431d441d857e0aec48d43ff8af23b421cac57918810cce65a849f19210a062438c2484a3180c845414986ea0522125c4f707da3bec2d74235991a0a4a118c3730f51086610c857b0af228e210ccc3f0afa28fa105ca6b198a2d3465c8ae310ee31f2009c2a5002507de2c2850e802712e40c9801282ff18547c84115860e302a009c19f0025042e2c1841c80270a94043801280634afc8da890480270a6c0188f1f02fe086408592bb0a860a9413b820b002617ec0fb81150a190866152827d00620a9413b8219257603cc1998e37234a3bc40084219a576042c2a282b3063a042c1db8394841709dc719826d150905fe152827d2576042c0bf80f30a860a9413b80130bfa17c42fd91a52332399c0fb82f10a1907de1db831d05663bd42708ea682ff0a94079827704da05fc8eb806700c6082c008417f866600c2085c0311e3e0a6c152803102160e7413e8117024a473c13b410b82160a9412a801104a20b7408541158942363a085c29b0cd60a9495d82e502f20b2c21882350da6175c2c2831d054a19ac1728031086205e41658235045a08c40bf92bb04fa1b4c33585d70b0a066c8ec807d0afe195c2d982cd024a045c8478e1302160acc847811523ca07dc3d68e87049608620fbc1f71b3e12a414041f783ee28ba125c11507fe07546ce83431b3508661ff821904961a0428c834706923a1228ccd9d068635e46d183851ae1045608a8519068e0d2473545199b260d0c6c84115822a365228bc27b0bf639b228ac9371276234c49f915f11d5102e28d840a8a230bc477f44e589d6160481b41f789ca0d0c6c48d9103ee35ca0d4c1a90bd114262bf85da89ff09947308cf289cb364c6ba81f71b1512de25b84e5068e0d0c6d444e59b4a0d24753445b8a9a116a270c9ad074a26c2018c193006112de7548eab068a36aa018d2bb006111de0d58233051110764c586eb2572082a1ffc3ff1b0a0d1c72a43ff86920d0c6c14031854a00c41ff866b1a7e15fc14d8ae11a2617ec13680f32432475c0cd819f031616840e18375092d0ffe1528d13078212dc1e08d1301e62b84136826f006215142a187290b0249547128cf3251a168c0cd818b01390fee92d82da87db0b6c10b806902d90a5e15383ec822b390c73740779f9a0a5a018c2a509720a94018866b07820a6c13b827d0bfa17dc2f880d701e604540cf82e517ae11540cd8dd52572367c8ec80771a2225ec4ba88b512f225cc30684870d0d04561e082a507f63cdc0cf8455031604521fdc3c1054a067c16e812517ae39f20fdce1f1b8207ec71f4281918a260a129c58704aa207c106403184a600c41fd819f05020ffc1298d371a26035c62291a312d2324c63d83c50839045608a813287f7094c166862907f500c615284771efa067c0188545256900c6570826d0be217dc15280311de111de1e0921688c70ae42314395854a11da018c589049a00ec3d892230f0e0234018425384a60a9425c425384a60a9413e83950c5212de0cf81251d29094e25b83950c52067c5eb91ed054a09f406b90a70dd6094c4c58b031d32311418186091ee618ac7f688f684a7067c1ca862923da429c5eb82a504fa04940cd80f304ee09b42fd85f10bee17f43bc8a8504a606c43ae8c450c1205dc7b98e3909521b544b644b7854a09dc16e83950c52067c5eb827d024a47b40798779096e429c3758b030022311430484e11b1e3a1a270cf7320a624aa25cc12104f912de0cf83b6895336346d6854f1b4d128601e827c88ef3a446d083451d111176326872c872b067c1ca4253a4460a94778858904a644847a082108883077c5264253854a3bc42c48253063e0bcc3d89121256d0e5615283c117ae1154624839517be2fd42c7849f1d2e3a4c2d683a1096d0e56624845517ae163c74b83951d5a3a3a218c09b1f41108e11485aa883b4aec63d848919cd) (ReplayFast.packedGroup 6 0x72c5d787910df61d6430481e10f5e06cc09a8bb717962fbc3368bc6826b18243d7847d175e1e3c37887910df61d647cd91f9058a38841348ff1050a04d422c81dd0b1612640de8d59204a08140dc90cd10aa3b2c18184dd2066300462f88931c7506ce0d9905913ee19b45e38dcf066230020f0c219187a15f44fb89ed23f238840ee88931475072e5d7878f0c12236c11c87af043230f4589820b154905264b6814925762f22072c1cb03c211f44258baf0f221e6c7f886fb0d4e12640728bcb17d22cfc10283050d6508e65598b1315860f8c55241e191a210044258baf058a3fc43c8879b071a1bec35381e10a9e15f431789f713da08e41208fbf1eb63e6a0f0cbaf0f361a9c10c800716260784105cbaf0f221bec71091f903ba224c61d41e194fa2cfc4f841cb839611f43038bc88397212c0a4cbaf0f2226bc4098970828704c40a181490516082c0f081cb043a41145e58e21180108763eb8e2111b9072e009821d039631120f0c6090c5a1e5c33987910262050c0a4828b0416180410e824903c2135c3eb8d37208e2372145c01304eb1dbc57041e1a14e078458f424994d227da10ec01324aa0c4418c91a515c1082e5e4896d0026411437581cb942a2b820a1c1310396082c10e800724aa0c0c2c0884b0c1218b41628ff10f22162c24c86fb0e5e0a240a181dd23f20ab45e585e7208a20dc55583eb0eae15ec21490d113d50876425800717920b147f890450b1612640a186ea8417261c003884b0c1218b41628ff10f36162c24c86a7028620ac8228be908761aca0a1c28924aa13ac5a491470e62233c785808d012e026c1eb81431a060a4c1dc865509e9072e098814981ee153430341318292072c1058877026200c45c5929325362c6c2b38689002645b41368d13033e21344d98aad22f63e54196833282634a6c0189293171645b47d7858b1f2a126416185bf0e7604c422783b3148e14c417b874282634a6c0188b8b2526159c3528267063a04c44068e77063622e413a8df30d820abc0a791631bb1082e95d81cb029221dc13385fd04161e243f590e684174a4c8b6803101ee38b4105860315ba2d1c5d4828b0f49082e2b38f950fba1a9424c8c8304920aba0e5d16d029200c443b826f04da061c94d81cb0026344c0cf876f0ffe285406b92550d8a148c660820b06ba110466b84e6839705240c3916d10ee087494d81cb232645b401885670d4a156c2fd85850a1e09b413380310ace3ebc352858b0512233c0ee92d7055a1f7218dc9c5137e269c20d87a883970b0c01881ca843b232c884418790ee17ec2fe831b0a1e195c9714149843a05242828d1310ee035c0c386090bf617c42fb85fd07d214543278baf0f22180482288f71e9a2c348d0893087d30fa42048505833e429a204cbaf0f221d6482288f711b625b446e8f4d1b9e28ca1f4c6470eba152a0a4c8770bf6061c10e85fd04ce163400382c3109609bc1368baf208a1e443c7879b214e2f245e58be9158610243ac86f10d4e052478782d1167e21340e88a310a0a0fa46f648678afe167429890ae8b1b18242c6464fa57a08643278867112516362b88007109618b416287910b161bec16d81dd20121a1a10ec18710ee17ec2f885f70bfa4aec07b884b1c5a163432786090c5a1ebc3c78bef20b20f8c10e464f82ee4af22c6c5fd0c9d061e43b826f04da163446680130ede1ffc50a9255188a067c0c348cd90ee1634137826d0bf617c42fb85fd000e49542c087ff045e23348e59300919b001c2c092e1000e0b147f8858b09320a24467873106e6023404b81430526195424588cc8b9b1734718458d8b1a4aec00348d79c4227b2433c1ab0a62493a0e5c25d03961b1469c886691ab05cc7fe475d9e9a1d72469c2192089234642590448a2b30f43d7851512d9203618e81311c691cee39d8b728b7f2e2c161825d0b7e20340e58e2b1da606e450e48cf851233cc0f4809b1be123361dc84f4905720ac4fb473ba5364a4c4258b8b0e7521de13d812304ed1cee4d9873b047621da465caad163618345b948c78a6e4492462c23b1cb10ef604583bc8f93079c75741cb8f924a920d7c1af19b2024c0e548bf99b224ba370c5850a6e1b8245ec4371a1922e647181b912cd22d615e922690ef2e2c433ced316e51f269588bb125621f22406c97b137e279440689a284030aec1008851a2b22cfa426c0e301e6007219fd17f067e085a2eec26d229d154e2428a3088831db426b86050bba31ec220855280e7161c0394837982615ec518482b8af62c62410cab51c4231ba40cc2b51e7920363028f188c17182c8d147f99142150c44647dd8da22bdc48292271681182e30587ae8faf33c415b8d468f9308f450e47c383822cd23d6c57916d51ea64e28c57137d1e964b38add19424aec09c8f3d17511e2649f8483185d1e062968f928edf372c95645158a2a0afc15c89f684a306e412840c1854a03023b0d20103991d7e6478c728e6707746af464f97ee47522d6c9272035061e8538a93030d1636394831b24a9148e2c689c489cf324c65b841918f50d76362835d19264b7463d435d8d8a16b452085230c9e31da0c3c60106ba061c3998e9d0c590d7631587970ce61ebc50288dd1a6e139c1ae474397162ea44d1874317011d76519857d18351b0650381b9168d163639a92dd137d))) (q (q (ReplayFast.packedGroup 6 0x4162c5866909b60f64082815703423cd400984932476122c0c78b55132a241c5ad8ae514f604e47d1418f8926063c494924111e5063e15e82d30e0e3afc83a8f591529055e082801307b2472c33484db0926162c5b0892d02ae4a0454d41578cd2472c08283d900262d8426d8493125a122c5f5829d1e6e035c0ab8b08820b04ac082818f0b8a08a47af8369073e19a426d849324da02ec32b818d059e08420c7c105239619a426d84930cae162c2ed86e10a7614c40cf829d031e2b745d48cbd168e18648b5418f927e310c30884df155a063c776865c831f268c3b48af6820b09dc334832504d604140c791c305c90416135866909b6195c19285db046617c418b85310256472c249847d25861b441368d7b0fde04142a7426d84da12ba192c12b0cd24b0c2e280bb033e0da43b182f10942223419244af9de61cec10643d98cd24b0c257812b06820c741ec84b682570484095827c895f0d0433484db0cae449c2a084af2249150692483410a1e13b480b44b78682150418e84b68e7704147a045418682147c2a043d9896e16fc80b8f810c3e0f6408d84148e63127c84190c28dd74b4409e46c180be1d4a359c45706c10ca619482448973004c16140fb81ee03ec25c46a38cca31aa344c57b22810a260d582888d0f187429f45538c3a154a336d1771f59193e30e863d8a5e40522fec6630ba50ff630a88fd05090cce2c78783225d03ee2fe8f2681d30f4407d8333003a01941a680e907f905ae0b5862f9a5a10ea2e0c4951a46459c52883d50b8110ee068800682d718bc0b5862509e248cc21d882d136a3d5221dc43b09e21894320925e88770f3c21d462f8c5e224c2ce863983564a548a7462f89f647ac298862f025e463a317d0eb1db911061e284408c2f1e0400945df890a127c20c8d6b218517760dc89848b7f147c7a745bb87061b3a131c6a92019025e04b808b04c516b60f28210840308ec10045a18136337a2c6d2d705dd05e6046874a813b0274042817910c1146668380670fde211c40288c50a3222ba2c0c8a71165156e6708fb9041d154e29586388a9f26fc4ef897b1c52278a2a6c58924aa4122182c49d0609152e2c484ef0a1d10866638ecd084216d43a845238af6164429145438a7218f229ec57b0a473ddc8a0451d893e130c6b490648a2b16442dd44e78b060dd4194806489cb232415c899289c318944498209239111fe1508453002511de2bc9088862f198c29d863881f703ec18b91f688e7180c2bc847286fb15e41be44738c2e164424f8cec88b3154c51b444789c23122220c6031ad90a06580853c81d7313c0758280887705dc8f544298c8611ca204c1e700c90fa62c19107250a439418b85f90f923ad21f1c641259d002e03a800a82d719040b591ea874316842d640f58c8603d21aed209051e168c81f433b860e2d8a199c8f121210ca61d081c280cb123c52e806484a315f4128425984b238ea18dcae117a2344a182c49f12a10bd606880e704df09bc157cb6b259224da156c73311250a56560918d15a509c62b886490f1e1e6c75f86a70cba1a8c16841cb844a072a01cc039209103d61e8827101e909be6df80d119364024137428ba37229c2137c0d114fa2ebc137878f17d2177c0c0426f81a229f41378007175e41143c8854f0df62b9c34382c51c4207742c5920916d909be4be860f01a2265c316879b0d4e474445d425983564822126c5f9052509262bc8c3682930c1c0a4424189f619ea11cc72909c903ae23f80ea845f290c22341bd8b862a420abc2b902ad050e3ce819082173b0c8f840f38c964382032c065237503962138cea81c7184c7a940d1a35e034407381bd204e2ebc3c880e50c024aec1528d1315c209b40cf80e3021608dc079913f028503ce85386010471038e01c824c81a3472c07292a30b06344c57080e301e603441174239927a468458c422f8bf6078676e81c2837b03948e582550cd6161c2eb91af238a0cec68940e585360392032c06500d20a32072c0110c52344c07780e4829310a4674414393fe24ec8d08b16807300e40f0400b892a002c07d90ba82630a542854071814a01c2082c18d033a1682073c131036a050c69681430c5204c47e981490366453c69080e7020a17743ff8543000e06f43378329040b147c76e8cf2837b124c31485f70b1206f20f8c5a501a1050e09885891fa6050c89381f10bf609ac50a8105002617d400341f18262050c13d820504ee07c40988143043b449c2c484eb041749548b085f4840b004c8e282590e9107c614e800683c3146c3a4808d03e1050e0988fd3028604142fd84ed09de213413d41cb8f4e3d146ab41438262050c0dac013054a22820a1cdbf000e13ac0e5803d026239b40a18fd3000e11dc6c7864101c600f47368fd3036a213471282f50a3a33ca0e5c885026239b4003827b02863f4c28f8d8f241200ec8208b02828704c473685891fa618a42a187f906320c4414e8f510a3621340f38006826318a40a18d2d01de417c152813104f6001c2ee81490bfa17dc2f8826f24aa3c442c087ff036608bc2a181bd091e233c2d18df0837b19640ca866e8367451c0b341498bf613b42778a6c828736fc098862901c904c63948011000d0396098814301c904d695d8ac281cb03940a48013026a06cc198821c836727dc15f88f4826b) (ReplayFast.packedGroup 6 0xc0434b83690b3216ec724806905f20e5c8bf80850a3e14c472980ab033e3904111906304b900ae05e803d1c8e045c726808900560d041a383da805700b401a808900ae393c2668e4b0242360401581fe80af1e7c6fc81171c9a38bc77e869306c200b402b403d807a0fd417880b51c6d015e8f48392807b00f402b8d80807b022c725834b072200f401a80891a2e342c96a83ba811703346e0802b822e39341a491e90d2e16643478f97014200d425d83a907063924034802b0116390202bc03d01120d4402b4129a472360208bc15d031200d409d815d0252360408b83850706393c9018e4883130b94723415d889e00d208bc0350976045a016c02d03f904269258d80804338fc0108e40805b04840168e47029a00d40ae8189033237e408480bc8583392c6c0834908223932084c16f0212133426a8e4f1c9a38bc35c8f7123e6115c22f8ed51c910426063816f1b020284020805b1c9639441bd8f7f058204241c184011c920d3c0bb437b9b02028434c8f06858305bc7bf86ab06f6085413f82c11c890f66729821b1c8100b601680a106c100b601a802d1c9a04a40a68d810eaa04ee26a8e4a805b02f41ec84010806393c0ae8df9018e05bc1ce802d029a01bc34c8053027a115c09d43d9805a053434f8efd23ea0f621b1d1e901421c720b2c5b30b9e170c7208e5304363e32066c16506c500d6066803507570d5472840519b0238cc02841fd82ca3702092c39d20e503360668e47016a00d208bcfb10d2e166436740cd9c9607f47278385024a393426081171bea100c1d581731bf2033422b84a702421d1c6c086911f610eae0fe8e4f024a393472581171bea38bc77e86931f620d860908d8083fb048408b8df51c9636047d8868d1efe1aa40fe8df923ea10041b043939b820d8e044874886b30d6c728432b86b23942192c3631ca107fe3a48dc0806b049472680350756391c1958d81068e07fc15980f7006a393467f8bd683ff0c9407b83ab006a0cac7238e4d1b020d1c5eb80470112345407780131de233fc87d8c59145e37047228f191e062f0472090e9047607fc30589a6864b0eac7238e4d065636041a380ef00263bc450440358756391c044832507e60e4c725803506c30d8422b8d811f621a34354900d1c920e6483943f3864a0eac723808908023e0433186671dca392c1958d811f621a347bf84131bea05ec8fa81a307b305746fc43258c52022472783d91f02187c331832507b700d46c043259c9e393419284c1076e392a192ce4d08020eac7238347085e045c39c8df5253a3dfc19243d99c9a0eac7238121022e36046fa834708062ed21c9c39320e50eae01e80f70e050c067d886970b321a4c2b5842d0b761004180432b811200d2192d1f5019a37e218bc4c106c2393a180c1771c910b467d882e90ad21a3a165cd810082390402d92491ca6387c6bd8f2c84e702941d5806e817704746fa408b870e0e147298dd11c9d0226047808b011a264405d80891b8107f6066845708de403472440b5869e3942044ce41016a36040448f8303fa387a05ec1171be9022605e8e4b011239341a483168113394405e808f0112147c05a82d08113023c68b8301064a391c3b882f110b2144c20584111bea022405d8e408113022c04680890656370401d827305963912195c0bd1c96394c2db821b1c9e0e1c04f808f00b635c42b68e450b36151c95c82ef0fcd0c9605e8e4b068a0c5e05a8d80860302f472590351c8e0d1417fc12d1b01047e08f8df485cb0fcc1788e36805700ac70f42d19b02392c1a287711c8d0b3e3018579094909b61548e62849f198c42e404784da093c51182cf1b76011c11d8baf0f361a9c76d82e4859f011c136824f144608ec88f864308fa192c17f81b90b8e49bc8818bf3160e0b44384870d0df61a141678f110a561a242c88a8c85ff011c136824f144608ec17f832b05ca37240a5870d1db50bfe023826d049e288c11d81f3214e191c3258d2d17e608040ee82e50ece2a34449825d058638aa167c26d049e011c1958ff905c909b60c990a6822b0a9c3fe8012808f045422c82cf17e611f488f8643214e09b43338fdf0b8e48a45838d6306563e2c30a858f14460a9c00980f919ae1ff41ed876d151a3d2c02342cfa4de09b60688dba822b09b412781151b76192c9088bf2822b045422c426d9a5a429a08ad11f04da288c58381150b8e162417f8bf3059e3ffc2f28a8c859f0bfc5f98a23160e429c3258301059e2972180c1150b8e0c0423e90a71f161ffc1788317063d0bfe08a85c708fa429c7c5826b05fd0c5e2c4831685ff1884180858905fe050445f831780ea084482082128603152c7da853922410bfe31085890c860c5c18087870a723ed417f8792862f003403a91330a990456937811485cb2c442428b0a822b288c583864b17e60454167c49922f2093e5a58b68822b2fcc5838a2305860b3c54684fb05ca3a94299824f076e0c7474f8e9b074a0452172cbf3214e2c1c51182cf151a185432383170f6e1a1417283250656163c2de824316d10c9615590410fd10c5e58390a71aaa1974195858b0556410490442e58c8e121425f8cdd16c50b3e30a90928557160c10986e900ea1022136c459214e11f491482338bee359a114c61d0c6d013e1a4804e83a718540e9418f8556330a0abc7370b49)) (q (ReplayFast.packedGroup 6 0x4b472683e706862ecc72380031c920014725812d1c9a0d0c0158def005e0f9c38c84571a1a4abc18b8bb8800b04b405c81771c9a391c1ab8e511c3e00f40158def0186010c1f380031c920ba40178061009a001423a404d80063924174802b1bde0f9c017804d061a030c0db80e10d5a1ad47bf86811e1205941bb8e4e809b00ac6f780c307ce00bc38d8005800a0382025c02b1bde008c05480568093173c2e183d8807b0b646e0403785ce1acc80640338a5e093a010c5630105000e00180710006392c010803c805300ac6f780c3017500860108e47000600a43468fb105fd00a60018f7f081a04847274021800603346e080ab02b9000e01580031b8200a401980211c8e0d4402440218096053417c8397004237e401b8e4f02e200ac6f780c51c9a1bd435680530dd5012e0018dc1005200cc0448078805300dc72780031b820dac014804a806f0e640158def004237e406280031b82393404480371c8e013403e807b0db205340078d810dea3c141b886ad0102115c38f404d806e391c0018dc1011207cc026800f006644a46c08e1f0a8e313410a81e51c7e069c0f186e30d223ec4025c04b1c95013601b8e47073200ac6f780211bf203140018dc11c9a022403c814d0dea1ab40298169009a3e7422b813d010205bc3578df502323602026c58308da0e64034802b01120f8c626817b099e0794722872b05be0b6c1f684f7046a03541614037800603346e04021814a000c6e0815f000637041b580211c9602b4014cd81015200a2010c0031b820dac0448d17071e1764727802108d600dc0a680ad00f240ac6c08029001e029c1778e410b060b8c26c903c806f0084235802b1a46345c04480031b821764727838f1c9a0dac6f78037015a01e481591b31b0200a40078e4705ea029c17783e7129e39042c18d2b24523d8201bc00302be3702010c0031b82057c8cb400386d600dc0268e4f1b02393401580211bf201bc001814d019e04ca037c4cd1fcd008617c80a1005637bc0a78f050042022c7234037811200dc1cb8e4d005637bc7258003029e37e408c8df500de02962ec8e4e80df02941c28403017901ae044924a806f0d5c01b404d9b020284014403785f20e5c76e80370775012e04483ab1dba0be41cb9213006f16341dc40299c9239340148e4b098236041a48385005637bc0118056805300a4044912d1ca100a625d8e4d005637bc6c080230052012c349856b009a391c1a383e7006d01361c7802b05e63b548858d23009a0ecc0128fe3246e13ac18e404d81120d7c72840299b020224026802906960f32026c4bb1c9a00ac6f780231c8e0d1c1f3804d0d2615ac01bc42d08020be438b8e50805338cc012cd811c3e02242d985cf0b8639046bd8e53014e086c01286950d023e341238dc103e63daa001ce510052000c04487a2805300dc0358d81005637bc01480c31bea392c3668349023a3932035c1f300d6022408b825f03f5012617990071db900a6725802b1bde029401492968007392c0158def0052391c3aa90191b021a74358800306860122001ce4b1c8e406434e86b10eaa36040158def0052000c024ce4d01ba00ac6f780c3023d000e80c869d0d6202941f386f50006478201bce4b014a00ac6f780290276393401b8e4706860f9c80c91e10d3a000c06f4037827639342d98e4b014a00ac6f7802901120bc40848e49070601bc13986a106820d242cc8d811ca20eb401b8049098246f4727410985e204ec72685b31c9600ac6f780290212393c2608385248e360476e803706a2401a084c08b05e20224084802180d247a476e925308ae00846fc4177823237d209dc12d005637bc0148d8102760d8a0aec34d02ed04ee7258d810eaa391c2d980a50682022c17890351ca21ddc7278f070d3a1a847c28599075a12ec09091710a5e04a6178840708a904860158def0802104490a8df4822f360470f8e411af61d6a066c0890f6201a417980f881570c941798401005637bc04592030822393c6fa8173238e3bf434991e91b0200dc7f2408b86820224055808b025102ae1a080891c9e033491c80aa819b0d04179839704ca05dc01580891dba115c23580cd1c960f341dc91271f560c72066c401005637bc04483a3070a03346fa88d5074e02f46e0815f0f6103361a0802b08220b046828037063d02f602d802b1bde022406181730dde085482640ab9b02022c1a0826505e60e5c0bb82ef09e2022476e8d0320423564389831d0cae392c115850b01ce14a4223408b868205dc04492031c9a0d247258ed508de340c8cf4021805637bc0a780c50d1a1a3c0298f97004204f2038c38f06ce49d2010c02b1bde053c04481711c9e39141cc881f1eae0082016c089005a492c7288e4b005a0bc405a81771c920cdc1c08d81015200ac6f780230976022c7758e450e4e1a440258d7b00e21e2c6e0407180e207cc3b5408b805a0bc405a817721fa394c8b883370132022418e823901ce14ac2f4408585e202d419b83811c963604054802b1bde008c25d8e4d0692015e390804c805b00b472384bb1c960bfc01a8e49007b0cac0bb40359f623f642dd402d805637bc0168df50186391c7258e4d006a36047d8868f1eba373201ac3591c8e392c7268343005637bc1f38bb2805b04647238e4b1c9a0d0c0158def07ce12ec0448d811f62) (ReplayFast.packedGroup 6 0x31048058c148233164424382b908e644dc3d987b90d06177c39f8fbb0f761a9c24f811b02322d8c60685390a86131c16a82c30b72358426b411b822e04661178bd3184d045e89c8c0c8107184c0418bbd0b2245ac0098b4e8107020c24383a501c7107c07140839272020c48e4113883e130a041c41f0105043e75c86870d45043685c80948213180c36e40578aee015a082c06b1a4103ee00d8d6481070e94309849f010502b62ce80ac81c3160c2d640dd8576037205bc365016d037e30a860c81bb15ec66840d589e2092a067cf7b0f6613f485440cd887e39f2062c2a90625030e29585851b2d02f6161826c817704e47e18d42815b13c4331857f0a5e278405685d28173092461840b589d606ca00acbb1197200544b540b1967e0aec8188708815b198485840438ec2010a055cfb50a2e3c4401c40a78c0a3b4a052c52b1f250286154905e812b198c297857f0b3a491492185d281270aa407d40918b16194a045c61f0cc610fc69440898b224402043c58f0e61021696582f480e30c5403840838a3a191c28a40818486072203ec539245d01c6296876480df14ac114406d8cc202c2035c535203d01a63028fae80cf165c82391c120e9015e0ef82008097012c93985350cd2014e2f690128097067c0c6804b0cd2014c26984d1099604142c285d10a6e04ac0739127044e01a408d812304f6473c03340538b0a014c096812f010e051a029c6690b0a449c073819f031a014c26d822700d601049078537073a015a035c66900023f7a029c585224e0ecc3bd84b300a501a67418e7b1b3239f41a4861a80cf45c417d850e80af46f43b8805385fa143a028c74d0b3d01365748d98809713ac893858504150066309849f0031012630185251f4e19e41f740438382000a020c7290122146201ec6631f01008e01189dc806f15e47a180358e122b32017c58b1f6500b63b080028057011c769402989be0942012c0250052231c8a391270b0a0c64016802b005e38cc0988113035d00be0168029228e13bc89388c7004a00bc6bf90610ba900be016922f01ce00a48938c43228e17cc2fc8f11004a01b40178093012a22bc2d885971cad00be0149127228e17e42f9806d0056231c18c85ed0bf633640898299065e3d5a015c32f005600a48938f110cd6231c2c284b3199500ae012802d0052451c2779127039a35fc7198f110b0a00ac2fd914f163a2b44170402b876619a4015402d81ce48bc4d9402ba15e0e7c665402981ce48bc4d9833100523c44917804280533c4401280290b4e00aa014cf110052009412e9111084640bc72b402b9cea36bc0eb8e3c805348bc07380251f6a3a2c7368589063213a411280290056348428d402b840e35fc4d940298b123ed47889048804b48bc07380250052019c0318fd100c6019c7bc81f5100900a6014802b06320c440938f50805700a40938f3a80530d4443f850c804b0d4446340238b22163c4ed40198c0a3e52002ca81172e202c5cc40038032000c05a8e46800700947268019068200ac6f780051b02008c0018e4907ce0b441d58e4a804b0cac00cc0051b02000c7248061005637bc04480251c8e006420080291c9e0e240168347068a39447268e4b08220e4426a8df5077e030c0b980490b9e1bbc0538e40805b00a47278019004a391c0028d81005a048477e86931f620d4c725402d803200ac0128def1c8e39341f380050266043408780031c9200a4727838905d23604011830b0e2a15bc354869706da361c8f484571bf2400c6e04029803200140158413081a04ca00cc02d1c9600a400c8e4f02f613346844029805a392c0128e47000a36041a3802e803300b47258029066e003c0158def000a36040118d17003247a46e0878d0b92014200cc0031c920e2401483370032009472382e90d1a1aa41b68d8708ae37e40ba8145032a2f52016c0031c92009472380051b023ec401a868d0d1e12ec3548037201a12747274029804a391c0028d81000639241c8839d1c96393c1a28fb1006a2ed4346849b04c500960028d8105e20094200901d066e392c1c0839d1c9e00a472683490982012a014c2f1004a100419b90fd005204741ce8e4f000a3604200901d1c9602a47298381000639240308df502e600f40168e41043619f4722827f086100f60b980051b0202a47298041000639240308e3f0fce087c7e582e709460dba016c0891c8a026404d82dd0ed64044103855a804b00ac6f780051b0201040018e49011239449248e530716009472580a9007a00b481a84111c9e37d409080c302e61ae47c28ee70d823e5c10a821b1c8a38fc72082dd04b607cc10386cb1b8100b601680251c9600146c08e4d0692013472784c117710136002803d0056104c099403d805a00947258e5105e200146c09171066e2ed41ce83491c9e3934094852f0a56112c191811d007637d46e081730596168416e8e44805b12ec0028d81004a392c05480031c9239449248e53071600ac6f78023007a0e74727804d0b66491c726802d1dd61afc090404d807a009472892491ca600ac01682f11f5610e419a831d09fe010e0738cc0805b00140168445010900f672892491ca60bc4001802b066e1dc43d08fab08720c740738205224e17a462440259ca200140448391004a0eea017c3531c9900160358359005637bc72380051c96)))) (q (q (q (ReplayFast.packedGroup 6 0x174030805f107a2c443fd889b1a8615dc7e08554803b035404c801d1b6a016c030805f1b8e376c3888ee081ab026400e805b00c2026c6da907b1bb5023630f861d22fd007600e8edc80cb016c02f82a31b85007604c805d00b6017c00e8db11a9e36ca00ec09900c2016c02f813f003a371c6708dda803b190c24792291fce048400e809900b201940708a56803b00745108065811e023404c8583091e050c076806503ce084200ec099027e160c2ad801d08e2016c0308dda803b016404c8643091e48a400e800f0b0604fc07680d502664b6c0e181e506e6050a099c58309e20cfc24783e300c2016c2b28de30c6a375a06ac58300c2016c02f815701aa371c2b0832881ab160c1b990011dbe083a00ec583028204fc06a8133003a084c0f392a30cc2055c1fd41338b06050406a813f003607c427340998132161c8e9815f19fa198c94480470252049c39688570cc601740308cef093a19fc3dc8133106a3cc41e39155101104ce02e806119de1d14352813180be0472094c05d00c2017c41e888b1622302c8368d42813304a40af848f10b604c4434848f00ba018402f8831026638647008e17040e08b467081850d6e026415591748267017402f83a5109220746a186a50f763eb47fb88530662218a098cd3b077a3d92094c05d00c2017c42d8831103a04a442b412d80ba018402f8843104e2254094cf1d1a85049e02e805f1f4a049c41d8d431045049e39e805d00c233ba091c8251a862102090c05d00c2017c418886910ca33dc3ba811f8d4a04766a1881c823741ac1bf86f68227017402d83551b71041e3f88615233503f640d880722561f7a072c0dd22b20b5a03acf6719f9018e15c82b080770f04435400b8076034407e800b143e27b451b842b086a282a005c0fd09f618a415982f50876018c7e380fd020e003c03a800b01c206441b98cd501ca46f2083c2f501fa018c06884fb001210ec7e3811305da041c21586f923c6160c712816d03860a3c2c581dd1d9a046a072c06305ea125421d83e301a218a4072411b96ca2c346af8a9e82270f541e883d30226002c00e410781a2018c27d8009221a18b43cb867318322a8c08392871359041e06882f50876018c314849507c630cc072c16b0cdd018e02380e500c603f427d801f020e0c1c21380e5008e3f5c324904f0239041e07280fd00762ecc54e8107161638844d4410788562a7475d879b0d4e1e3c37887910df6183c21d8547181e041c60981171615041e44987331615039602380fd01a200ec3148c59023e2d8c21d82f501a2282c4198a7d169e160c30780e50676052431583c71fae2d943c88b670c9215e437d848f144a08c45b8828315ce41c410640fd81a201fc08380fd15fa046c53f878f1d7e3eb4083811f81a22da207ec43b01fa0bd208dc0d100fe2d94083c2f5020e10ec07ec11b01fa0bd208dcfc707d1045e15a8eb322962b34363410780fe1824316878f1d7e045c1408106822f2c447d68b0c80ff034403f8a7d15ce0cc45b68e21132d01fe17a8a01022e00ec19880d105ea046c03f8c0f153a42dc3c88ff10df6126424e8c09091e35649698b0a80ff109c03f811d8c621e6c353828a80ff109c318878f1d7e0bd421d8ec11e622b642c58499254601fc15a8b0f091e28941188065162a01d483480e100e62c6208dc9ed14622ebc213879119ca1bec24c849d146a123c6ac8551115627da08bc03b146e028c023806380c619248044063a08a0ad4588403b80764aec031403b822e00ec031811b21e60bac8c7411b822e15f457382b7208903f607e84490b81045e15d9008807715f430481f310961ebc01d8909175e1e3c75f803b022e230c45b8107097a3ce208bcbaf0f361a9c373905880c7034403182bb0961018e30480470afa1eba01dc14d05e9002607b84371f563c9405183cf1a1a018c0048a99023500267928fab1532343405183cf1e4a00ec7d580091dc6493408b82f10641046e288841480c705ec7d58d231e023c940d1403b81ee018c05188bd23c61be401d82f1003904660518fdf07ed045e21b83cf105e195c10940a3879e028c8ea41138036160c27c81e70225028e303830f079e389c32b83f501464652089c2db058e0a3a07ac62f05e9038e69a8ed2812326945e0823d2291021e08a852b23fd020e15a82f680e30aa4661401980e219b400c407180e20ae4243849f0106046404380911e621ecc084818f187502460c78aa708a60a82043c49f0c26197c15c84870f661eec08486a723722daa041c2b9090e020c336808681070534041811500e1021e5b58b4f0f5a180c1d2841f09e500660388487029a100400c80e3169e0e9420f80870e6202445b740e3822a020a00cc071023208bc00c84c5181d00660388019045e13ec7d687bb0d4e045c8dc8b6280e30ae408d80f501c60464621801900e2305200cc2b9090e127c309841902261d3c3d984c30cb616d400c41138e5e0a447ea85711029038e15c811b090e16cc25d8bc3088e038a07ac2b90236121c24f85b3097631041ca860308e60424207846318861d3c5568c2f0032305407a8bc3088e044a08dc487093e1082038c1190572121c805811b02723eec56287410b1e3edc9308c4300e2311a08dc49f084230ba08cc2b9090e164489b84730f661ed439f8fb71f7649842ef8119185e) (ReplayFast.packedGroup 6 0x1bc01a803f00ba017c031811f0e89018e02e8061139e007433283e30922213a01ac01d0cca0144010805d00c2017c03187730cfe025401a806f0906273c68e8075057a155c42f4075803a19940078075007620d403d883880df008442b403580960084028801d0cca018c3b9867f012a1dd4352803b006a0232031c01d0cca008402e806100be018c04a8cf70ab2022c431804b00de225422189cf10f1025602e80611122120c4e78d1d08ca21d40dd888281170174030805f19ee2cb42ac8b59111e218c4e7861d0a5e3c4c4394063803a018402f806310ca33dc2ac8b590c9e218a031c7450d4a00ec02e805f02460074030805f0ab2018a028c00f00b21f44028801d0cca008400787cf00ea017403089cf1a3a1f2c3e6807b8922046202cc021001e017403080590f9e33bc028c7450d4a014202cc03b00b20ae415e881a80c702944314059890e008400e803b00ba018402d8059107633bc3a2869b02b6035c89e880907ca206a02cc03b0042299c09386c8804300ec418802100ba017c02c8a670d923e9408e40598042007400787c500a20ad435286fb0f761c247d687cd0f7a2b3404587d8804301642c1801d001e01d401d802100ca20f2010c0590b060074007807500420194588402180b2017402f8d430042017402f8d430df61c2415a80590b060074007807500c60196332922c80c72b343f240218e0219dc15a8583003a003c03a805d00b6008403182c90fa23fbc3f2847d02b6035c89e8811012a0ebc4314063a45a227202cc03b00ba017c02c806500c6209442088ad1a861c0433b8a670592226a031c05900ca00ec02e805f00f60264031881a81330174098408d80ba017c4138d43108501ee02c806500c2017c37f87010cea19dc596855910c6007401d80a5107e228c53382c91131019600e800f00c2017c3ea87d900a21bfc33a8b2d0ab21f4c43185351f25016601a886480a3003c01d805d00be1f146a187c6806b00d401fc03b106100d6030805f19ee1dd4352805d0239008633186651139007601088b10076211400787db057a20a400e86fb006a1fb2010c00f0fb600ec4228021113e299c3648fa5007d008601d88450042225c02588a500be0b243f68803037215f410040218cd200843a286a5007f00744144021801e1f6c241805d00c2273c232846710f612641e581371111007601d884500ba017c6a1401b8576016c02f801a801f21ac01d8195001d006e2bd8ec6801f007414f801d001e0174030805b1bae006c707401d801e0b0c02e806100b638540af8dda801f007402e800f093249bc01087f51036202415b8f9b19f23cc2010d26f058600840078fe70932007402e806100b6017c01f80fd1a86466c37f87010bc218546d9814b0cfe11a40f580dd101e474c40b403f80ba017c08387f28043003c7f3805d00be00841618dfe8043017402f82a31bf9006e0b1913c801f003c0108163003644f415482c300be397a010c01b00b6017c6e280650585006e007801d1d86006c08d8471011a06c200dc00f02be006c007907d00b6378200dc565003a0084104800f00f6006c028803f003a016409f8339025a02642c888628133187482a403f871e159401082091d86034c01f861d0a4e14cc36a91f0807f218c06980590f0a042c30f8591007d01462af801d0042198c02885d30a7602640bc91d30dc9026629d8fdc80a30e3c07d84c88037159400e80990cc613d40f4801b00a2359204cc09900f6157c00e800f04ba007402c907d1d86016c04d80ad015e16dc6e9816124d502be02c843f007d02b602d809b0982377a04dc05b1bb902660af800e80f7003c00e855f01c2057c03d8ec302c23e24193878480f70084761805b1bca13046f481610cb218cc6f5403f893e221a007c01d001e008400e800f007e07b40f7809b207100fe007801d00ba016c02f855f0aca01ec6db8d011c3a00fc0568e1b0132098470585b7025a210c413848f1ab2466c3098886815b159469d80af0dae198c91e92f880f7003c2af801d00f602b411190b0815b02b405985fd1a7502ce02e805b1b7102be1c78d3b016614ec1dc40ad803a02bc056853b04c902be1c78d3b0226419a04cc6630bae13d47e2403f803a01643318d31007d01ee00785650abe0074057807b00b234c444c8603007d01ee03d80990bae13d478b4099825a127c2478098815f1954331805900f604b424f80999ab2221a03dc7f71062016c02f80e480b3017402d805f01a9003e00e805d00b6017c8f28e050132003c0578e0100b201ec0768e030982035641e8b110ff622746a18ccf01b901ee03d800e80b3003c00e866300b102be69d838f0afe13dc16d848f049901ee02f805d1c12479400e80591a7609747008dfb0b6e2004421823b136101662bf91d3215613da01fc05d00b6017c41e803f16221fec44c8d430afa1bfc352814b0ace037423e8d3f1139003e02f805d1c12003c44d858f0b2e37fc44e886321720b0a007c05d00be479400e8cb11c0201642608e03015e01ec007812f01f1026602e805f1c0a479400e858b01aa198c69d8e010266048404c41338b16017402f80e10243130470180ed8c66381a06ad1e519fa007406a855d230d038602e805b00be20f458887fb205a350c30886ff10c6052c05680dd113903561cd91e5015e01ec00782ee8133)) (q (ReplayFast.packedGroup 6 0x11c64c8579009100d6154805d002636fc00f8051004226dc62d8b630c0600d430e80330d4631840238c0b0af20e94821400f855201740098dbf003e01440078c5b16c6250c01a86030c3a00cc3518c6108ee302a01ac9b7156200d462e400f935624cc00f80530552004c010848900ea003c02f9263170601845ca861d00662bb43518b9900322e42007c61509120c1c86f91d10e121c2c3ac872f0d7a415c1f883eb01b2036c2f185e70792140c1438045036e003a03acdbf1541017e331837d1731014e02e80510042256c0788013172636fc56489c90c0a4a9c8e887090e161c1c37d86bd1d7e41d459991f922f601d464e405180a203fc0288fd30b120bd402f8053012a32aa029cdbf00be014402980a51362328c01a8ace80bf017c6df801300a20bd40108c2f13562a845b380a504862c3c3b38c2880e30bd4617405f812e014417a80210f0201ec02f807d18c6310c3028ed080bf0bd403d805f00e101ee2b98c2f185614e4788407185ea250c63180990a720a5c5b1405f80a21e04450809705ea008430284d70efe01c429c89d1188616442de824300bd01c62c480aa80a30bd4617807b01221014616807b045e025c0108051142226745b186050a4601c45ca405180a201ec1178097004228d4499857b045e01f40538099936e49bc6258ab11f1e3fec6058f3f18b9025e8128c0880f7024417a8c2d185e004c5b3801300a2024412e89ab00f63fec614407b803e14ac03d83b7250639c2048c2f500a630ba043c9c9166629543738b9280eb07742b8858b0a92481c64f4065866231fa02fc2a51735008647d805f0572262457682f5167611fc01081150f8629d202fc8fb121e017c17a895e80bf230423f8021022a23bc0e0895c805f309c2be8a348057247c3af401f803e0264057802b0cca1144154863b0bd61874017806517c900be057801f0056199415484510c76187402e8bcd005e24a42449263176a4acc582402f8056026400f8233230500ae6df8013169e017c0178925057a00ac30a80b10132269403a8bc104862b348608fb30e122fc42c586fb240e07748fc8b1080eb193c00f402f8162007c04d805f00ea00bc04389a501022c42043c0ad008d01d600f86030c0a2eec0628c0a80bf2694058801f055200cc5e0824300be0b3493380b1003e0aa401982b5059a02fc04b8ef71aa239ea02fc02f0162007c02e82a9134a011c0198bc10486038c769808724f100ae03a8bc1005e02c404880bb134a090c00f80a500ba017c01540bb856a29ba048c075178227ac11f82bb005e0b3400f825d00ba0aa402380e280eb007c32780b0805f02c400f802f00ea2f04029810d177615d454b4075803e15e42bd8bbb014a27aa017c649059a02c400f861d0c2a02ec05e91e7145614ac048802f00e902f600f8053021a28a205dc0b10176007c30e8bbb0af218f45e040bb814a007a059c6030afa4592058cbbd015f36fc00f89a50a2600d46df8a888137193c5e04099934a02642c48bbb003e194432b92291782160c0098dbf013602bc1218b5d02fe29ea057c099003e194432b92291782160c0098dbf0136090c0e88ae516ba29ec13483fc813736fc04c801f0ca2195c9148bc10136160c2b880af0b1e2efa057d15719f61df415a8ebf20ea29ba04dc01f0ca2195c9148bc10b06004c2b88b5d066629ea04cc09900262d3c50f857f177e269404d8bbb15f2015e0dc8056815b017400f40998026026204dc0130cae194400f9103013309740488dbf002602f400fc099178636fc00f409981ce2f0a04ac0790115024e24983e281173ed428b850b09da2132029c0530a6a0a5a029d26f0116014c29a8ad11dee0aa4740408d860a254a045c5350cc616142e980c30bb6012c154805b037a3842029c66300f2014c03c8e6c801f05cc00740798a6a14dc0b380ff169201e404582570f62162428385290bea4122045c0790a6a14dc0b3926d160501e60fb84ed0a963f4c4268aea801b08347a0800d00f2084a03dc6650552154a03ac4e90512149a01fc26b007600fa007c00f0b9501be0078f6c80c709a43018615078a127c7d68419019e103a030d28708ba415a02fc6030c0a2ad202ec09301ee354a02dc663218d016664e8f3f192d01468a29135142100fe72e8eb48077071c0f38722806b0704016c2a900590086153811500590076436818680370afc014400f80361e44007401b80ba1bec098801a801f2ebc007401b90620344007c03f001e008400e805d00be006c01a87f11d7a1fec53386c91f4a350c3f940358036008402e88190fe5006e00d800f057a007402e805b006a299c0ac81550fca120c24480d70fc635143f040358cee1c3c8e8800e8037003c15e805d00b6017c11d88510406191c0ac86770e1e2cfa007c03b001e1f1c01087bf00b6017c3de823b0036191c058401b801e00ec3e380210f7e00d43e5860500361f643de823b0576007476985770afa1f5469887d2806b00d4225801c806b007400780350fb2198c01d87c70f7a00843df823b0576068479a88630f821d9c3e24035801e00ec3e387bd00421efc11d805b00be15ec058402180b200d4010805100c6302c4458483007620f400e805d00c2017c2258b111a8602ec8ad86fd078617842f388810d7a466c30f92fd09321054080881080c700ec1ef8128806b) (ReplayFast.packedGroup 6 0xec7fb8e21006e2b6a01dc04300162d14948803a80ab0bd40038043001601266568b111c4234b45694035802e002c17a802b01ea160c32086010f2a024c02380d1009201545888b9d0c12016415a879109ae00d41aa827080ab015402cc2f5005603d404985830c821e54003800b0c5242dc8ee863080ab0bd401580f50b061514002849d1e91012601580f505ea01242c1854520ba0012024c0d105ea00ac07a80930b0619043ca80470086002c3008caf16222e7405c8080807f160c2a2848f0462289400dc283003500ee12180888057039c01b800b154a039c003800b187600ac07382f50086002c85b8e210f361a9c59f819315e100ae0038a3b13ee00dc46b8042801f02a40374007801e0654073800b04de04d407380f5001600ec003800f10ce00fc10c8048801f003c073800b0076001c04280e7001600ec314802b008e2fec00380f505ea0154449859d0a6218e202ac0d1007e039c0058219019501462788258807f039c07a803f00a2003c7f88583038a002c02a849f186101560058c1a807f00fc028c0f52396160c27881e0807f472c073800b007603d49158583000e13c495192db038607741ba803f0c460144433805305ea03a4081891f0c621e4437d918d16ca3acc595405380160a52028c0e700160abc07a84f10b06070c1b992db03ca48ac3148545032e19ba01fc0f509e2160c0e1837300764b6c0d581e501ce002c91580070a4e14c401f819705e900fe314866f0a8a0bd201dc26b0076039c007803f04320144029800b1a5a23fc86e8c1b198e30c2029c05101ce00ec01f8219001e002c69692bb0a0a236c48f91a280a3067c073803f001600ec10c80f509e218945d787910c0234b447f8051136a2b0c26b4051801623fc55988d2807f00ec07a84e10a62005a01dc0f509e2189432085ff0b0601441ae803b0f56168c0f2922b007e0a740ce809c807703d427886250c8217fc01d927a807f03d42c1800f09e2189432085ff07862ebc073803f008e014c028c4f10c4a19042ff83dd245600ec028842880a71e3c75f87910e7e002c0028a2708c20dac02987aa807f48ac27886250c8200fc2ff40538b163fa2028d13b05e9003e073800e8093002c46d90448087039c00589ae807b160c106806d0421002e00580379a5a0bd201acbaf0f361a9c76d90d5058900be1228004805b0654023400f85ea06540c98d2d005a003c03f8a83133e2bc41988e21174900b6696800f032a01fc792802d03f2183c59b82b515aa2c42016cd2d001e065403f86310f361a9c06482d2804309fc0218c428037476c0f28072802f36fc073800f800e002e005819505e9001e0098b6b019248445d7879b0d4e01541694005800e02840024007985e00bc00b800f000e006c0f98005004202d40168bae8037006c0178c2f01ce2cca00dcc2f002e003c0038641000a008401a85a9005e00dc00d8ac9192e463463f89c91e4a388462d8c9d084e0ab201bc02f185e005c007802117262a044ce91271c422e5201ac02f185e005c00780070042001405a8a54805f00846178017001e001c2bf8641000a33d4005402d8f361a9c00b8086804330bc0108017001e001a010c00f0a8e005c6178021173226c4567860f0c5a1e443c7879b0df63afc37886a720ea3cc459f838d1672388475981a92295008600b802d228a30bc00786090c5a1e443c7879b0df63afc37886a70042151c121897f1fee045c4c4402d804230bc304862d0f361a9c76d8b0e8043005c5b3401b81ce30ba00bc1930009003e6968005801e01c4202807100ba01440078071006a012400b801b0c063cfc0028021133a25dc4e3857d116900860108005006a0124038800f002e3cfc028801b16ce011c0598a4514a6131401b8a4f06f2296a00dc02d1591005e00280510042014c00b89c914aa2e4c0788c5b047618140178ed2802f014c01a8005007a01645ca80170036284202cc03d00a6012401a800500b227bc56588ed0035016601e8053006a001402c84890902076462e4059807a00140598a34807b180c0298035000a01c40078021133a054c4e58977007a15f4331853b1ed222d476989cd138e08dc1d9850880a701740384049a4de01c201ac90f006a36fc47740359182001446c805112b601c4007912b03b2257479f8331011900160288005184d00b6289811500b22e4c7c78064800b01c4937800501d600d43018021185a15e44d58e69005a00d40028c2d01d60084167864d00e2003c2028a8124fe2e52002c035005a01c4007844d0cca3cd4024849107c6017c0028ca3159e019c653400580be01448138071001e11343328f351efa008402981810009017e0108c050079014e028902700e2003c22686651e6a00841218005176e43045af404980e2003c2268f7d006a00b43018021012e30b401e85791cd22d9a002cf7d0c060b3c3268e69000a2e5201ec60313620ffc4e5403580e2003c29d803d006a0aa4774403d854e01da01ac071006a017424b40358b0e49bc01a402d80e2003c08a861d1e7e00b49378c810b0e125c01ac279064d00b6038800f1e7e03ac08a802113562d9c01b8c2c801f0bd4617801f00a2008402e82a9001e105c01a841b084a00f40168c7f0872325a01ec9c10872271a016c2a91b7e0124019803d183a00b40e08abc8093007c18382a9021e))) (q (q (ReplayFast.packedGroup 6 0x19439a80cb0075001e00d8013001a0a6c0088277142a0324133802522da001c196831a800f0014062800700ce024402980bf0881009600d8013005e14dc012402f8036004c006819317160324002833101460312016c19f003500a6152801b80ea017c014809b003500a602f8075005a006e00d80050205006e02f80391a5a006c0178b8b000a026c05a84d70e1200a48dc80428053006c0178b8b005200e400287050da500e600d802f005200e45c5800500fe026c0a88083008500e600d8029005e2e2c0028039007a021c03680fd03a500f60238005010500e616180010b5100a600d802f171600a2017c58701e900a60148047000a03f417b80748053034433480d51fdd006e042801b007e0014014809b016618142b386a509ae1bcc0178dbf00d900a604d80b30c0a135c384802923720162014c09b21b1006e00d85850082059c0358a151951006e5c58005003602a401f802909ae159c37987090d4a00bc59f807a805f02a4044806122f649a48fc80c5251e005a00dc01b0c0a2e2c04b80670b0a01ac1358ca8803702a400d8029800a03fc01f80470096445c03d807500be032402b80168037006c69680548037001426b870901f600fc3738106800b001404e80a5015a45846df801300fe01d406f805e800b15c401e8005017601e47da81050072145a002c05f0036053401e80af0ae219240178085043a032400680d1007e012403882d3098a1c24385870700ee1bec35e8ebf01a6018c062802922f618447ac807f0cbe162c313826b09324a8c13d81cb0009018e2788893115207748fc807e8093035488b402f807a003403a401b803603e4037401b807a02bc06886470ae2192404c808500de025406d8cf51a7e0324038806300ee034c01780e101ba006a017c0db005e001407380e5003500f605e85710c92030c05580a1019e01d402f8dbf0586012430a84eb1362022c01e9255016e07748fc868b0dfa1af4080914a815f02bc00680cf836a02aa057c05f010a0f1c05780cf0156028406f8074820307440ea8d7c819f15c406780bb01eb010404a40cf8c2a09a432285710c92033c32e858b01ea07748fc86fd0d86137492881c281eb185432e858b24a2085a067c6150f661bec93291f909ba07749288724817b03d40678579019216cc30b80bc81eb16cc05640cf8b6602b42bc80c90ae6005c27585b3007a077402f807501ea1a2c05740a7854a001a051c09b006211ec33884df00431404053807a8013017406780c90146004c3018f25145a0084067805d0156002405240cf81ee028c02e80130082116a051c0cf066201742198f2f0146040495d80b2820301742198f2f0136032406284df014602947d383cf0606475207fc0ff0926036c24a847d00be042c0808085007e01ec302916482172d8c043860503a6041e696806c8203125423e810102070214039803f0c0a0202080c0db0926125407f8071020a2e2c0e980f881ff017c07ec2b500e902be6df807e805301d406a80c50c0611f401f807100521844336916b010646e403d80770b1602bc38592a30d7a45ec088807e81f734b402940f99a5a01fa07ac07300ea090c01f40bd817a0a943fc40bd8156032405e8073212a031205ec1931362026c30180c5017a3b42079c58f00e50026006800881b3002c06c83f8803f0d1400f40f1868e007a077c349003d03b622b84b4800b0a4c00240eb851a0012074c1a50009039e1b9800481cb04fc00240e388de0012070c4ab00090376256800481b7123c00240d9891a001206ac48b0009034e1eb800481a3190c00240419fa60102067c22f0039032e24283e0818303cc17b40b9838a001204dc09b0171029e0dc803e8137029c3f5809a811f1eac062402180ea01c445a806e801b004c0068017004247640f2818b011d00d601a840f0075023e7e683a08043003400b85211f9a09543358587076a175c04780c0801b0034152901b076a0ec412986de801b161c12a85470326066c0064007800e0082064c00718810076003801c802b001c00a4041800e0102062c0071885030e0038580817f001c2ee40bd800e139205dc0070cf502e60038788816b001c36840b3800e1072058c007088d02be0038240815b001c36240ab800e0e52054c0070b5500c60038030814f001c94d40a5800e4a4a050c00715bd027600391088137001c8734099800e21b204bc00710f9024e0038c948123001c563408d800e2cc2044c00715ed021e0038ba2810b001c60a407f800e2ab203dc007148101de0038c2280eb001c5b94073800e3122038c007187101be003893e80db001c5434067800e2aea032c00713ad01860038a1c80bf001c58d4059800e281a02ac00714f1014e00389f28093001c5714043800e246a01fc007136500ee00389c4806f001c4bd4035800e2612015c007137d005e0038c4680170f44002400781ce0bd401580f5001618a401a8655006e12ec69680ef0f3a0344337918d000e109c01d8005007e2d94595919100a5001e00b82f5006a1954077879d17f234b4003804300162084591403b8c621e643418d25006f2ebc17a80070086002c01b804901ea00ac17a80070c82002c0c985a9174a416c5d340378f361a9c01582f501ea190402a85a9006e001c021800b19763f3c5a14037805603d432082f50b521e3c75f80430016) (ReplayFast.packedGroup 5 0x3600481ad0002003c0068033097204ac0098003002a39dc008804d0b42495a00ac001001a00cc25c812b1b32001c00f83b71cf5004600080331362001c1db812b1b32004c73d80ef1cfa3a042df88590b42349a007c001097204ac6cc800f000200340198007076d003600084b90256366400680111cee03c40664011800212e40958d99001a12cc007ce7b01de0332002c513000a04ac25c8d99001e00368b8833d001a39da007c005097204ac0048513039e003c74182651d02004429f8cf30b9a008a008d2710001003e0008513073e49c42d740058002002428981cf0006001c00284011e3e21c48a683790caa003c794817b1a7a3a0c110832f06b61dc41aa841301da48fc6cc8e771cf637dc04f8fb1070e3d6c3468e0d0d52038c8068e78801f00040028f1f058600042898005001e10f48a68009039e000c0038e831cfa39fc197835b0ee20d541c68d991cee39ec01384c1009e0704551400f80020de4004832f0b5d001600381250002144c008917f1efa0024002817d0306383473c8e7f08be03a407585ef095100160028011002a39f46fb84031cfd00160028007024900160008513000e004431f800f00023df40028355002a39fc9458e7c802b00047be80090dd90046229800080130024003905f1dc5003e60e8abf191617944e1400d803e39ea005c2c300130f04000400780021a8c75b8000800b0b0c7404001800a0074000805f001e0014004800d00ed00060058669000a12440038dbf058600047f78011013602a4052800f0192180c17b400b832a002a008c00510de463a006c66d00e1002e0078007016a02ac04d800b0192180c0028009210a024c04680810075002e02f80050016001c05a80ab0192180c04d80f725fa396c06c800d082e112404080b10029003e0038074801b0014004803500c9001e95d800580360a6c03f8011007e021402f8615000e006400680170062032408486f304d20a140df800517163e7c14380c7008a1ecc798817120ea164c2ca84790d760084271807b02121b6c11e81b910aa076c6998309001d004601280c500360034009801104e90096003859100be001c00c800d0c2200942f2805300ce0adc302853c804b017c00c800d000a00dc01582b700d1006604d80178326006a006c03f00360a6c03f801b000e0064012858f002e160c00692510171009600d8193004a001404d806f2416017a00cc029004a01c400c80470036001402f920b0059006600d8617000e16cc2c580f3002e014402f8077003200b68d7806e8053006c053807e804b1814042400d8b161644047400780e60014014802d004a09f406b80070056)) (q (ReplayFast.packedGroup 2 0x40078005002200240068405000e32cc5cf82432312398a001c0110012003c0e78003001a00041bc914d1e3e46241ad804c802300040078d49001a0014003898113a6004478f807d087a0de44d089d91cfa26c42bc80c1056a2632008c001000e003c00289d3001a307402e84531d9e26ea007c0011986) (ReplayFast.packedGroup 1 0x82a90ef2002c000800d00b60004007800500063074008800d0012001c009805d08a639f48c484191cc62d8c1218c7480270004202800c800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26169 : (runProg 6 (evenMask 217) (s26169,get4 s26169 0) p26169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26169 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4243,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1098,(R Z5230 u93 93),Z1098,Z1098⟩,⟨Z2189,Z5702,Z2189,Z2189⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7338,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4595,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1355,Z5435,Z1355,Z1355⟩,⟨(R u62 Z2354 62),Z5792,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3326,Z3326⟩⟩,⟨⟨Z493,(R Z4975 u93 93),Z493,Z493⟩,⟨(R u65 Z1704 65),(R Z5525 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2582 u52 52),Z6281,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3595⟩,⟨⟨(R u71 Z746 71),(R Z5097 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1977,Z5615,Z1977,Z1977⟩,⟨(R u126 Z2803 126),(R Z6808 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4384 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),Z5248,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,(R (R Z5722 u38 38) u102 102),Z2248,Z2248⟩,⟨(R u121 Z3048 121),(R (R Z7499 u52 52) u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4680,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1427,(R (R Z5456 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u63 Z2411 63),Z5826,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3380,(R (R Z7789 u31 31) u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4993,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1761 u102 102),(R Z5544 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2646,(R Z6444 u52 52),Z2646,Z2646⟩,Z3663⟩,⟨⟨(R u80 Z804 80),(R Z5122 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u71 Z2023 71),Z5634,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2855,(R (R Z6846 u28 28) u52 52),Z2855,Z2855⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4455,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1199,(R (R Z5266 u38 38) u102 102),Z1199,Z1199⟩,⟨Z2279,(R (R Z5741 u38 38) u102 102),Z2279,Z2279⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z387,(R Z4913 u84 84),Z387,Z387⟩,⟨(R Z1600 u93 93),Z5475,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2459,Z5864,Z2459,Z2459⟩,Z3441⟩,⟨⟨Z632,Z5012,Z632,Z632⟩,⟨Z1818,(R Z5570 u93 93),Z1818,Z1818⟩,⟨(R Z2716 u84 84),Z6517,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3737⟩,⟨⟨Z926,(R Z5157 u84 84),Z926,Z926⟩,⟨(R Z2082 u102 102),(R (R Z5660 u38 38) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2909,(R Z6961 u28 28),Z2909,Z2909⟩,Z4063⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4532 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1232,Z5296,Z1232,Z1232⟩,⟨(R Z2316 u61 61),Z5765,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7650 u28 28) u52 52),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4934,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u80 Z1649 80),Z5504,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2512 57),(R Z6136 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3519⟩,⟨⟨(R u80 Z682 80),Z5038,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1857,Z5596,Z1857,Z1857⟩,⟨Z2758,(R (R Z6593 u31 31) u52 52),Z2758,Z2758⟩,Z3783⟩,⟨⟨Z1041,(R Z5187 u84 84),Z1041,Z1041⟩,⟨Z2141,Z5680,Z2141,Z2141⟩,⟨(R u57 Z2940 57),(R Z7006 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4319,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,Z5235,Z1112,Z1112⟩,⟨(R Z2213 u35 35),(R (R Z5709 u38 38) u102 102),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7342,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4615,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R (R Z5443 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2367 62),Z5798,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3339,(R (R Z7746 u28 28) u52 52),Z3339,Z3339⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4980 u38 38) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1732,(R Z5530 u93 93),Z1732,Z1732⟩,⟨(R Z2607 u122 122),(R Z6360 u82 82),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3615⟩,⟨⟨(R u80 Z788 80),(R (R Z5107 u84 84) u93 93),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u7 Z1992 7),Z5620,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z6821,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4415 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),Z5252,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,(R (R Z5727 u38 38) u102 102),Z2256,Z2256⟩,⟨Z3071,(R (R Z7512 u28 28) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),Z4696,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5460 u38 38) u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2428,Z5833,Z2428,Z2428⟩,⟨Z3386,(R Z7813 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z587 76),Z4997,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u99 Z1792 99),(R Z5552 u93 93),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2693,Z6472,Z2693,Z2693⟩,Z3696⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2052 u38 38),Z5641,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2873 u127 127),(R Z6876 u52 52),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z3877⟩⟩,⟨⟨⟨Z160,(R (R Z4471 u38 38) u102 102),Z160,Z160⟩,⟨Z1206,Z5273,Z1206,Z1206⟩,⟨(R u76 Z2283 76),(R (R Z5750 u38 38) u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3192 62),(R Z7591 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4919 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1604 u127 127),Z5482,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2480 u16 16) u64 64),Z5980,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3451⟩,⟨⟨(R Z650 u93 93),Z5016,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1836,(R Z5579 u93 93),Z1836,Z1836⟩,⟨Z2723,(R (R Z6533 u28 28) u31 31),Z2723,Z2723⟩,Z3754⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5166 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u57 Z2091 57),Z5665,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2916,Z6978,Z2916,Z2916⟩,(R (R Z4080 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4543 u38 38) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5308,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2321 u61 61),Z5770,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3304 126),(R Z7701 u31 31),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z473,Z4954,Z473,Z473⟩,⟨(R u1 Z1666 1),(R Z5511 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z6196 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3528⟩,⟨⟨(R u80 Z693 80),Z5052,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1870,(R (R Z5601 u38 38) u102 102),Z1870,Z1870⟩,⟨Z2767,Z6664,Z2767,Z2767⟩,Z3792⟩,⟨⟨(R Z1070 u93 93),Z5209,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2154,Z5684,Z2154,Z2154⟩,⟨(R (R u57 Z2948 57) u61 61),Z7033,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4343,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5239,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u99 Z2224 99),(R (R Z5713 u38 38) u102 102),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7359 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4635,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1376,Z5447,Z1376,Z1376⟩,⟨(R u126 Z2386 126),Z5809,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,(R (R Z7761 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z529 76),Z4984,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1741,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1741,Z1741⟩,⟨(R (R Z2612 u82 82) u122 122),Z6404,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,Z3619⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5112 u84 84) u93 93),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5625,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u63 Z2830 63),Z6831,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4427 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1172 71),(R (R Z5258 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2269,(R (R Z5732 u38 38) u102 102),Z2269,Z2269⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z7522 u28 28) u31 31) u82 82),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4723,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5465,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2449,Z5841,Z2449,Z2449⟩,Z3415⟩,⟨⟨(R u76 Z592 76),(R (R Z5003 u38 38) u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u99 Z1799 99),(R Z5557 u93 93),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2698,(R Z6488 u52 52),Z2698,Z2698⟩,Z3710⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5145 u38 38) u84 84) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2062,Z5650,Z2062,Z2062⟩,⟨(R Z2877 u127 127),Z6920,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3881⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4516 u38 38) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1217,Z5278,Z1217,Z1217⟩,⟨(R u76 Z2287 76),Z5756,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3197 126),(R (R Z7595 u28 28) u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4925,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5486,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u80 Z2493 80),Z6008,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3498⟩,⟨⟨Z658,Z5021,Z658,Z658⟩,⟨(R u99 Z1848 99),Z5588,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2740 u61 61),(R Z6560 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3760⟩,⟨⟨Z971,(R Z5170 u84 84),Z971,Z971⟩,⟨(R u121 Z2115 121),Z5669,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2925,Z6988,Z2925,Z2925⟩,Z4095⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4560,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u121 Z1276 121),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,Z5775,Z2339,Z2339⟩,⟨Z3318,(R Z7725 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z479 76),(R Z4966 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5515 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2544 121),Z6224,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3572⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,(R (R Z5605 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2772,Z6708,Z2772,Z2772⟩,Z3806⟩,⟨⟨(R Z1075 u93 93),Z5216,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2162,Z5689,Z2162,Z2162⟩,⟨(R u121 Z2957 121),(R (R Z7128 u28 28) u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4360,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),Z5243,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,(R (R Z5718 u38 38) u102 102),Z2243,Z2243⟩,⟨(R u57 Z3033 57),Z7383,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4651,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1393,Z5451,Z1393,Z1393⟩,⟨Z2401,Z5820,Z2401,Z2401⟩,⟨Z3372,(R (R Z7768 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4988,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1754,(R (R (R Z5539 u38 38) u93 93) u102 102),Z1754,Z1754⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6416 u31 31),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3635⟩,⟨⟨(R u80 Z800 80),(R Z5117 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u71 Z2018 71),Z5629,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2839 63),(R (R Z6839 u28 28) u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4435,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1187,(R (R Z5262 u38 38) u102 102),Z1187,Z1187⟩,⟨Z2274,(R (R Z5736 u38 38) u102 102),Z2274,Z2274⟩,⟨(R Z3119 u122 122),(R Z7553 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4908 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1510 62),Z5470,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2453 u127 127),Z5850,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3424⟩,⟨⟨Z609,(R (R Z5007 u38 38) u102 102),Z609,Z609⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5563 u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2706,(R Z6497 u31 31),Z2706,Z2706⟩,Z3725⟩,⟨⟨Z877,(R Z5150 u84 84),Z877,Z877⟩,⟨(R Z2078 u102 102),(R (R Z5656 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2894,(R Z6930 u52 52),Z2894,Z2894⟩,Z3885⟩⟩,⟨⟨⟨Z194,(R (R Z4524 u38 38) u102 102),Z194,Z194⟩,⟨Z1228,Z5288,Z1228,Z1228⟩,⟨Z2299,Z5761,Z2299,Z2299⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7634 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z447,Z4929,Z447,Z447⟩,⟨Z1637,Z5492,Z1637,Z1637⟩,⟨(R u80 Z2500 80),Z6060,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3505⟩,⟨⟨(R Z676 u16 16),Z5029,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u99 Z1852 99),Z5592,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2745 u61 61),(R Z6580 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3776⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5178 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2123 121),Z5674,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2929,(R Z7001 u31 31),Z2929,Z2929⟩,Z4111⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4579,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5429 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2346,Z5783,Z2346,Z2346⟩,⟨Z3322,(R (R Z7735 u28 28) u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u90 Z483 90),(R Z4970 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2551 121),(R Z6256 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3589⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5066 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1920 u102 102),Z5610,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 Z2783 62),Z6756,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3824⟩,⟨⟨Z1080,(R Z5225 u93 93),Z1080,Z1080⟩,⟨(R Z2185 u122 122),Z5694,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2961 121),(R Z7322 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4212 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4247,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1100,(R Z5231 u93 93),Z1100,Z1100⟩,⟨Z2196,Z5703,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7339,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4607,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1361,Z5437,Z1361,Z1361⟩,⟨(R u62 Z2358 62),Z5794,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3327,(R (R Z7740 u28 28) u31 31),Z3327,Z3327⟩⟩,⟨⟨Z509,(R Z4976 u93 93),Z509,Z509⟩,⟨Z1712,(R Z5526 u93 93),Z1712,Z1712⟩,⟨(R Z2584 u52 52),Z6284,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3596⟩,⟨⟨(R u71 Z748 71),(R Z5098 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1981 7),Z5617,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2807 126),Z6810,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4391 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1158 71),Z5249,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2250,(R (R Z5723 u38 38) u102 102),Z2250,Z2250⟩,⟨(R u121 Z3058 121),(R (R Z7503 u31 31) u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4683,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1430 76),(R (R Z5457 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2413 63),Z5829,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3382,(R (R Z7792 u31 31) u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4994,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1762,(R Z5545 u93 93),Z1762,Z1762⟩,⟨(R u99 Z2647 99),Z6452,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3665⟩,⟨⟨(R u80 Z808 80),(R Z5125 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z2030,Z5636,Z2030,Z2030⟩,⟨Z2863,Z6860,Z2863,Z2863⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4459,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1200,Z5268,Z1200,Z1200⟩,⟨Z2280,(R (R Z5745 u38 38) u102 102),Z2280,Z2280⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7586 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4914 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5476,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2475 u64 64),Z5866,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3443⟩,⟨⟨(R Z646 u93 93),Z5013,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1829,(R Z5572 u93 93),Z1829,Z1829⟩,⟨(R Z2717 u84 84),Z6524,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3739⟩,⟨⟨Z938,(R Z5158 u84 84),Z938,Z938⟩,⟨Z2083,(R (R Z5661 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2910,(R Z6972 u28 28),Z2910,Z2910⟩,Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4535 u38 38) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1233 u84 84),Z5301,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2318 u61 61),Z5766,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3301 126),(R (R Z7688 u28 28) u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4935,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u80 Z1652 80),Z5506,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2515 57),Z6184,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3521⟩,⟨⟨Z683,Z5043,Z683,Z683⟩,⟨Z1858,(R (R Z5598 u38 38) u102 102),Z1858,Z1858⟩,⟨Z2761,(R (R Z6596 u31 31) u52 52),Z2761,Z2761⟩,Z3784⟩,⟨⟨Z1046,(R Z5188 u84 84),Z1046,Z1046⟩,⟨Z2147,Z5681,Z2147,Z2147⟩,⟨(R u57 Z2945 57),(R Z7025 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4321,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5236 u38 38) u102 102),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u99 Z2217 99),(R (R Z5710 u38 38) u102 102),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u57 Z3020 57),Z7350,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4623,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1367 u31 31),Z5444,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u126 Z2377 126),Z5799,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R (R Z7757 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨Z519,Z4981,Z519,Z519⟩,⟨(R Z1734 u38 38),(R (R (R Z5532 u38 38) u93 93) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2608 u82 82) u122 122),(R (R Z6368 u31 31) u82 82),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,Z3616⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5108 u84 84) u93 93),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u7 Z1993 7),Z5621,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z6824,Z2825,Z2825⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4416 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),Z5254,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,(R (R Z5728 u38 38) u102 102),Z2259,Z2259⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7513 u31 31) u82 82),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4700,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u76 Z1439 76),(R (R Z5461 u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2438,Z5835,Z2438,Z2438⟩,⟨Z3388,(R Z7844 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4999,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u99 Z1793 99),(R Z5553 u93 93),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2694,Z6476,Z2694,Z2694⟩,Z3706⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2053 u38 38),Z5643,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2874,(R Z6879 u52 52),Z2874,Z2874⟩,Z3878⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4476,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1207,Z5274,Z1207,Z1207⟩,⟨(R u76 Z2284 76),Z5753,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3193 62),(R Z7592 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4922,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5483,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u80 Z2484 80),Z5984,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3456⟩,⟨⟨(R Z651 u93 93),Z5017,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u99 Z1845 99),(R Z5582 u93 93),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2726,(R (R Z6536 u28 28) u31 31),Z2726,Z2726⟩,Z3756⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5167 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u57 Z2095 57),Z5666,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2921,(R Z6980 u52 52),Z2921,Z2921⟩,Z4083⟩⟩,⟨⟨⟨Z247,(R (R Z4547 u38 38) u102 102),Z247,Z247⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5310,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2330,Z5771,Z2330,Z2330⟩,⟨(R u126 Z3305 126),Z7707,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4955 u38 38) u102 102),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1668 1),(R Z5512 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2538 121),(R Z6200 u31 31),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3531⟩,⟨⟨(R Z703 u94 94),Z5054,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,(R (R Z5602 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2769,Z6672,Z2769,Z2769⟩,Z3801⟩,⟨⟨Z1072,Z5210,Z1072,Z1072⟩,⟨Z2157,Z5685,Z2157,Z2157⟩,⟨(R u121 Z2954 121),(R Z7036 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4348,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5240,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u99 Z2233 99),(R (R Z5714 u38 38) u102 102),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7360 u28 28) u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4636,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1384,Z5448,Z1384,Z1384⟩,⟨(R u126 Z2390 126),Z5812,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,(R Z7763 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z535,Z4985,Z535,Z535⟩,⟨Z1746,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1746,Z1746⟩,⟨Z2613,Z6408,Z2613,Z2613⟩,Z3620⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5113 u84 84) u93 93),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u71 Z2012 71),Z5626,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2833 63),Z6834,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4428 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),(R (R Z5259 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2270,(R (R Z5733 u38 38) u102 102),Z2270,Z2270⟩,⟨Z3114,(R (R (R Z7529 u28 28) u52 52) u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z364 71),Z4724,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5466,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2450 u127 127),Z5844,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3417⟩,⟨⟨(R u76 Z596 76),(R (R Z5004 u38 38) u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u99 Z1805 99),(R Z5560 u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2700,Z6492,Z2700,Z2700⟩,Z3713⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2073,(R (R Z5653 u38 38) u102 102),Z2073,Z2073⟩,⟨Z2878,(R Z6923 u31 31),Z2878,Z2878⟩,Z3882⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4519 u38 38) u102 102),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1222,Z5285,Z1222,Z1222⟩,⟨(R u76 Z2288 76),Z5757,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3201 126),(R Z7596 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4926 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z5488,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R u80 Z2495 80),Z6040,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3500⟩,⟨⟨Z669,Z5022,Z669,Z669⟩,⟨(R u99 Z1849 99),Z5589,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R Z2741 u61 61),(R (R Z6564 u28 28) u52 52),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3762⟩,⟨⟨Z973,(R Z5173 u84 84),Z973,Z973⟩,⟨(R u121 Z2117 121),Z5670,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2926,(R Z6990 u52 52),Z2926,Z2926⟩,Z4099⟩⟩,⟨⟨⟨Z287,Z4567,Z287,Z287⟩,⟨(R u121 Z1277 121),(R Z5421 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2342,Z5777,Z2342,Z2342⟩,⟨Z3319,(R Z7728 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4967 u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u65 Z1692 65),(R Z5517 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6244,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3574⟩,⟨⟨(R u7 Z723 7),(R Z5063 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1911,(R (R Z5606 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u62 Z2774 62),Z6723,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3808⟩,⟨⟨Z1076,Z5220,Z1076,Z1076⟩,⟨Z2177,Z5690,Z2177,Z2177⟩,⟨(R u121 Z2958 121),(R Z7137 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4371 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z5244,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2244,(R (R Z5719 u38 38) u102 102),Z2244,Z2244⟩,⟨(R u57 Z3034 57),Z7389,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4659,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1421 90),Z5452,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2402,Z5821,Z2402,Z2402⟩,⟨Z3373,(R Z7773 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4989,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1758,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1758,Z1758⟩,⟨(R u99 Z2642 99),Z6428,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3637⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5118 u84 84),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u71 Z2019 71),Z5630,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2848,(R Z6840 u28 28),Z2848,Z2848⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4439,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R (R Z5263 u38 38) u102 102),Z1193,Z1193⟩,⟨(R u76 Z2275 76),(R (R Z5738 u38 38) u102 102),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3120 u122 122),(R Z7563 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u62 Z1515 62),Z5471,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2454,Z5854,Z2454,Z2454⟩,Z3425⟩,⟨⟨Z615,(R (R Z5008 u38 38) u102 102),Z615,Z615⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5564 u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2709,(R Z6500 u31 31),Z2709,Z2709⟩,Z3729⟩,⟨⟨(R Z885 u26 26),(R Z5152 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2079 u102 102),(R (R Z5657 u38 38) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6950 u31 31) u82 82),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4527 u38 38) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),Z5289,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2302,Z5762,Z2302,Z2302⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7639,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z458,Z4931,Z458,Z458⟩,⟨(R u80 Z1638 80),Z5496,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2501,(R Z6064 u28 28),Z2501,Z2501⟩,Z3509⟩,⟨⟨Z677,Z5030,Z677,Z677⟩,⟨(R u99 Z1854 99),Z5593,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2746,(R Z6584 u31 31),Z2746,Z2746⟩,Z3778⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5183 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z5676,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2930,(R Z7003 u31 31),Z2930,Z2930⟩,Z4115⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4583,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5431,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2347,Z5784,Z2347,Z2347⟩,⟨Z3323,(R (R Z7736 u28 28) u31 31),Z3323,Z3323⟩⟩,⟨⟨Z484,(R Z4971 u93 93),Z484,Z484⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5522 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2560,(R Z6260 u31 31),Z2560,Z2560⟩,Z3591⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5071 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1921 u102 102),Z5611,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 Z2787 62),(R (R Z6796 u28 28) u82 82),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3825⟩,⟨⟨Z1082,(R Z5226 u93 93),Z1082,Z1082⟩,⟨(R Z2186 u122 122),Z5695,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2962 121),Z7332,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4248,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1102,(R Z5232 u93 93),Z1102,Z1102⟩,⟨Z2202,Z5705,Z2202,Z2202⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7340,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4608,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5439,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u62 Z2360 62),Z5796,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3335,(R Z7743 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z512,(R Z4977 u93 93),Z512,Z512⟩,⟨Z1720,(R Z5527 u93 93),Z1720,Z1720⟩,⟨(R Z2586 u52 52),Z6292,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3613⟩,⟨⟨(R u71 Z751 71),(R Z5100 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1986 7),Z5618,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),Z6813,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4407 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1161 71),Z5250,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2253,(R (R Z5725 u38 38) u102 102),Z2253,Z2253⟩,⟨(R u121 Z3059 121),(R Z7508 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4687,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5458 u38 38) u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2417 63),Z5830,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3384,(R (R Z7794 u31 31) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4995,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1763 u102 102),(R Z5548 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u99 Z2658 99),(R Z6456 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3689⟩,⟨⟨Z811,(R (R (R Z5127 u38 38) u84 84) u102 102),Z811,Z811⟩,⟨Z2047,Z5638,Z2047,Z2047⟩,⟨Z2864,(R Z6861 u52 52),Z2864,Z2864⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4463,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1203,Z5269,Z1203,Z1203⟩,⟨(R u76 Z2281 76),(R (R Z5747 u38 38) u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3188 62),(R (R Z7588 u28 28) u31 31),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4917 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5477,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2477 u16 16) u64 64),Z5869,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3446⟩,⟨⟨Z647,Z5014,Z647,Z647⟩,⟨Z1831,(R Z5574 u93 93),Z1831,Z1831⟩,⟨(R Z2718 u84 84),(R Z6528 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3741⟩,⟨⟨Z940,(R Z5163 u84 84),Z940,Z940⟩,⟨(R u57 Z2086 57),Z5663,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2911,(R Z6973 u31 31),Z2911,Z2911⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4539 u38 38) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1234 u84 84),Z5305,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2319 u61 61),Z5768,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3302 126),(R Z7693 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4952 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1654 u94 94),(R Z5509 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2516 57),Z6188,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3522⟩,⟨⟨(R u80 Z689 80),Z5044,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1860,(R (R Z5599 u38 38) u102 102),Z1860,Z1860⟩,⟨Z2764,(R Z6600 u31 31),Z2764,Z2764⟩,Z3787⟩,⟨⟨Z1053,(R Z5190 u84 84),Z1053,Z1053⟩,⟨Z2149,Z5682,Z2149,Z2149⟩,⟨(R u57 Z2946 57),Z7030,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4328 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5237,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u99 Z2220 99),(R (R Z5711 u38 38) u102 102),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u57 Z3021 57),(R (R Z7353 u28 28) u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4624,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1372,Z5445,Z1372,Z1372⟩,⟨(R u126 Z2380 126),Z5800,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,(R Z7758 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z523 76),Z4982,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1737 u38 38),(R (R (R Z5533 u38 38) u93 93) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6380 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3617⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5110 u84 84) u93 93),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u7 Z1997 7),Z5622,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2826,Z6825,Z2826,Z2826⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4421,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z5255,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2264 u12 12),(R (R Z5729 u38 38) u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7518 u82 82),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4711,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5462 u38 38) u102 102),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2440,Z5838,Z2440,Z2440⟩,Z3412⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5000,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u99 Z1794 99),(R Z5555 u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2695,Z6480,Z2695,Z2695⟩,Z3707⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2054 u38 38),Z5645,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2875 u127 127),Z6880,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z3879⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4492,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1210,Z5275,Z1210,Z1210⟩,⟨Z2285,Z5754,Z2285,Z2285⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7593 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4923 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,Z5484,Z1606,Z1606⟩,⟨(R u80 Z2489 80),(R Z5992 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3458⟩,⟨⟨Z652,Z5018,Z652,Z652⟩,⟨(R u99 Z1846 99),(R Z5584 u93 93),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2732,(R Z6548 u28 28),Z2732,Z2732⟩,Z3757⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5168 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2105,Z5667,Z2105,Z2105⟩,⟨Z2922,(R Z6983 u31 31),Z2922,Z2922⟩,Z4087⟩⟩,⟨⟨⟨Z268,(R (R Z4548 u38 38) u102 102),Z268,Z268⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5418 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2332,Z5772,Z2332,Z2332⟩,⟨(R u126 Z3306 126),Z7708,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4956,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u1 Z1677 1),(R Z5513 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2541 121),Z6212,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3545⟩,⟨⟨Z705,(R (R Z5059 u84 84) u93 93),Z705,Z705⟩,⟨(R Z1893 u38 38),(R (R Z5603 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2770,Z6680,Z2770,Z2770⟩,Z3803⟩,⟨⟨(R Z1073 u93 93),(R (R Z5211 u38 38) u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2159,Z5687,Z2159,Z2159⟩,⟨(R u121 Z2955 121),(R (R Z7086 u31 31) u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4356,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z5241,Z1129,Z1129⟩,⟨Z2238,(R (R Z5715 u38 38) u102 102),Z2238,Z2238⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7364 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4639,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1390,Z5449,Z1390,Z1390⟩,⟨(R u126 Z2393 126),Z5814,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3357,(R (R Z7764 u28 28) u52 52),Z3357,Z3357⟩⟩,⟨⟨(R Z545 u67 67),Z4986,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1752,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1752,Z1752⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6409 u28 28),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3632⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5115 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u71 Z2013 71),Z5627,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2834 63),Z6835,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4431,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1175 71),(R (R Z5260 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2271,(R (R Z5734 u38 38) u102 102),Z2271,Z2271⟩,⟨Z3115,(R (R Z7531 u31 31) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4904 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u62 Z1504 62),Z5467,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2451 u127 127),Z5845,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3418⟩,⟨⟨Z599,(R (R Z5005 u38 38) u102 102),Z599,Z599⟩,⟨(R u99 Z1808 99),(R Z5561 u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2703,(R Z6493 u28 28),Z2703,Z2703⟩,Z3716⟩,⟨⟨(R Z859 u82 82),(R Z5148 u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z2075,(R (R Z5654 u38 38) u102 102),Z2075,Z2075⟩,⟨Z2881,Z6926,Z2881,Z2881⟩,Z3883⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4520 u38 38) u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1223,Z5286,Z1223,Z1223⟩,⟨Z2289,Z5758,Z2289,Z2289⟩,⟨(R u126 Z3202 126),Z7607,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z436,Z4927,Z436,Z436⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z5489,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u80 Z2498 80),Z6052,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3501⟩,⟨⟨(R Z673 u16 16),Z5024,(R Z673 u16 16),(R Z673 u16 16)⟩,⟨(R u99 Z1850 99),Z5590,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2743 u61 61),(R Z6568 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3763⟩,⟨⟨Z976,(R Z5174 u84 84),Z976,Z976⟩,⟨(R u121 Z2119 121),Z5672,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2927,(R (R Z6992 u28 28) u31 31),Z2927,Z2927⟩,Z4107⟩⟩,⟨⟨⟨Z290,Z4575,Z290,Z290⟩,⟨(R u90 Z1317 90),(R Z5423 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2344,Z5780,Z2344,Z2344⟩,⟨Z3320,(R Z7732 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1694 65),(R Z5518 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6248,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3575⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5064 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1914,Z5608,Z1914,Z1914⟩,⟨(R u62 Z2777 62),Z6726,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3809⟩,⟨⟨Z1077,(R Z5222 u93 93),Z1077,Z1077⟩,⟨Z2180,Z5691,Z2180,Z2180⟩,⟨(R u121 Z2959 121),(R Z7217 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4379 u38 38) u93 93) u102 102),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1141 7),Z5245,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,(R (R Z5720 u38 38) u102 102),Z2245,Z2245⟩,⟨(R u121 Z3046 121),Z7396,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4663,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5454 u38 38) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 Z2404 63),Z5823,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3375,(R (R Z7774 u31 31) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4991 u38 38) u102 102),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1759 u102 102),(R Z5542 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2644,Z6432,Z2644,Z2644⟩,Z3641⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5119 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5632,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2852,(R Z6843 u28 28),Z2852,Z2852⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4443,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,(R (R Z5264 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2276,(R (R Z5739 u38 38) u102 102),Z2276,Z2276⟩,⟨(R Z3121 u122 122),(R (R Z7566 u52 52) u82 82),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4911 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u62 Z1516 62),Z5473,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2455,Z5855,Z2455,Z2455⟩,Z3427⟩,⟨⟨Z621,(R (R Z5009 u38 38) u102 102),Z621,Z621⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5566 u93 93),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2714 u84 84),Z6512,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3733⟩,⟨⟨Z917,(R Z5153 u84 84),Z917,Z917⟩,⟨(R Z2080 u102 102),(R (R Z5658 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6955 u82 82),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4528 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1230 u84 84),Z5290,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2308,Z5763,Z2308,Z2308⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7641 u52 52),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4932,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u80 Z1640 80),Z5497,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2507,(R Z6068 u31 31),Z2507,Z2507⟩,Z3515⟩,⟨⟨(R u80 Z679 80),Z5031,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1855,Z5594,Z1855,Z1855⟩,⟨Z2748,(R Z6588 u31 31),Z2748,Z2748⟩,Z3780⟩,⟨⟨Z1023,(R Z5184 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z5677,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2935 57),(R Z7004 u31 31),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4116⟩⟩,⟨⟨⟨(R Z297 u102 102),Z4584,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5432 u38 38) u102 102),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2348,Z5786,Z2348,Z2348⟩,⟨Z3324,(R (R Z7737 u28 28) u31 31),Z3324,Z3324⟩⟩,⟨⟨(R u90 Z485 90),(R Z4973 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5523 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2566,Z6272,Z2566,Z2566⟩,Z3593⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1922 u102 102),Z5612,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 Z2790 62),(R (R Z6797 u31 31) u82 82),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3826⟩,⟨⟨Z1088,(R Z5228 u93 93),Z1088,Z1088⟩,⟨(R Z2187 u122 122),Z5696,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2963 121),(R Z7333 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4315 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R Z5233 u93 93),Z1105,Z1105⟩,⟨(R Z2210 u35 35),(R (R Z5708 u38 38) u102 102),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3018,(R Z7341 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),Z4611,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5441,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 Z2364 62),Z5797,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3337,(R Z7744 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z514 u12 12),Z4979,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1726,(R Z5529 u93 93),Z1726,Z1726⟩,⟨Z2589,(R Z6357 u82 82),Z2589,Z2589⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u7 Z1987 7),Z5619,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2813 126),(R Z6816 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4411 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),Z5251,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,(R (R Z5726 u38 38) u102 102),Z2254,Z2254⟩,⟨(R u121 Z3060 121),(R (R Z7510 u52 52) u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4688,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1433 90),(R (R Z5459 u38 38) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2423,Z5832,Z2423,Z2423⟩,⟨Z3385,(R Z7810 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z586 76),Z4996,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1764 u102 102),(R Z5549 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2661,(R Z6460 u31 31),Z2661,Z2661⟩,Z3691⟩,⟨⟨(R u1 Z817 1),(R Z5136 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2048,Z5640,Z2048,Z2048⟩,⟨(R Z2872 u127 127),Z6870,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z3876⟩⟩,⟨⟨⟨Z141,Z4464,Z141,Z141⟩,⟨Z1205,Z5270,Z1205,Z1205⟩,⟨Z2282,(R (R Z5748 u38 38) u102 102),Z2282,Z2282⟩,⟨(R u62 Z3191 62),(R Z7589 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4918 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5479,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5918 u31 31),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3447⟩,⟨⟨(R Z649 u93 93),Z5015,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1833,(R Z5575 u93 93),Z1833,Z1833⟩,⟨Z2719,Z6532,Z2719,Z2719⟩,Z3753⟩,⟨⟨Z958,(R Z5165 u84 84),Z958,Z958⟩,⟨(R u57 Z2089 57),Z5664,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2914,Z6976,Z2914,Z2914⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4540 u38 38) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,Z5307,Z1235,Z1235⟩,⟨(R Z2320 u61 61),Z5769,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3303 126),(R (R Z7695 u28 28) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u90 Z472 90),Z4953,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1659,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6192,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3525⟩,⟨⟨(R u80 Z691 80),Z5045,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1861,(R (R Z5600 u38 38) u102 102),Z1861,Z1861⟩,⟨Z2766,Z6656,Z2766,Z2766⟩,Z3789⟩,⟨⟨Z1056,(R Z5208 u93 93),Z1056,Z1056⟩,⟨Z2151,Z5683,Z2151,Z2151⟩,⟨(R u57 Z2947 57),(R Z7032 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u94 94),Z5238,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u99 Z2223 99),(R (R Z5712 u38 38) u102 102),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u57 Z3022 57),(R Z7356 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4627,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1373,Z5446,Z1373,Z1373⟩,⟨(R u126 Z2384 126),Z5805,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,(R Z7759 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z526 76),Z4983,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1740,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1740,Z1740⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6392 u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3618⟩,⟨⟨(R u80 Z794 80),(R (R Z5111 u84 84) u93 93),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u71 Z2007 71),Z5623,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2827 63),(R Z6829 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4423,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1171 71),Z5256,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2267 u12 12),(R (R Z5730 u38 38) u102 102),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7520 u52 52) u82 82),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4716,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5464,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2448 u127 127),Z5840,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5002 u38 38) u102 102),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u99 Z1796 99),(R Z5556 u93 93),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2697,Z6484,Z2697,Z2697⟩,Z3708⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2055,Z5648,Z2055,Z2055⟩,⟨(R Z2876 u127 127),(R Z6883 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z3880⟩⟩,⟨⟨⟨Z164,(R (R Z4515 u38 38) u102 102),Z164,Z164⟩,⟨Z1212,Z5277,Z1212,Z1212⟩,⟨(R u76 Z2286 76),Z5755,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3195 126),(R Z7594 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4924,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u31 31),Z5485,(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R (R Z1627 u16 16) u28 28) u31 31)⟩,⟨(R u80 Z2490 80),(R Z5996 u31 31),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3491⟩,⟨⟨Z657,Z5019,Z657,Z657⟩,⟨(R u99 Z1847 99),(R (R Z5587 u38 38) u102 102),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2735,(R Z6552 u28 28),Z2735,Z2735⟩,Z3759⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5169 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z2112 121),Z5668,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2923,Z6987,Z2923,Z2923⟩,Z4091⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4556,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5419 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2336,Z5774,Z2336,Z2336⟩,⟨(R Z3315 u127 127),Z7723,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4958,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u1 Z1678 1),(R Z5514 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2542 121),Z6216,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3550⟩,⟨⟨(R u7 Z716 7),(R Z5060 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1895 u38 38),(R (R Z5604 u38 38) u102 102),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2771,Z6688,Z2771,Z2771⟩,Z3805⟩,⟨⟨(R Z1074 u93 93),Z5214,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2161,Z5688,Z2161,Z2161⟩,⟨(R u121 Z2956 121),(R Z7097 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4359,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),Z5242,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,(R (R Z5717 u38 38) u102 102),Z2242,Z2242⟩,⟨(R u57 Z3032 57),(R Z7365 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4643,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,Z5450,Z1391,Z1391⟩,⟨(R Z2396 u102 102),Z5817,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3359,(R Z7765 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4987,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1753,(R (R (R Z5538 u38 38) u93 93) u102 102),Z1753,Z1753⟩,⟨(R Z2635 u52 52),(R Z6412 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3633⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5628,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u63 Z2836 63),(R Z6837 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4432,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,(R (R Z5261 u38 38) u102 102),Z1182,Z1182⟩,⟨(R u76 Z2272 76),(R (R Z5735 u38 38) u102 102),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3118 u122 122),(R (R Z7535 u31 31) u82 82),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4907 u84 84) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1509 62),Z5468,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2452 u127 127),Z5848,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3422⟩,⟨⟨Z605,(R (R Z5006 u38 38) u102 102),Z605,Z605⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5562 u93 93),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2704,(R Z6496 u28 28),Z2704,Z2704⟩,Z3722⟩,⟨⟨Z868,(R Z5149 u84 84),Z868,Z868⟩,⟨(R Z2077 u102 102),(R (R Z5655 u38 38) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2888,Z6929,Z2888,Z2888⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4523 u38 38) u102 102),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1224,Z5287,Z1224,Z1224⟩,⟨Z2295,Z5759,Z2295,Z2295⟩,⟨(R u126 Z3207 126),(R Z7632 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,Z4928,Z440,Z440⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5491,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2499 80),Z6057,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3503⟩,⟨⟨(R Z675 u16 16),Z5026,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u99 Z1851 99),Z5591,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2744 u61 61),(R Z6572 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3775⟩,⟨⟨Z982,(R Z5176 u84 84),Z982,Z982⟩,⟨(R u121 Z2121 121),Z5673,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2928,(R Z6995 u28 28),Z2928,Z2928⟩,Z4108⟩⟩,⟨⟨⟨Z294,Z4576,Z294,Z294⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5425 u93 93),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2345,Z5781,Z2345,Z2345⟩,⟨Z3321,(R (R Z7733 u28 28) u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4969 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u65 Z1695 65),(R Z5519 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6252,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3579⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5065 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1919 u102 102),Z5609,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 Z2781 62),(R Z6746 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3823⟩,⟨⟨Z1079,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1079,Z1079⟩,⟨(R Z2183 u122 122),Z5693,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2960 121),(R (R Z7248 u28 28) u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4211 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4380 u38 38) u93 93) u102 102),Z35,Z35⟩,⟨(R u7 Z1145 7),(R (R Z5247 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2247,(R (R Z5721 u38 38) u102 102),Z2247,Z2247⟩,⟨(R u121 Z3047 121),(R (R Z7491 u28 28) u82 82),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z334,Z4667,Z334,Z334⟩,⟨(R u90 Z1424 90),(R (R Z5455 u38 38) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 Z2407 63),Z5824,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3376,(R Z7788 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z581 76),Z4992,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1760 u102 102),(R Z5543 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u99 Z2645 99),Z6440,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3661⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5121 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5633,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2854,(R Z6844 u28 28),Z2854,Z2854⟩,Z3868⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4447,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1197,(R (R Z5265 u38 38) u102 102),Z1197,Z1197⟩,⟨(R u76 Z2278 76),(R (R Z5740 u38 38) u102 102),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3123 u122 122),(R Z7568 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4912 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1520 62),Z5474,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2456,Z5860,Z2456,Z2456⟩,Z3430⟩,⟨⟨Z629,(R (R Z5010 u38 38) u102 102),Z629,Z629⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5568 u93 93),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2715 u84 84),Z6516,(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3735⟩,⟨⟨Z919,(R Z5155 u84 84),Z919,Z919⟩,⟨Z2081,(R (R Z5659 u38 38) u102 102),Z2081,Z2081⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z6957 u52 52) u82 82),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4531 u38 38) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1231 u84 84),Z5295,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2310,Z5764,Z2310,Z2310⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7643 u28 28) u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4933,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u80 Z1642 80),Z5501,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u57 Z2509 57),Z6080,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3517⟩,⟨⟨(R u80 Z680 80),Z5034,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1856,Z5595,Z1856,Z1856⟩,⟨Z2755,(R Z6592 u31 31),Z2755,Z2755⟩,Z3782⟩,⟨⟨Z1032,(R Z5185 u84 84),Z1032,Z1032⟩,⟨Z2136,Z5678,Z2136,Z2136⟩,⟨(R u57 Z2937 57),(R Z7005 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4592,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1341,Z5434,Z1341,Z1341⟩,⟨(R u62 Z2351 62),Z5790,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3325,(R (R Z7738 u28 28) u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u90 Z486 90),(R Z4974 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1703 65),(R Z5524 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2581 u52 52),Z6276,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3594⟩,⟨⟨(R u71 Z745 71),(R Z5094 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1923,Z5614,Z1923,Z1923⟩,⟨(R u126 Z2800 126),(R (R Z6804 u52 52) u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3827⟩,⟨⟨Z1092,(R Z5229 u93 93),Z1092,Z1092⟩,⟨(R Z2188 u122 122),Z5700,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7334 u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4240⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26169 ok26169)
