import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23281 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6715389547731715719196) (lf 155653) (lf 155653)) (node (lf 11879686313) (lf 9150566950839874437184) (lf 11879686313) (lf 11879686313)) (node (lf 8191327264458147414166) (lf 8560036922513145774088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195149) (lf 1044953867785797712) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (node (lf 34638710399003) (lf 136355548954736) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025179297) (lf 720652911562194956) (lf 123710025179297) (lf 123710025179297)) (lf 3293511)) (node (node (lf 121506840682645) (lf 7084369478396991160372) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289283) (lf 1130500273828397082) (lf 117111747289283) (lf 117111747289283)) (node (lf 1117024664621465768) (lf 8560181045397803286550) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3219847)) (node (node (lf 2751766537) (lf 7896161326730020814902) (lf 2751766537) (lf 2751766537)) (node (lf 121509793800333) (lf 1130525565414785092) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 8781505956480817807402) (lf 2023603) (lf 2023603)) (lf 123157516910646))) (node (node (node (lf 1409359877) (lf 7822257242551085383708) (lf 1409359877) (lf 1409359877)) (node (lf 3691405331) (lf 8855473095452583051340) (lf 3691405331) (lf 3691405331)) (node (lf 136903762043093) (lf 855758701360300040) (lf 136903762043093) (lf 136903762043093)) (lf 3244315)) (node (node (lf 99516339626131) (lf 8264952087519248678956) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124061) (lf 1130525561388253192) (lf 4094124061) (lf 4094124061)) (node (lf 1603338648525766692) (lf 7305766414088694906892) (lf 1603338648525766692) (lf 1603338648525766692)) (lf 3424597)) (node (node (lf 6375858207) (lf 8043645206227906461748) (lf 6375858207) (lf 6375858207)) (node (lf 5973270597) (lf 1130525562998865952) (lf 5973270597) (lf 5973270597)) (node (lf 15906726093) (lf 855775192826560548) (lf 15906726093) (lf 15906726093)) (lf 117658213859356)) (node (node (lf 1342104577746755618) (lf 131953610063926) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 7449731143) (lf 5682227753418909384712) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 7969885249331675054128) (lf 7986667575) (lf 7986667575)) (lf 117660629778496))) (node (node (node (lf 1122436) (lf 9150620974244193681436) (lf 1122436) (lf 1122436)) (node (lf 16376045746) (lf 8855419057754612645974) (lf 16376045746) (lf 16376045746)) (node (lf 122610245001371) (lf 909801896888844296) (lf 122610245001371) (lf 122610245001371)) (lf 3326247)) (node (node (lf 10256777044239291965458) (lf 8633913990591875072044) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105565935583414) (lf 1130522263121756172) (lf 105565935583414) (lf 105565935583414)) (node (lf 135805324288199) (lf 7305793440084505690132) (lf 135805324288199) (lf 135805324288199)) (lf 3391845)) (node (node (lf 2886000675) (lf 8043744285419708792884) (lf 2886000675) (lf 2886000675)) (node (lf 5973352457) (lf 1130525563401519142) (lf 5973352457) (lf 5973352457)) (node (lf 131957436268774) (lf 1071961172301299748) (lf 131957436268774) (lf 131957436268774)) (lf 131952670539816)) (node (node (lf 11068316686594672508940) (lf 117660227125306) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14430134467) (lf 7231799291609604079624) (lf 14430134467) (lf 14430134467)) (node (lf 2056315) (lf 8781541996272953114686) (lf 2056315) (lf 2056315)) (lf 119860995244116))) (node (node (node (lf 112161729912964) (lf 7822230227550390878248) (lf 112161729912964) (lf 112161729912964)) (node (lf 1107989974220062870) (lf 136354072559706) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690034775) (lf 6493920523659648335884) (lf 53332690034775) (lf 53332690034775)) (lf 3424565)) (node (node (lf 102265051635858) (lf 9150539918246993887276) (lf 102265051635858) (lf 102265051635858)) (node (lf 1597507) (lf 137998775910422) (lf 1597507) (lf 1597507)) (node (lf 860263) (lf 7231871356900223533078) (lf 860263) (lf 860263)) (lf 3408241)) (node (node (lf 15503532199) (lf 7084387493895012302902) (lf 15503532199) (lf 15503532199)) (node (lf 129207314768067) (lf 138000521101360) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506990739632) (lf 7305793449980110340134) (lf 132506990739632) (lf 132506990739632)) (lf 102266661453876)) (node (node (lf 1958059) (lf 8043699256020504772672) (lf 1958059) (lf 1958059)) (node (lf 9003002018649834406084) (lf 792708304429416456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3219847) (lf 8560199085085080240196) (lf 3219847) (lf 3219847)) (lf 1785946)))) (node (node (node (node (lf 548883) (lf 94568469331996) (lf 548883) (lf 548883)) (node (lf 16174686377) (lf 9150639008433912496192) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 765686708812726280) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 10403094675) (lf 119858042454056) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 1130488177992351752) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709823844512) (lf 972854491231846412) (lf 123709823844512) (lf 123709823844512)) (lf 3162443)) (node (node (lf 990879889489084556) (lf 8633895980591412068404) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 116561454579844) (lf 1130514567479771162) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076604459) (lf 8560262110191096102934) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 57727649128457) (lf 116560447045686) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 1130525565549002822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 8560172049193664806954) (lf 1859763) (lf 1859763)) (lf 1490998))) (node (node (node (lf 2483134469) (lf 9150422815860589019164) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 8043744303011894837332) (lf 12148170899) (lf 12148170899)) (node (lf 123159866687700) (lf 7305793433487435923464) (lf 123159866687700) (lf 123159866687700)) (lf 3522845)) (node (node (lf 117108525670533) (lf 98967589650476) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 1130484879725854732) (lf 4094074925) (lf 4094074925)) (node (lf 61029808365639) (lf 882782498147827724) (lf 61029808365639) (lf 61029808365639)) (lf 3490135)) (node (node (lf 10625612834976808796176) (lf 105565196386356) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7047094343) (lf 138000520839204) (lf 7047094343) (lf 7047094343)) (node (lf 15906480301) (lf 1044926379994693668) (lf 15906480301) (lf 15906480301)) (lf 1277980)) (node (node (lf 129205167038635) (lf 8043645209526441345082) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192781) (lf 6493884492663606050824) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 8781650074967428808752) (lf 16577781975) (lf 16577781975)) (lf 131954281152576))) (node (node (node (lf 1155085) (lf 9150666010240467468316) (lf 1155085) (lf 1155085)) (node (lf 4228309031) (lf 126458199326806) (lf 4228309031) (lf 4228309031)) (node (lf 9224362949183415074970) (lf 999873890375827464) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260715)) (node (node (lf 117659959222418) (lf 7822284272944942678060) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362592305) (lf 1130488178797658132) (lf 4362592305) (lf 4362592305)) (node (lf 135805726941383) (lf 8781532965983954173972) (lf 135805726941383) (lf 135805726941383)) (lf 3539301)) (node (node (lf 15235113123) (lf 8634058110177997701172) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535097922191368) (lf 1130507971483648042) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 62129856716849) (lf 108857020432420) (lf 62129856716849) (lf 62129856716849)) (lf 102266124582956)) (node (node (lf 130304007577741) (lf 8486511182484352008250) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 7969669054559328321544) (lf 1744981) (lf 1744981)) (node (lf 2056427) (lf 999903577189777470) (lf 2056427) (lf 2056427)) (lf 131955623329876))) (node (node (node (lf 148439304486928) (lf 98967321215016) (lf 148439304486928) (lf 148439304486928)) (node (lf 8120623157) (lf 9150666047623862812768) (lf 8120623157) (lf 8120623157)) (node (lf 123710025195735) (lf 7453151215494289850380) (lf 123710025195735) (lf 123710025195735)) (lf 3227961)) (node (node (lf 119859250946194) (lf 8634058105779951190060) (lf 119859250946194) (lf 119859250946194)) (node (lf 14161584323) (lf 1130507970141470742) (lf 14161584323) (lf 14161584323)) (node (lf 925801) (lf 7010528442413815775254) (lf 925801) (lf 925801)) (lf 3359091)) (node (node (lf 1384489) (lf 8043618185729653817398) (lf 1384489) (lf 1384489)) (node (lf 1053962173263995074) (lf 1130534360165761072) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1007715) (lf 891803991053746214) (lf 1007715) (lf 1007715)) (lf 119858847760436)) (node (node (lf 1071961176731369638) (lf 9150503900445091135552) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9003002018649834291348) (lf 909801896485879816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3318163) (lf 8560262135479863541828) (lf 3318163) (lf 3318163)) (lf 1835104)))) (node (node (node (node (lf 1335429) (lf 8633886960198017777692) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 136352327729216) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288983) (lf 7305703361494888349704) (lf 6510288983) (lf 6510288983)) (lf 3293455)) (node (node (lf 12013723795) (lf 131952670539816) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 1130496974085505032) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772475619) (lf 7231889365801174908940) (lf 15772475619) (lf 15772475619)) (lf 3342667)) (node (node (lf 2214846487) (lf 7084387492795500675124) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504854511682) (lf 137999446999072) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13355992207350703931434) (lf 1044919782925271066) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3383707)) (node (node (lf 128104447402121) (lf 8855419040162426601526) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465227) (lf 1130534361910591562) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 1044928579018293290) (lf 2007253) (lf 2007253)) (lf 117660227125306))) (node (node (node (lf 10000343173) (lf 8043645193033766928412) (lf 10000343173) (lf 10000343173)) (node (lf 12550824099) (lf 9150593983432754987092) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 8191237149027105013768) (lf 1794139) (lf 1794139)) (lf 3277089)) (node (node (lf 954848892909928580) (lf 8633895976193365557292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 137998104821772) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 8781559983183671934988) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)) (node (node (lf 123708011454621) (lf 9150503893848021368884) (lf 123708011454621) (lf 123708011454621)) (node (lf 7047012361) (lf 138004682096676) (lf 7047012361) (lf 7047012361)) (node (lf 62129856929871) (lf 1044928579017981988) (lf 62129856929871) (lf 62129856929871)) (lf 105564391079976)) (node (node (lf 26941055131685) (lf 8855301948771138011194) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 630578719991365640) (lf 5839167571) (lf 5839167571)) (node (lf 8121147497) (lf 7969876249829001691198) (lf 8121147497) (lf 8121147497)) (lf 117661435084876))) (node (node (node (lf 9887797112474236461060) (lf 6862963506918730334248) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 34638307581975) (lf 136353804124246) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 8560262102494514708488) (lf 14832853149) (lf 14832853149)) (lf 3457325)) (node (node (lf 50031738724379) (lf 8633941012189639344172) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362477601) (lf 1130496974890811412) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266394278) (lf 972858889278717972) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441003)) (node (node (lf 3020201989) (lf 123157382692916) (lf 3020201989) (lf 3020201989)) (node (lf 58829979639883) (lf 138000118448170) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792259289136) (lf 1044953867785797668) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 117659287601196)) (node (node (lf 129753983303820) (lf 8855473085556978401338) (lf 129753983303820) (lf 129753983303820)) (node (lf 1531270608053633044) (lf 7969687068957837836296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25502367804) (lf 8560262132181328658494) (lf 25502367804) (lf 25502367804)) (lf 123159664394326))) (node (node (node (lf 5435957261) (lf 8855274917277769089064) (lf 5435957261) (lf 5435957261)) (node (lf 4362510377) (lf 9150639029324633423974) (lf 4362510377) (lf 4362510377)) (node (lf 14967062742) (lf 8559955859918876213260) (lf 14967062742) (lf 14967062742)) (lf 3244351)) (node (node (lf 15944730714125) (lf 8855473077860397006892) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 137998776270870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 860201) (lf 8191210135125922136086) (lf 860201) (lf 860201)) (lf 3252619)) (node (node (lf 3288670247) (lf 7527136373262611120182) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 138001460625470) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 1044926379995037734) (lf 811059) (lf 811059)) (lf 136351522422836)) (node (node (lf 62125695672361) (lf 8634031095177303195712) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 1044909887320260616) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 999907975236288582) (lf 3514795) (lf 3514795)) (lf 136355146301546)))) (node (node (node (node (lf 1597603) (lf 8633895967397272535068) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 8043744298613848326220) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 8781442887394336833544) (lf 66526963769429) (lf 66526963769429)) (lf 3227927)) (node (node (lf 7748434236364146507923) (lf 7527082324569524437036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 1130512367248523272) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15772442787) (lf 792710505600253964) (lf 15772442787) (lf 15772442787)) (lf 3178833)) (node (node (lf 4228112411) (lf 9150422829054728552500) (lf 4228112411) (lf 4228112411)) (node (lf 126458200121538) (lf 1130507970812559392) (lf 126458200121538) (lf 126458200121538)) (node (lf 9224444023324234498218) (lf 891800692518862880) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 100066027552796)) (node (node (lf 127554691580040) (lf 126456051843126) (lf 127554691580040) (lf 127554691580040)) (node (lf 5302214727) (lf 1130534363252768862) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 7305793455477668479024) (lf 8121147479) (lf 8121147479)) (lf 136351925076026))) (node (node (node (lf 13221666949) (lf 112160655638556) (lf 13221666949) (lf 13221666949)) (node (lf 4094074917) (lf 128657088397396) (lf 4094074917) (lf 4094074917)) (node (lf 50033349713947) (lf 7969885227341442498568) (lf 50033349713947) (lf 50033349713947)) (lf 3211559)) (node (node (lf 1252030385236402194) (lf 7822257251347178405932) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 106115691405495) (lf 1130507969470382092) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108608643271) (lf 972858889278357524) (lf 128108608643271) (lf 128108608643271)) (lf 3473761)) (node (node (lf 123158188531868) (lf 8486457135990288580660) (lf 123158188531868) (lf 123158188531868)) (node (lf 7047159877) (lf 1130511269750145062) (lf 7047159877) (lf 7047159877)) (node (lf 1648378493627318350) (lf 1044931877552914468) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 119858042454056)) (node (node (lf 24741897609229) (lf 8855355991966666555450) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 666607517010395144) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437736) (lf 891817185193279550) (lf 136905708437736) (lf 136905708437736)) (lf 131955086458956))) (node (node (node (lf 112711552835717) (lf 8633850937998068514856) (lf 112711552835717) (lf 112711552835717)) (node (lf 855784546461073558) (lf 8855491117547673960538) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804045) (lf 5682263784414951669772) (lf 14832804045) (lf 14832804045)) (lf 3244337)) (node (node (lf 10404369013426501148690) (lf 7822338316140471222316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953567408) (lf 1130525562193559572) (lf 12953567408) (lf 12953567408)) (node (lf 9076870067985174806694) (lf 8191048005539336503318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 1324087979945549858) (lf 128654940913716) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 12175328519692063694914) (lf 1130507971886301232) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132507124990184) (lf 7969786164642314584102) (lf 132507124990184) (lf 132507124990184)) (lf 128654404042796)) (node (node (lf 1564849) (lf 131953878499386) (lf 1564849) (lf 1564849)) (node (lf 121510599237829) (lf 720650712538939400) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 7969885260326791331908) (lf 1941725) (lf 1941725)) (lf 1753174))) (node (node (node (lf 3288604689) (lf 112161460944936) (lf 3288604689) (lf 3288604689)) (node (lf 1405158271735988264) (lf 136354877866086) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1585320401457315920) (lf 7453160222693544607756) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408193)) (node (node (lf 88521223397517) (lf 128654404042796) (lf 88521223397517) (lf 88521223397517)) (node (lf 630853) (lf 1130491477735243802) (lf 630853) (lf 630853)) (node (lf 136905372803241) (lf 882787995705966614) (lf 136905372803241) (lf 136905372803241)) (lf 3449251)) (node (node (lf 7046766631) (lf 8633941017687197483062) (lf 7046766631) (lf 7046766631)) (node (lf 1495237412451287052) (lf 1130534361105285182) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 7231979454286396899370) (lf 2007219) (lf 2007219)) (lf 112162400469046)) (node (node (lf 11215908654132547092496) (lf 8043744292016778559552) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 122609976631495) (lf 7305658325498614562824) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 999910174259544138) (lf 3227913) (lf 3227913)) (lf 2031736))))) (node (node (node (node (node (lf 286725) (lf 6862963500321660567580) (lf 286725) (lf 286725)) (node (lf 12953460909) (lf 119859653066816) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002144061571222) (lf 6494019600652427411464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244301) (lf 1044957166320730192) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 8043744278822639026216) (lf 1812111379) (lf 1812111379)) (node (lf 33539064422427) (lf 1130480481410842632) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890961569) (lf 882782497342259212) (lf 123709890961569) (lf 123709890961569)) (lf 3408201)) (node (node (lf 121506840682637) (lf 7527091336166825705524) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289221) (lf 1130507970409906202) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355549880488) (lf 909809593470238742) (lf 136355549880488) (lf 136355549880488)) (lf 3375485)) (node (node (lf 7046766629) (lf 8043735279319965663286) (lf 7046766629) (lf 7046766629)) (node (lf 130305886822541) (lf 1130534361507938372) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 7305793452179133595690) (lf 2056419) (lf 2056419)) (lf 128655075131446))) (node (node (node (lf 2483101701) (lf 8043618171436002656284) (lf 2483101701) (lf 2483101701)) (node (lf 12282405043) (lf 128656551526476) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930391) (lf 7969849198544423469064) (lf 136904298930391) (lf 136904298930391)) (lf 3277083)) (node (node (lf 117108525670547) (lf 8633886968994110799916) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575925) (lf 1130531058946473992) (lf 4362575925) (lf 4362575925)) (node (lf 195719646969892) (lf 855760900383555596) (lf 195719646969892) (lf 195719646969892)) (lf 3473749)) (node (node (lf 1318945) (lf 8633941016587685855284) (lf 1318945) (lf 1318945)) (node (lf 7047012421) (lf 1130534359092019232) (lf 7047012421) (lf 7047012421)) (node (lf 15906726061) (lf 909818389160312868) (lf 15906726061) (lf 15906726061)) (lf 119857237147676)) (node (node (lf 1342130966025822242) (lf 136351656640566) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 7449862223) (lf 5903588682303826657288) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 972874282441506864) (lf 16712130791) (lf 16712130791)) (lf 119859653066816))) (node (node (node (lf 11275411588) (lf 126454307012636) (lf 11275411588) (lf 11275411588)) (node (lf 134152566751380) (lf 119861129461846) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029675210) (lf 7969903241739952013320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162411)) (node (node (lf 118209782145171) (lf 8855274919476792344620) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 1130525561656688652) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 882786896194338836) (lf 128108608413863) (lf 128108608413863)) (lf 3424613)) (node (node (lf 3422871587) (lf 8634040095779488186420) (lf 3422871587) (lf 3422871587)) (node (lf 7047094281) (lf 1130531060959739942) (lf 7047094281) (lf 7047094281)) (node (lf 1974385) (lf 891820483057057828) (lf 1974385) (lf 1974385)) (lf 136350717116456)) (node (node (lf 11068316684945203691532) (lf 8265123232001670463546) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430134419) (lf 7305586267904576503816) (lf 14430134419) (lf 14430134419)) (node (lf 1007723) (lf 7969903271426765963326) (lf 1007723) (lf 1007723)) (lf 123159530176596))) (node (node (node (lf 112161730035853) (lf 8043591156435308150824) (lf 112161730035853) (lf 112161730035853)) (node (lf 9076653868811560468630) (lf 8855473106447699329120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 7010429357724455305228) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506485)) (node (node (lf 119857237680274) (lf 116559775957036) (lf 119857237680274) (lf 119857237680274)) (node (lf 5033746499) (lf 1130494776001740822) (lf 5033746499) (lf 5033746499)) (node (lf 7584161895) (lf 7305658333195195957270) (lf 7584161895) (lf 7584161895)) (lf 3441009)) (node (node (lf 127005875314855) (lf 7527109351664846848054) (lf 127005875314855) (lf 127005875314855)) (node (lf 119860459299010) (lf 1130522265537675312) (lf 119860459299010) (lf 119860459299010)) (node (lf 1007735) (lf 882796791798988838) (lf 1007735) (lf 1007735)) (lf 105565196386356)) (node (node (lf 1564839) (lf 8265060184905422045248) (lf 1564839) (lf 1564839)) (node (lf 9003002018649834406036) (lf 855758700152127496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3252619) (lf 972885277557784644) (lf 3252619) (lf 3252619)) (lf 126458870415456)))) (node (node (node (node (lf 548899) (lf 6862999529118679597084) (lf 548899) (lf 548899)) (node (lf 16174817457) (lf 128655746220096) (lf 16174817457) (lf 16174817457)) (node (lf 53332287348821) (lf 7969759126551875895304) (lf 53332287348821) (lf 53332287348821)) (lf 3211535)) (node (node (lf 12013707411) (lf 9150620980841263448104) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 1130491476527284232) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843875) (lf 1044912086343516172) (lf 843875) (lf 843875)) (lf 3195211)) (node (node (lf 990878240020267148) (lf 8855256909476329340980) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 116561924366468) (lf 137999044706330) (lf 116561924366468) (lf 116561924366468)) (node (lf 58830516477995) (lf 999883785980117018) (lf 58830516477995) (lf 58830516477995)) (lf 3473789)) (node (node (lf 7046766601) (lf 8043744286519220420662) (lf 7046766601) (lf 7046766601)) (node (lf 1062970472097464460) (lf 1130534361642156102) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1728691) (lf 891806190077001770) (lf 1728691) (lf 1728691)) (lf 105565599039546))) (node (node (node (lf 4630618117) (lf 102265050841116) (lf 4630618117) (lf 4630618117)) (node (lf 12550856883) (lf 8265105231896812109908) (lf 12550856883) (lf 12550856883)) (node (lf 136354006221012) (lf 7453367386077380771848) (lf 136354006221012) (lf 136354006221012)) (lf 3178785)) (node (node (lf 117110136348821) (lf 6863008545114027376684) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 1130485979237498892) (lf 4094074909) (lf 4094074909)) (node (lf 61029808365607) (lf 8781532961585907662860) (lf 61029808365607) (lf 61029808365607)) (lf 3359067)) (node (node (lf 10625756950164884652048) (lf 7822338320538517733428) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436399625) (lf 138001460477988) (lf 5436399625) (lf 5436399625)) (node (lf 1080994218401956012) (lf 1071947978161569828) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 94569274638376)) (node (node (lf 15772115115) (lf 8265006138411358617658) (lf 15772115115) (lf 15772115115)) (node (lf 7584096337) (lf 7010393326728413020168) (lf 7584096337) (lf 7584096337)) (node (lf 16577781943) (lf 7305793463174249873470) (lf 16577781943) (lf 16577781943)) (lf 136352327729216))) (node (node (node (lf 24740152582149) (lf 131951865233436) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228309015) (lf 9150639020528540401750) (lf 4228309015) (lf 4228309015)) (node (lf 15101305051) (lf 1044909887320621064) (lf 15101305051) (lf 15101305051)) (lf 3309867)) (node (node (lf 14362787991) (lf 7896071249239915102252) (lf 14362787991) (lf 14362787991)) (node (lf 4362592289) (lf 1130491477332590612) (lf 4362592289) (lf 4362592289)) (node (lf 131407143297191) (lf 891794095449096212) (lf 131407143297191) (lf 131407143297191)) (lf 3359079)) (node (node (lf 3020234789) (lf 8855419039062914973748) (lf 3020234789) (lf 3020234789)) (node (lf 12101532535098593280008) (lf 1130511270018580522) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 62129454063665) (lf 972886377069330468) (lf 62129454063665) (lf 62129454063665)) (lf 105564659515436)) (node (node (lf 96768634470540) (lf 8855446063959214129210) (lf 96768634470540) (lf 96768634470540)) (node (lf 46734814781461) (lf 8191029983444245594120) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 1044939574134571070) (lf 2056411) (lf 2056411)) (lf 136353669906516))) (node (node (node (lf 1140957193) (lf 7084369471799921393704) (lf 1140957193) (lf 1140957193)) (node (lf 4362526761) (lf 131956428636256) (lf 4362526761) (lf 4362526761)) (node (lf 123160269373654) (lf 666609716033650700) (lf 123160269373654) (lf 123160269373654)) (lf 3277113)) (node (node (lf 1286173) (lf 8855419034664868462636) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 1130511268676403222) (lf 15235326147) (lf 15235326147)) (node (lf 7584161833) (lf 7305766419586253045782) (lf 7584161833) (lf 7584161833)) (lf 3391859)) (node (node (lf 26940786663461) (lf 8486340043499488362550) (lf 26940786663461) (lf 26940786663461)) (node (lf 128657491845314) (lf 1130511271360757822) (lf 128657491845314) (lf 128657491845314)) (node (lf 1007699) (lf 7969885243834116915238) (lf 1007699) (lf 1007699)) (lf 123157382692916)) (node (node (lf 1450033) (lf 112163071557696) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 74772159692808) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 8781623064364780814404) (lf 3350935) (lf 3350935)) (lf 131956831289446)))) (node (node (node (node (lf 1597573) (lf 9150395794262824747036) (lf 1597573) (lf 1597573)) (node (lf 132504104607913) (lf 8634031101774372962380) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769431) (lf 7453277314084833198088) (lf 66526963769431) (lf 66526963769431)) (lf 3326223)) (node (node (lf 14161207443) (lf 6715425585324827770924) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078634) (lf 1130500272620437512) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504007363) (lf 765688907835981836) (lf 15504007363) (lf 15504007363)) (lf 3391821)) (node (node (lf 4228128799) (lf 7822257255745224917044) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 1130494776672829472) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407546245323) (lf 8781650062872800903194) (lf 131407546245323) (lf 131407546245323)) (lf 92369446043676)) (node (node (lf 128104984289417) (lf 119858981978166) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 138003205521488) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 8560262121186212380714) (lf 2007221) (lf 2007221)) (lf 119859250413626))) (node (node (node (lf 13221568645) (lf 8633941003393546321948) (lf 13221568645) (lf 13221568645)) (node (lf 12550824083) (lf 8634112170965712289876) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905995) (lf 8560172030501967134728) (lf 52232909905995) (lf 52232909905995)) (lf 3195173)) (node (node (lf 954862087519248530) (lf 100067101294636) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11732417495893935570974) (lf 1130494775330652172) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 108203214782563847118798918) (lf 999876089399083020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)) (node (node (lf 12886220956) (lf 112162266251316) (lf 12886220956) (lf 12886220956)) (node (lf 5973352517) (lf 1130496976098770982) (lf 5973352517) (lf 5973352517)) (node (lf 61030076833871) (lf 882802288551657508) (lf 61030076833871) (lf 61030076833871)) (lf 112161460944936)) (node (node (lf 33538393350187) (lf 105565599039546) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107603027) (lf 7969624018563054534664) (lf 6107603027) (lf 6107603027)) (node (lf 8121032793) (lf 8191237178713918963774) (lf 8121032793) (lf 8121032793)) (lf 119860458373196))) (node (node (node (lf 9887797121270329483268) (lf 8043555127638289121320) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 65425170161703) (lf 8634112174264247173210) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101305045) (lf 8781623031379431981064) (lf 15101305045) (lf 15101305045)) (lf 3522861)) (node (node (lf 50031738740763) (lf 8855301941074556616748) (lf 50031738740763) (lf 50031738740763)) (node (lf 11806208975238779502624) (lf 1130500273425743892) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8781695141208057757862) (lf 999880487445594132) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457387)) (node (node (lf 88253503491431971867082756) (lf 126455917625396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979607107) (lf 1130522265135022122) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192107241) (lf 1071978764487606308) (lf 132507192107241) (lf 132507192107241)) (lf 119858310889516)) (node (node (lf 129754184654988) (lf 126456320278586) (lf 129754184654988) (lf 129754184654988)) (node (lf 1531272257522401300) (lf 7010483398720960593928) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056429) (lf 8781623061066245931070) (lf 2056429) (lf 2056429)) (lf 128657222615126))) (node (node (node (lf 2214731785) (lf 102265856147496) (lf 2214731785) (lf 2214731785)) (node (lf 8120705077) (lf 128658296356966) (lf 8120705077) (lf 8120705077)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297)) (lf 3277119)) (node (node (lf 18143888187405) (lf 126455380754476) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1130522263792844822) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 8781505945485701529622) (lf 136905372803303) (lf 136905372803303)) (lf 3375481)) (node (node (lf 26940786663433) (lf 7822284278442500816950) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 1130522266477199422) (lf 42336231399437) (lf 42336231399437)) (node (lf 13651140118577370775602) (lf 8560262118987189125158) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1474612)) (node (node (lf 62126769446957) (lf 8855392024062220468288) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881991) (lf 1071931485487136776) (lf 122610110881991) (lf 122610110881991)) (node (lf 3383707) (lf 1044943972181082182) (lf 3383707) (lf 3383707)) (lf 1917034)))) (node (node (node (node (lf 106663500726404) (lf 100066027552796) (lf 106663500726404) (lf 106663500726404)) (node (lf 3959857203) (lf 9150566957436944203852) (lf 3959857203) (lf 3959857203)) (node (lf 8120901717) (lf 7231979435594699227144) (lf 8120901717) (lf 8120901717)) (lf 3277079)) (node (node (lf 1220629) (lf 7822230229749414133804) (lf 1220629) (lf 1220629)) (node (lf 4362575931) (lf 1130514566271811592) (lf 4362575931) (lf 4362575931)) (node (lf 7046996005) (lf 7969786150348663422988) (lf 7046996005) (lf 7046996005)) (lf 3342673)) (node (node (lf 6375596059) (lf 102266661453876) (lf 6375596059) (lf 6375596059)) (node (lf 15436792007) (lf 1130512368859136032) (lf 15436792007) (lf 15436792007)) (node (lf 9224435015574619766954) (lf 999887084515360800) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 102265050841116)) (node (node (lf 127555161366664) (lf 8855491097756464660534) (lf 127555161366664) (lf 127555161366664)) (node (lf 6375989323) (lf 1130534363923857512) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 882802289357127728) (lf 8121147447) (lf 8121147447)) (lf 1523770))) (node (node (node (lf 1122313) (lf 8634058096983858167836) (lf 1122313) (lf 1122313)) (node (lf 4094074901) (lf 9150666041026793046100) (lf 4094074901) (lf 4094074901)) (node (lf 12765696389844703002698) (lf 8191246156226359771144) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227943)) (node (node (lf 1252047977422446610) (lf 7896044227642150830124) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12953575611) (lf 1130512367516958732) (lf 12953575611) (lf 12953575611)) (node (lf 135805726957799) (lf 1071938082556903444) (lf 135805726957799) (lf 135805726957799)) (lf 3490145)) (node (node (lf 1335331) (lf 8634031088580233429044) (lf 1335331) (lf 1335331)) (node (lf 5973254153) (lf 1130512369261789222) (lf 5973254153) (lf 5973254153)) (node (lf 132507192090855) (lf 882809985133166628) (lf 132507192090855) (lf 132507192090855)) (lf 123156577386536)) (node (node (lf 33538393350181) (lf 8634031091878768312378) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916739) (lf 5682272789415183171592) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437720) (lf 7969885257028256448574) (lf 136905708437720) (lf 136905708437720)) (lf 136353133035596))) (node (node (node (lf 112711552966797) (lf 94569274638376) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220161190) (lf 9150639022727563657306) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832803997) (lf 666609713080860684) (lf 14832803997) (lf 14832803997)) (lf 3309873)) (node (node (lf 102814874558611) (lf 9150503889449974857772) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953567392) (lf 1130534358286712852) (lf 12953567392) (lf 12953567392)) (node (lf 1908841) (lf 747680004066017302) (lf 1908841) (lf 1908841)) (lf 3309935)) (node (node (lf 1324114368224616482) (lf 9150666023434607001652) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 120410282221763) (lf 1130511270421233712) (lf 120410282221763) (lf 120410282221763)) (node (lf 1085498367919587504) (lf 7231979452087373643814) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 131952938975276)) (node (node (lf 1958065) (lf 136351925076026) (lf 1958065) (lf 1958065)) (node (lf 121510599237781) (lf 7969714090555602108424) (lf 121510599237781) (lf 121510599237781)) (node (lf 137455329968348) (lf 8191246189211708604484) (lf 137455329968348) (lf 137455329968348)) (lf 123159932829786))) (node (node (node (lf 5436088337) (lf 7896161319033439420456) (lf 5436088337) (lf 5436088337)) (node (lf 11511308769138041061416) (lf 9150666053121420951658) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1585320401457315872) (lf 675616915288408076) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522881)) (node (node (lf 86322065875085) (lf 9150666019036560490540) (lf 86322065875085) (lf 86322065875085)) (node (lf 696389) (lf 137999044345882) (lf 696389) (lf 696389)) (node (lf 136355549880550) (lf 7969876227838769135638) (lf 136355549880550) (lf 136355549880550)) (lf 3473785)) (node (node (lf 57727112241161) (lf 105565330604086) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495239061920055308) (lf 1130512371275055172) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056439) (lf 855777393057972266) (lf 2056439) (lf 2056439)) (lf 116560447045686)) (node (node (lf 11216124835161333661736) (lf 8634040102376557953088) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 122609976533143) (lf 747672310303211528) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 1071967769371213898) (lf 3260681) (lf 3260681)) (lf 6346436651858344083484))))) (node (node (node (node (node (lf 548869) (lf 7084324429206577840156) (lf 548869) (lf 548869)) (node (lf 16174686381) (lf 126456722931776) (lf 16174686381) (lf 16174686381)) (node (lf 9076770979996205891734) (lf 7010528434717234380808) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260685) (lf 1071978764487606352) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 117659019165736) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 1130484879457419272) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709958095064) (lf 891789696731217932) (lf 123709958095064) (lf 123709958095064)) (lf 3424585)) (node (node (lf 121506572181645) (lf 7822239241346715402292) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561924366530) (lf 1130511268944838682) (lf 116561924366530) (lf 116561924366530)) (node (lf 1925227) (lf 972859988790345750) (lf 1925227) (lf 1925227)) (lf 3391869)) (node (node (lf 3288670217) (lf 8634031089679745056822) (lf 3288670217) (lf 3288670217)) (node (lf 1062970472097464516) (lf 1130514570432561222) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056403) (lf 882798990822244394) (lf 2056403) (lf 2056403)) (lf 131953610063926))) (node (node (node (lf 4630585349) (lf 8633913981795782049820) (lf 4630585349) (lf 4630585349)) (node (lf 12550840499) (lf 9150666036628746534988) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930389) (lf 8191210127429340741640) (lf 136904298930389) (lf 136904298930389)) (lf 3293467)) (node (node (lf 117110136283283) (lf 8855247897879028072492) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575917) (lf 1130534357481406472) (lf 4362575917) (lf 4362575917)) (node (lf 195720049623076) (lf 8781505939988143390732) (lf 195720049623076) (lf 195720049623076)) (lf 3490133)) (node (node (lf 53328528793629) (lf 8855301945472603127860) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294601) (lf 137999849668644) (lf 4765294601) (lf 4765294601)) (node (lf 16175177933) (lf 91264834125860) (lf 16175177933) (lf 16175177933)) (lf 128653330300956)) (node (node (lf 1342130966965346338) (lf 7822284280641524072506) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 6510223437) (lf 630578717038575624) (lf 6510223437) (lf 6510223437)) (node (lf 16712130775) (lf 999895880608383024) (lf 16712130775) (lf 16712130775)) (lf 123158187999296))) (node (node (node (lf 11275411588) (lf 9150638988642703196188) (lf 11275411588) (lf 11275411588)) (node (lf 16376045716) (lf 9150593984532266614870) (lf 16376045716) (lf 16376045716)) (node (lf 9224371956933029675162) (lf 8560199052099731406856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195179)) (node (node (lf 12215050386) (lf 9150422824656682041388) (lf 12215050386) (lf 12215050386)) (node (lf 4362592317) (lf 1130534357749841932) (lf 4362592317) (lf 4362592317)) (node (lf 131407143526599) (lf 7969876226739257507860) (lf 131407143526599) (lf 131407143526599)) (lf 3457381)) (node (node (lf 6644097059) (lf 9150548929844295155764) (lf 6644097059) (lf 6644097059)) (node (lf 7047159817) (lf 1130534359494672422) (lf 7047159817) (lf 7047159817)) (node (lf 62129856913489) (lf 107757508788260) (lf 62129856913489) (lf 62129856913489)) (lf 1376296)) (node (node (lf 11068316686594672459788) (lf 8634058113476532584506) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14698569923) (lf 7453160220494521352200) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 8560199081786545356862) (lf 1007707) (lf 1007707)) (lf 126458065109076))) (node (node (node (lf 647185) (lf 8264952085320225423400) (lf 647185) (lf 647185)) (node (lf 4362526773) (lf 126458870415456) (lf 4362526773) (lf 4362526773)) (node (lf 12913153249393756454942) (lf 7231790286609372577804) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522869)) (node (node (lf 119859250954395) (lf 8043744281021662281772) (lf 119859250954395) (lf 119859250954395)) (node (lf 13356277955) (lf 1130496975025029142) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 747680006884605974) (lf 8121032807) (lf 8121032807)) (lf 3457393)) (node (node (lf 15503646887) (lf 7822257256844736544822) (lf 15503646887) (lf 15503646887)) (node (lf 128656552321218) (lf 1130525564072607792) (lf 128656552321218) (lf 128656552321218)) (node (lf 974947) (lf 7969876236634862157862) (lf 974947) (lf 974947)) (lf 116560312827956)) (node (node (lf 1958055) (lf 8633995066380284166208) (lf 1958055) (lf 1958055)) (node (lf 9002984002601856041108) (lf 882780298319003656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260675) (lf 999906875724660804) (lf 3260675) (lf 3260675)) (lf 131956428636256)))) (node (node (node (node (lf 1161964990027153412) (lf 7822230220953321111580) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 106114751766697) (lf 9150666030031676768320) (lf 106114751766697) (lf 106114751766697)) (node (lf 5973401685) (lf 8560054936911655288840) (lf 5973401685) (lf 5973401685)) (lf 3244303)) (node (node (lf 14161191059) (lf 128654135607336) (lf 14161191059) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 137997836386312) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 876643) (lf 7231871351402665394188) (lf 876643) (lf 876643)) (lf 3244363)) (node (node (lf 990879889489035404) (lf 9150404814656219037748) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630279) (lf 1130525562596212762) (lf 1630279) (lf 1630279)) (node (lf 13355992209000575549514) (lf 747682205907861530) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3506557)) (node (node (lf 97318121824393) (lf 117659958689846) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854107422429315212) (lf 138002265931850) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 7969885246033140170794) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112162668904506))) (node (node (node (lf 2483200005) (lf 7822284264148849655836) (lf 2483200005) (lf 2483200005)) (node (lf 12282388643) (lf 117661971955796) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007638) (lf 882780299124572168) (lf 136354476007638) (lf 136354476007638)) (lf 3211553)) (node (node (lf 117110136283269) (lf 7084369473998944649260) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094009373) (lf 1130488178260787212) (lf 4094009373) (lf 4094009373)) (node (lf 65428391780423) (lf 891789697402585100) (lf 65428391780423) (lf 65428391780423)) (lf 3440987)) (node (node (lf 87046201075363972919820304) (lf 7896125296833490157620) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047159879) (lf 138001997414436) (lf 7047159879) (lf 7047159879)) (node (lf 1957999) (lf 93463857414180) (lf 1957999) (lf 1957999)) (lf 98967321215016)) (node (node (lf 1053944578930204834) (lf 8486367067296275890234) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 101553901350691461298487312) (lf 7231754255613330292744) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577650871) (lf 7453367415764194721854) (lf 16577650871) (lf 16577650871)) (lf 1572928))) (node (node (node (lf 42334217805837) (lf 6641602578033813061672) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691307031) (lf 128657222615126) (lf 3691307031) (lf 3691307031)) (node (lf 14832853205) (lf 1071931485487497224) (lf 14832853205) (lf 14832853205)) (lf 3326251)) (node (node (lf 117659959222418) (lf 8043645201829859950636) (lf 117659959222418) (lf 117659959222418)) (node (lf 35738356162593) (lf 81372115140628) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805189808295) (lf 7969885233938512265236) (lf 135805189808295) (lf 135805189808295)) (lf 3359083)) (node (node (lf 3557105701) (lf 9150566944242804670516) (lf 3557105701) (lf 3557105701)) (node (lf 1663051) (lf 1130512369530224682) (lf 1663051) (lf 1663051)) (node (lf 1657386792662138960) (lf 118753162035236) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 112161729380396)) (node (node (lf 129754184655018) (lf 123157785346106) (lf 129754184655018) (lf 129754184655018)) (node (lf 1531272257522516036) (lf 5903651732698609958920) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056379) (lf 1071961172301447230) (lf 2056379) (lf 2056379)) (lf 1736788))) (node (node (node (lf 2214731789) (lf 100066832859176) (lf 2214731789) (lf 2214731789)) (node (lf 8120705079) (lf 136354475212896) (lf 8120705079) (lf 8120705079)) (node (lf 15034212570) (lf 7969660049559096819724) (lf 15034212570) (lf 15034212570)) (lf 3359035)) (node (node (lf 18143888236565) (lf 9150566939844758159404) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 1130512368188047382) (lf 13624729795) (lf 13624729795)) (node (lf 991337) (lf 7453340372176197894166) (lf 991337) (lf 991337)) (lf 3424627)) (node (node (lf 2751782949) (lf 8633913996089433210934) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1130512370872401982) (lf 1679437) (lf 1679437)) (node (lf 1007667) (lf 972868784883367974) (lf 1007667) (lf 1007667)) (lf 128654940913716)) (node (node (lf 35737416605737) (lf 7896161332227578953792) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 972852292208590856) (lf 52232641372183) (lf 52232641372183)) (node (lf 3416479) (lf 8781695121958818873412) (lf 3416479) (lf 3416479)) (lf 1884262)))) (node (node (node (node (lf 1335443) (lf 98966515908636) (lf 1335443) (lf 1335443)) (node (lf 1080969475564863656) (lf 9150539935839179931724) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120901719) (lf 792708306576998408) (lf 8120901719) (lf 8120901719)) (lf 3277077)) (node (node (lf 12013756563) (lf 6862999537914772619308) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 1130507969201946632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 7969759128750899150860) (lf 15504007331) (lf 15504007331)) (lf 3457357)) (node (node (lf 6375612447) (lf 7896044232040197341236) (lf 6375612447) (lf 6375612447)) (node (lf 14362927298) (lf 1130496975696117792) (lf 14362927298) (lf 14362927298)) (node (lf 131407411962059) (lf 855771895499833376) (lf 131407411962059) (lf 131407411962059)) (lf 94568469331996)) (node (node (lf 96768366002312) (lf 123157516910646) (lf 96768366002312) (lf 96768366002312)) (node (lf 6376005711) (lf 138003608223824) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 8781650071668893925418) (lf 2023543) (lf 2023543)) (lf 123157785346106))) (node (node (node (lf 10000375941) (lf 8855301932278463594524) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 126458065109076) (lf 1482805) (lf 1482805)) (node (lf 52232909905947) (lf 8781532959386884407304) (lf 52232909905947) (lf 52232909905947)) (lf 3227941)) (node (node (lf 954862087049461892) (lf 7084387488397454164012) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1432179870104240158) (lf 1130496974353940492) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 108203214755541699262988326) (lf 1071933684510752780) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408225)) (node (node (lf 15033704604) (lf 7896161325630509187124) (lf 15033704604) (lf 15033704604)) (node (lf 7047094341) (lf 1130500274633703462) (lf 7047094341) (lf 7047094341)) (node (lf 13503521126143666995278) (lf 96762392346660) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 116559507521576)) (node (node (lf 26941055131661) (lf 8043699252721969889338) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 7231790284410349322248) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264484952) (lf 8560172060188781084734) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 123158993305676))) (node (node (node (lf 95118293049477) (lf 8264916056523206393896) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642841239) (lf 8855473103149164445786) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 8781695088973470040072) (lf 15101305037) (lf 15101305037)) (lf 3178801)) (node (node (lf 10404224882845128286226) (lf 9150449846254446313516) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691323553) (lf 1130507970007253012) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076843046387410583718) (lf 6272586621870053474326) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244399)) (node (node (lf 1368103) (lf 8855491096656953032756) (lf 1368103) (lf 1368103)) (node (lf 12175256455500821782594) (lf 1130525563669954602) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 132507192074417) (lf 765703201487142950) (lf 132507192074417) (lf 132507192074417)) (lf 123156845821996)) (node (node (lf 1450155) (lf 8855491099955487916090) (lf 1450155) (lf 1450155)) (node (lf 119311307530437) (lf 7231844327605877866504) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056413) (lf 8781695118660283990078) (lf 2056413) (lf 2056413)) (lf 131955757547606))) (node (node (node (lf 3288473609) (lf 105564391079976) (lf 3288473609) (lf 3288473609)) (node (lf 8120606761) (lf 9150666050922397696102) (lf 8120606761) (lf 8120606761)) (node (lf 53332690018385) (lf 7010438364923710062604) (lf 53332690018385) (lf 53332690018385)) (lf 3309887)) (node (node (lf 10478020867438799962132) (lf 8855491092258906521644) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5704818755) (lf 1130525562327777302) (lf 5704818755) (lf 5704818755)) (node (lf 132506789404841) (lf 7305793441184017317910) (lf 132506789404841) (lf 132506789404841)) (lf 3408249)) (node (node (lf 57727649128487) (lf 7896071254737473241142) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 1130525565012131902) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 7969786166841337839658) (lf 2023669) (lf 2023669)) (lf 102266795671606)) (node (node (lf 62125695672337) (lf 9150539929242110165056) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 6494001586253917896712) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 8560262136579375169606) (lf 3178761) (lf 3178761)) (lf 136355548954736)))) (node (node (node (node (lf 1089541) (lf 7084387479601361141788) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 119860458373196) (lf 3959873587) (lf 3959873587)) (node (lf 8120967257) (lf 7305766411889671651336) (lf 8120967257) (lf 8120967257)) (lf 3293463)) (node (node (lf 46732801187861) (lf 7896017206044386557996) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 137997836746760) (lf 4094124085) (lf 4094124085)) (node (lf 195720049868868) (lf 8560081960708442816524) (lf 195720049868868) (lf 195720049868868)) (lf 3375445)) (node (node (lf 4228112407) (lf 7527136372163099492404) (lf 4228112407) (lf 4228112407)) (node (lf 126458200121538) (lf 1130514567882424352) (lf 126458200121538) (lf 126458200121538)) (node (lf 9224444022773874507946) (lf 765703198936973348) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 105563585773596)) (node (node (lf 1400875) (lf 9150639002936354357302) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 5460866824533992112136) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 7969876242132420296752) (lf 7986798679) (lf 7986798679)) (lf 112163071557696))) (node (node (node (lf 1188972292932182020) (lf 119857237147676) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3557072917) (lf 131955623329876) (lf 3557072917) (lf 3557072917)) (node (lf 12765696389844703002650) (lf 8560181037701221892104) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260711)) (node (node (lf 1252047979033059346) (lf 8043618180232095678508) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12953575607) (lf 1130514566540247052) (lf 12953575607) (lf 12953575607)) (node (lf 131407277777095) (lf 7231916391796985692180) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)) (node (node (lf 2617548835) (lf 9150539922645040398388) (lf 2617548835) (lf 2617548835)) (node (lf 7046995977) (lf 1130514568285077542) (lf 7046995977) (lf 7046995977)) (node (lf 16175194347) (lf 891817184522125348) (lf 16175194347) (lf 16175194347)) (lf 126455112319016)) (node (node (lf 26941055082509) (lf 9150539925943575281722) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 5903633718300100444168) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521933528) (lf 8191246185913173721150) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1671244))) (node (node (node (lf 94568470126724) (lf 6715425583125804515368) (lf 94568470126724) (lf 94568470126724)) (node (lf 1107989974220161174) (lf 128657491050586) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832738461) (lf 6124985642184786214924) (lf 14832738461) (lf 14832738461)) (lf 3326257)) (node (node (lf 120407060603027) (lf 112161729380396) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624206496) (lf 1130488178931875862) (lf 106115624206496) (lf 106115624206496)) (node (lf 7584161895) (lf 855766396733521942) (lf 7584161895) (lf 7584161895)) (lf 3342703)) (node (node (lf 1324114369164148775) (lf 131953475846196) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 129206375243971) (lf 1130512369932877872) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507124990128) (lf 7305766428382346068006) (lf 132507124990128) (lf 132507124990128)) (lf 136350985551916)) (node (node (lf 1400999) (lf 7822338327135587500096) (lf 1400999) (lf 1400999)) (node (lf 119311307415701) (lf 747672307484622856) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075)) (lf 128657491050586))) (node (node (node (lf 5436219409) (lf 8043735271623384268840) (lf 5436219409) (lf 5436219409)) (node (lf 1405189058732654632) (lf 131957099724906) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1585320401054597152) (lf 7010483400919983849484) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3547567)) (node (node (lf 121506572230805) (lf 131952938975276) (lf 121506572230805) (lf 121506572230805)) (node (lf 5704884293) (lf 1130494776270176282) (lf 5704884293) (lf 5704884293)) (node (lf 131957033582760) (lf 891795194960723990) (lf 131957033582760) (lf 131957033582760)) (lf 3506553)) (node (node (lf 3288670245) (lf 9150503894947532996662) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 138001863278660) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 7969849217236121141290) (lf 2023651) (lf 2023651)) (lf 117659958689846)) (node (node (lf 11216124826914660876304) (lf 117660629778496) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116066455) (lf 7969741112153366380552) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 8781650089261079969866) (lf 3293449) (lf 3293449)) (lf 6641584557038233780252))))) (node (node (node (node (node (lf 286739) (lf 9150359765465805717532) (lf 286739) (lf 286739)) (node (lf 12953460905) (lf 8855491103254022799424) (lf 12953460905) (lf 12953460905)) (node (lf 9076798001593970114710) (lf 7231889363602151653384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293453)) (node (node (lf 10134659219) (lf 8634058103580927934504) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1130485978969063432) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709958095008) (lf 76971182948364) (lf 123709958095008) (lf 123709958095008)) (lf 3490121)) (node (node (lf 990879889489084564) (lf 8043600170231632674868) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112163408068740) (lf 1130512368456482842) (lf 112163408068740) (lf 112163408068740)) (node (lf 61030076801099) (lf 1044917583902015510) (lf 61030076801099) (lf 61030076801099)) (lf 3416479)) (node (node (lf 7046832169) (lf 9150539923744552026166) (lf 7046832169) (lf 7046832169)) (node (lf 990904631520952460) (lf 138001997496390) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 7969876238833885413418) (lf 2056371) (lf 2056371)) (lf 136351656640566))) (node (node (node (lf 1409392645) (lf 8855274910680699322396) (lf 1409392645) (lf 1409392645)) (node (lf 12148170915) (lf 136353133035596) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454570708) (lf 8781505937789120135176) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326235)) (node (node (lf 99516339626117) (lf 9150395803058917769260) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 1103463281961631756) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 7453367388276404027404) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 53330676293661) (lf 9150449850652492824628) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973352519) (lf 138000118136868) (lf 5973352519) (lf 5973352519)) (node (lf 16175177901) (lf 999890383049900068) (lf 16175177901) (lf 16175177901)) (lf 131951865233436)) (node (node (lf 12550774955) (lf 7896071256936496496698) (lf 12550774955) (lf 12550774955)) (node (lf 7583965261) (lf 6272523563778688778248) (lf 7583965261) (lf 7583965261)) (node (lf 16712130743) (lf 8560262124484747264048) (lf 16712130743) (lf 16712130743)) (lf 128655746220096))) (node (node (node (lf 1376393) (lf 128653330300956) (lf 1376393) (lf 1376393)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 972852292208951304) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244331)) (node (node (lf 14362534034) (lf 102266124582956) (lf 14362534034) (lf 14362534034)) (node (lf 35738356260913) (lf 1130485979774369812) (lf 35738356260913) (lf 35738356260913)) (node (lf 127008828350631) (lf 8191237155624174780436) (lf 127008828350631) (lf 127008828350631)) (lf 3506533)) (node (node (lf 12013887651) (lf 117659824472116) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098593296452) (lf 1130500274902138922) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 62129856913457) (lf 972885277557686308) (lf 62129856913457) (lf 62129856913457)) (lf 98967589650476)) (node (node (lf 130304007577771) (lf 119859250413626) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569875) (lf 675614716265152520) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 972881979022901310) (lf 1007675) (lf 1007675)) (lf 128657088397396))) (node (node (node (lf 647199) (lf 8486313014205142695976) (lf 647199) (lf 647199)) (node (lf 3691421737) (lf 9150639026026098540640) (lf 3691421737) (lf 3691421737)) (node (lf 12913153249393488019486) (lf 7305577262904345001996) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178809)) (node (node (lf 981886983818403986) (lf 117659287601196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13624713411) (lf 1130500273559961622) (lf 13624713411) (lf 13624713411)) (node (lf 8121098345) (lf 7969741119849947774998) (lf 8121098345) (lf 8121098345)) (lf 3482023)) (node (node (lf 1035927981128999074) (lf 7896044233139708969014) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128657491853515) (lf 1130531061630828592) (lf 128657491853515) (lf 128657491853515)) (node (lf 974931) (lf 8191237165519779430438) (lf 974931) (lf 974931)) (lf 117659824472116)) (node (node (lf 1958079) (lf 8855355995265201438784) (lf 1958079) (lf 1958079)) (node (lf 9003002017000365523092) (lf 891787497707962376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 1044942872669454404) (lf 3293443) (lf 3293443)) (lf 136354475212896)))) (node (node (node (node (lf 1204357) (lf 7896017197248293535772) (lf 1204357) (lf 1204357)) (node (lf 132503030833321) (lf 131954281152576) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426882133) (lf 7231916385199915925512) (lf 66526426882133) (lf 66526426882133)) (lf 3260687)) (node (node (lf 10403111059) (lf 9150666016837537234984) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 1130494775062216712) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 747674509326467084) (lf 7181492323) (lf 7181492323)) (lf 3293515)) (node (node (lf 2214846491) (lf 100067638165556) (lf 2214846491) (lf 2214846491)) (node (lf 6912925767) (lf 1130534358689366042) (lf 6912925767) (lf 6912925767)) (node (lf 13355992209000575549482) (lf 8191210137324945391642) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3539325)) (node (node (lf 128104984289447) (lf 8634058111277509328950) (lf 128104984289447) (lf 128104984289447)) (node (lf 1062970472097415308) (lf 1130525565817438282) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2040053) (lf 999892582073499690) (lf 2040053) (lf 2040053)) (lf 116560715481146))) (node (node (node (lf 9463472261) (lf 7896071240443822080028) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 119860995244116) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 7969876220142187741192) (lf 136354476007636) (lf 136354476007636)) (lf 3244321)) (node (node (lf 810733704834072708) (lf 7822239236948668891180) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564735) (lf 1130491476795719692) (lf 1564735) (lf 1564735)) (node (lf 65428391780391) (lf 909804095912099852) (lf 65428391780391) (lf 65428391780391)) (lf 3490139)) (node (node (lf 10625756967207516225552) (lf 8633995059783214399540) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973270537) (lf 138002265882660) (lf 5973270537) (lf 5973270537)) (node (lf 62129856929895) (lf 972870983906312228) (lf 62129856929895) (lf 62129856929895)) (lf 100066832859176)) (node (node (lf 1417261) (lf 8633941019886220738618) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 7453115184498247565320) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 882809985938522174) (lf 2039929) (lf 2039929)) (lf 116561923440716))) (node (node (node (lf 9887652997286160605188) (lf 6715389554328785485864) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 34638307680295) (lf 131955757547606) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853197) (lf 8191327221019652587528) (lf 14832853197) (lf 14832853197)) (lf 3375405)) (node (node (lf 1269787) (lf 8486367059599694495788) (lf 1269787) (lf 1269787)) (node (lf 4362575905) (lf 1130494775867523092) (lf 4362575905) (lf 4362575905)) (node (lf 9076870068535266394310) (lf 8191246162823429537812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391851)) (node (node (lf 3557138469) (lf 119858847760436) (lf 3557138469) (lf 3557138469)) (node (lf 58829979623499) (lf 1130514568553513002) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662138928) (lf 122052099571748) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 116559775957036)) (node (node (lf 1062946280693907596) (lf 8634112156672061128762) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522515988) (lf 7010456377123196321800) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1007677) (lf 8191327250706466537534) (lf 1007677) (lf 1007677)) (lf 119861129461846))) (node (node (node (lf 3288473613) (lf 7822257249148155150376) (lf 3288473613) (lf 3288473613)) (node (lf 8120623145) (lf 8855491124144743727206) (lf 8120623145) (lf 8120623145)) (node (lf 15034212566) (lf 8191020978444014092300) (lf 15034212566) (lf 15034212566)) (lf 3522875)) (node (node (lf 18143888236557) (lf 119858310889516) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 1130514567211335702) (lf 15235342531) (lf 15235342531)) (node (lf 8121032745) (lf 7969849206241004863510) (lf 8121032745) (lf 8121032745)) (lf 3506547)) (node (node (lf 22542605918217) (lf 102266795671606) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 1130514569895690302) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 999890383050244134) (lf 811091) (lf 811091)) (lf 131953475846196)) (node (node (lf 26941055115281) (lf 8043735284817523802176) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215151174) (lf 999873890375467016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 972886377069412422) (lf 3482023) (lf 3482023)) (lf 131957099724906)))) (node (node (node (node (lf 1597587) (lf 7527091322972686172188) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 7969786148149640167432) (lf 6510288981) (lf 6510288981)) (lf 3162391)) (node (node (lf 14161240211) (lf 7084360466799689891884) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998013082) (lf 1130511267736879112) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15772442819) (lf 8560054939110678544396) (lf 15772442819) (lf 15772442819)) (lf 3490125)) (node (node (lf 2080595991) (lf 8633913994989921583156) (lf 2080595991) (lf 2080595991)) (node (lf 15436669122) (lf 1130500274231050272) (lf 15436669122) (lf 15436669122)) (node (lf 9224444023324234498250) (lf 8191210140623480274976) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 98966515908636)) (node (node (lf 127555161366694) (lf 8634112154473037873206) (lf 127555161366694) (lf 127555161366694)) (node (lf 7449747535) (lf 138004682096720) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 7231979457584931782704) (lf 8121147495) (lf 8121147495)) (lf 128655343566906))) (node (node (node (lf 13221601413) (lf 105563585773596) (lf 13221601413) (lf 13221601413)) (node (lf 3557187605) (lf 9150639019429028773972) (lf 3557187605) (lf 3557187605)) (node (lf 52232909840411) (lf 891787498379329544) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 954862087519248516) (lf 7527109346167288709164) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1432179320012849182) (lf 1130500272888872972) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 131407277777123) (lf 792714901499183124) (lf 131407277777123) (lf 131407277777123)) (lf 3440993)) (node (node (lf 15033958561) (lf 8043735278220454035508) (lf 15033958561) (lf 15033958561)) (node (lf 5436383241) (lf 1130507971215212582) (lf 5436383241) (lf 5436383241)) (node (lf 1648379043718676558) (lf 972874282441244708) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 117659019165736)) (node (node (lf 33538124898341) (lf 8486421110491804434490) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430150867) (lf 7305577260705321746440) (lf 14430150867) (lf 14430150867)) (node (lf 136905775456473) (lf 8781532989073698357310) (lf 136905775456473) (lf 136905775456473)) (lf 126457528238156))) (node (node (node (lf 112710479093893) (lf 8486276985408123666472) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505322647) (lf 126458467762266) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989)) (lf 3211569)) (node (node (lf 10404368998033204142098) (lf 105564659515436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115624206496) (lf 137998642053140) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870068535266164902) (lf 7010456384819777716246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260783)) (node (node (lf 56628540153895) (lf 9150639001836842729524) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328513094859710530) (lf 1130534359763107882) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 132507057856689) (lf 792724799251415078) (lf 132507057856689) (lf 132507057856689)) (lf 126455380754476)) (node (node (lf 1450151) (lf 128655343566906) (lf 1450151) (lf 1450151)) (node (lf 119311307530389) (lf 7305631303900850290696) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 891820483728162884) (lf 2007277) (lf 2007277)) (lf 136353804124246))) (node (node (node (lf 5435957257) (lf 7822338313941447966760) (lf 5435957257) (lf 5435957257)) (node (lf 8120705065) (lf 131956831289446) (lf 8120705065) (lf 8120705065)) (node (lf 53332689952801) (lf 7231799293808627335180) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 88521223397525) (lf 9150638997438796218412) (lf 88521223397525) (lf 88521223397525)) (node (lf 5704884293) (lf 1130534358420930582) (lf 5704884293) (lf 5704884293)) (node (lf 136904835915945) (lf 7453367393773962166294) (lf 136904835915945) (lf 136904835915945)) (lf 3424633)) (node (node (lf 2751782921) (lf 8043645207327418089526) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920104516) (lf 1130531062570352702) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056437) (lf 8560081977201117233194) (lf 2056437) (lf 2056437)) (lf 105565330604086)) (node (node (lf 62125695639569) (lf 116561118134336) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441649815) (lf 7231871349203642138632) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 8781623065464292442182) (lf 3211529) (lf 3211529)) (lf 1966192)))) (node (node (node (node (lf 872488965) (lf 7527109337371195686940) (lf 872488965) (lf 872488965)) (node (lf 3691405347) (lf 9150593979034708475980) (lf 3691405347) (lf 3691405347)) (node (lf 123709622509781) (lf 7453340364479616499720) (lf 123709622509781) (lf 123709622509781)) (lf 3195163)) (node (node (lf 10182836931262867980292) (lf 8043591158634331406380) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094124077) (lf 1130522262853320712) (lf 4094124077) (lf 4094124077)) (node (lf 195720049868836) (lf 7231979437793722482700) (lf 195720049868836) (lf 195720049868836)) (lf 3391829)) (node (node (lf 6375596055) (lf 7822284277342989189172) (lf 6375596055) (lf 6375596055)) (node (lf 5436399685) (lf 137999447359520) (lf 5436399685) (lf 5436399685)) (node (lf 16175177963) (lf 792724797103849508) (lf 16175177963) (lf 16175177963)) (lf 112160655638556)) (node (node (lf 58827831877675) (lf 128655075131446) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 5534653800828964536328) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 891809488611885104) (lf 7986798647) (lf 7986798647)) (lf 116561118134336))) (node (node (node (lf 11275411588) (lf 8634112140179386712092) (lf 11275411588) (lf 11275411588)) (node (lf 11363464594523139899412) (lf 136353669906516) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12765696388194831515674) (lf 8781541966586139164680) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309863)) (node (node (lf 1252047979033116695) (lf 8486340038001930223660) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325111) (lf 137998105182220) (lf 12819325111) (lf 12819325111)) (node (lf 131407277777063) (lf 7969786154746709934100) (lf 131407277777063) (lf 131407277777063)) (lf 3375461)) (node (node (lf 2885984291) (lf 116560312827956) (lf 2885984291) (lf 2885984291)) (node (lf 7047159889) (lf 137999850012710) (lf 7047159889) (lf 7047159889)) (node (lf 16040943847) (lf 104458973855780) (lf 16040943847) (lf 16040943847)) (lf 128654135607336)) (node (node (lf 11068316686594672508964) (lf 116560715481146) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14698602707) (lf 7010438362724686807048) (lf 14698602707) (lf 14698602707)) (node (lf 136905574121688) (lf 8560181067388035842110) (lf 136905574121688) (lf 136905574121688)) (lf 117661971955796))) (node (node (node (lf 112160656171140) (lf 6862999535715749363752) (lf 112160656171140) (lf 112160656171140)) (node (lf 1107986125593821334) (lf 131956025983066) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 120409073885339) (lf 7896161321232462676012) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953452704) (lf 1130491477466808342) (lf 12953452704) (lf 12953452704)) (node (lf 8121032807) (lf 999881586956861462) (lf 8121032807) (lf 8121032807)) (lf 3375473)) (node (node (lf 1324114369164140578) (lf 136351522422836) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 129207314784459) (lf 1130514568956166192) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507124957360) (lf 7969849215037097885734) (lf 132507124957360) (lf 132507124957360)) (lf 1409068)) (node (node (lf 1564843) (lf 7896125303430559924288) (lf 1564843) (lf 1564843)) (node (lf 121510330671253) (lf 765686706262540296) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 8781541999571487998020) (lf 3195139) (lf 3195139)) (lf 136354072559706))) (node (node (node (lf 1204243) (lf 8634031081983163662376) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 136355146301546) (lf 1531963) (lf 1531963)) (node (lf 123710025212121) (lf 7305631306099873546252) (lf 123710025212121) (lf 123710025212121)) (lf 3227975)) (node (node (lf 88521223348365) (lf 136350985551916) (lf 88521223348365) (lf 88521223348365)) (node (lf 5704818693) (lf 1130496975293464602) (lf 5704818693) (lf 5704818693)) (node (lf 136355080093864) (lf 7969885235038023893014) (lf 136355080093864) (lf 136355080093864)) (lf 3187075)) (node (node (lf 26940786647049) (lf 112162400469046) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 1130522266879852612) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023635) (lf 8560145027595900534826) (lf 2023635) (lf 2023635)) (lf 119858981978166)) (node (node (lf 11216124835161333628944) (lf 8634058116775067467840) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9076798002144061571270) (lf 8191102041038283653128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178765) (lf 999917870841004112) (lf 3178765) (lf 3178765)) (lf 6641602571436743295004))))))
set_option maxRecDepth 524288 in
private def p23281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23a60d7860b0c1a17842f1861f0d1618ec0ad80070016035c1aa80eb06da01340318ab48a7323cc76e8e6916622d8c0b481e30a7229642848f0315fa23a45a04f038282395c0d186391e031c0432248e99662078c0b48b6311e614e452c8509033a174c2e585c9086e07344744a599dba17242e58e3b1cd22c2459e8b8f023605041d18eed1d3d14e676e85c90b9638ec734816914b215240fa853916122cf45c7811b1cae0e8c7364eaf9d5e18ea29cc169073a142429c85e30c76395c59f46d582620b7a29cc6d50a71296676e8e6902d23c041ce85090a6a1b542f1863b14b2395c5a04a5982d2174c2e585c914b2156c27a8f0314a529662e585c914b23c0e72b843715f93c0676e85c90b9638ec7348b09167a2e3c72b83a3023618ec2f1860d00d23bb603e8b8c91e7078c2c1857b09b23bb44798a738b923bd40cf8a7291e7174c776819d039a23ca71ccb3d1536395c03a8e3891e7078c2bd858309b223ca2ffc6090dfe17fa77fc03700c13bb67768efd83c6065277dc32b16a13bb60ef8eec9df301bc0de81fc9def00bc02e4ef58b9a274a779c0411de31754777c02f0062042a776cb4d16a20c7c76a8b4a8c270e741d08b848bd701a42f586129dd7178c770c60d00d1395e0a0815a96c7395c5b18e711dc13ba65ae8ee789623b8e17183109dc32a4c76fc07716c127460cf89d09db717342c3857b04be0b7c1604b639cae078c59a8b3103be2d1c5b18edb1dc52d8e0a08ed302d2172c2e48e6916022d8c0ad84a709622d7471d8edf16be01a4284860b0bc21a2c76e8b65086e0d6417083169dbb172c76e4b639cd22c04769863b0bc618340348ee102362d8c58b4ee395ce3b4c0b480690c1a178c31d824d1cd6077c5a34edb9dc23aac75bce9b162d395e5988ed303c62cd42e685cb156e077c5a38e5705823adc76d80691dc22c5c7718ae71d56047c0728b651dcb04c42364ee39cd22c0408d8b6396ca2d8c5b04ee1821e04445808e6915cd3b7e2e58e691602046c5b28edd87f611c276dc14102d2172c2e4860b0c1a17842f186450c76056c2588b5d1c762d7c28481a31db306e45944ed7803e00f275bceb7156d3b5601980409caf078c5988e5716c13b4e2e585c9073a0e84768cb5f1c762d7272bcb3503be2d1c0a08169048e056431d85e30c1a2adc038839700d2395c7348b010236043c5b28b1716c7172c236847109020fec5b1832716b93b3e2a487f69cc7007c0358e629d9b00c40204ecb836a01bc7334ec99c762e22763c3710f713b161cb8b509d8701fc0428e5915fd3b065838e3b16112ac60d88ab09d7f01d40c280690c1218342ee85e30bea1864000c03d000202e275ec04f03f23aee3008eb98e02195a32dc0850cb53ade0388b608cb7196c0344eb58de21862759c07905a2399a758c6191d5f1bc4306465b8c1e38c405c45e98bd2196a756c07d00ea2a72755cb01022e2b9a754caff022e2b92753c0ff1cbd3a8e11e827901723a8c3334ea5847a1dca751c6ff0c2d398e01e80691cc617d2311c6d90c453a862e6819f10e53a26039803c96633a2459885d303d6077c0e64e9f8b9a01a4733860d0586178c160863b048e0562730ce61172d3a7608b80b89d3703e40724e99804200f274bc6ff0c6d3a56380861e9d27174c0e94b3183be2d5c0ec8b690ebe06c45984e9187222e5a747c7010c153a3630f85e11d17182c0344e8983b22da2743c12900d23a16731862a9d0700bc02140e58b9a172c0724e818b9a0b040ec82de9cff17742fa803c9cfb021c0624e7b82b239e630d86d90c7939de05c803d0c2e1bfc2fa4e758e221ba2739caa51ce300bc0204e6f8bd218fa367c7070d9d39b631f80690bd21842734c5cd0b9639a2735c14102b139a604780e89ccf07e4732c0690caa398e37f86089cc3172c2e4807d03f219542ee860900d20e441c986e49cbf00d402e4e5d8b9617241cf839b0dcb2e2c71d8b908bdf17bc3724e5b8066010a72cc5cd0b9603a272bc5870af6097a72ac2130ac116ee2c884210b7517c62f886fc9ca716442ed44e58b2e13942da40f581a203d2728c5b50bda1bd232fc7070cbd39362c98e4c8be717cc381c7030ba1393e1d5870508f10fbe2ce830f07dd393611182429c97169c723447b88f61c1635a85ed8bda1c142e84e498b1e0edc21080ab07c5391e2c785ba8ddb1bb42b946a18df21a82722c58f09e6168c2dc4e438d3a1aae38886aa9c8304c424446618df2198235bc6f70df21ada1fcc40d07620f3204cc3fb07f2026271fc455026938f617683629c770bb41b542418b260902196c32d188e0ca461c432d9c66312c1968c369c7307f471bc6371c6b1bfc32a42998b9a0a62719c33f064e30f2718c6d90c35130625c84c10b1938be11282409c5b1294715c5d10d861be438444018b520c5c2004e298b4616f2713c3910759389622a838e9c4714a42ed45bf8b1e16fa710c5c90b9a275a70fc50309fa168c2dd4e1d953610dc5504e1b85ca0c5a70cc45d0bb510ee2e2834f087617443558e178e221c0a70ac6f50d831c1c3604e138a52384622a85da906b17141a7843e904f20d414d82a7104d20d641a82a113610eee1dd83bd0035383e0f985509c1b171c10e82b105360a2a705c5c508c20ed421d4e0788220e947034e0983e606fa50fc3a70756287a703c30f068d) (q (ReplayFast.packedGroup 6 0x2dba003c0010d6618fc0ac8007000639da000c5fd0c3a000272ec3a31cb93abe757815c9e67172c4c94e85963a38ec58d412f80d23a140974f3196b20944573462b822203942e585cd01d201fc07581410172185c30d86ff0db218ac307863d025601a40af84730b9614cc23681db1cba2e62797c68b135d192e359864a9e573cac5874f2d87ee1362795c28716ad3ca635986248bff17fc0344f27968e0a1c5ac4f25850e0682791c3b508c210f278acf1500d13c862e981d303aa074278fc5870af6096a78ec32b160d3c6e0d1804f0c96181e35986069e33076458045eb8bd61a6a78bcef100851c963b687c7013a1c92582c3251609179e35985e681cf003c017810d01cd3c5636c860e8be317c43524f139d6a191a37bc6f90ded3c3e30880689c6b2c0c7348ae88d3f1c1c34f468b85861a2c71046438c8638d40fc4f0d8a922752785c5c911f11a2e2e4868b0562282a783cb6f073a2de2776c5c90b9a06b400a8e589dcb04ec0d64edb811203a2765c5c90fe53b160dc8b2a964b172c2e68b249d87172c2e6801f00422ae456a8b25811203ec073466d83ce07640fd45f38be619b257ccaf9164a216a70ecaff0a122c22592c1e302e205f45924a899c3a2a2257cc1eb03ce07ea022c031008914e61cf839b0a712b260bf8b24955b2be45648aa901da2ab2564c0f301de2b2257ccacb15f203c45574ebf963a04445774e8f962a043c0888aff1cd22b92575c0691d1e1912558caeb15622ad2750c5cb0b922d3c71d8b4c9d3f17240a08e9f1d42223275cc1410962057a74cc6f10c752d8e03a806f15052bae0de81b5164d29ce3178a598de217e231bc1731d3117762e585c9073a0e8429ccb3d1c762cea254c0691d620302144c5cb0bb907ee0f18b3102d22d8c0fd8539051212a459e45dd87d60fb42388b40895317242e58e3b16760e845718a590b9a161c2bd825f1db60b0416184a900d2182459f85dd0a9219540ff4289851207ec5988b6303c617342e585c90b0e160c2bd825f0582077c5398e3b06d61364009801705ce396431b8aed15d60c940208a869d5301f40344637858605a412686371d523b1475f8041152118de73586370bba195475c807d1cca12c44cc4a7383c607ec2e6857b0b0e097c16082c3051214e45b1816915de29cc126814102b218dc2ee86551dda3ae62e681f9033e25ba756c7110cd90a260fd82891d5a077c5724ead851214e40fd81e31662172c2e485830af629cc71d84d91d5a077c5994ead8b92172c71d85870af6097c0ef8ead169929ce0ef8b4e851314e40fd81e30b92161c2bd825f05122bbc59e824d0f050a260f181fb033a2cc45b182890af6160c2e485cb1c7613645394ead8962265e126899694e705a47568aed096229cc7814ead8af6161c12f824d0d1539962e585c91c762e1a596c07900ea2a2a458c13d02b5178e3228eb903f914e659881fb16c6077c29c8ae51e0e06c4570453983c607ec76d81df0b9a15ec2c3825f058214e45b18b310ba617242f18117023e09344588ea90a1215745858549133522c62e585c901ca04c42368b550a121e0a2f1c1e303f6077c29c8b31073a2d8c0b4824d1d7e22c45488e6b0c76178c3068ead00d122c60ef85cd0af6161c12f82c105860e740b485d30b9207347388ecd165a14247658ab111612cb67618b271d462b42345c5c9133d14e65988b6303c6077c5998509051112a62e58117023e2bf45a08ee501c90a2659985d30b92073459281b10eb107ee0ef81fa85072cf42588b8483f714e47348b3116c605a40f185d30b9617243458283051207ec59e8e3b16760e8452c84a90a5e15745964b2f8e021802596c5cd0b96297c4ec819f01a6178673281fc8953078c5b18a59166212a42f04a5980fa2cfa2f0c1e316c605a42f081fd0caa177478745e183622c92256c32b167d12a62a48b3e83f72cc40f18e690a720a0c144868b16c605a42e585c903f638ec52c81b1165d07ee59884b102822d8c0b485cd095212b40d186430c8a17742f086550c7239ac12382c1058607ec479c549170d12b659884b10a6614bc5b181690ba617342e5855d170e297c4ec807d01a63a7a254cb3109622d8c0d88b2c8513172c2e48afd161212c471d8b0685071a2c7348b631662174c2e4850905060a242ae8a7c85131524585428396621a2c29c81e31e1a14244798b411dba2cec25684a90a1217342e48f0b08720a2414189d69e233bcc09a4f0f8c86068c09f8b249e1b2cc434585090a722d8c25784ab1e0e06cc78584390513170470b82891c41385e2b985d11c2e1ba2785c5cb0b922972784cb871dba2e5255dcabb1dba2b0a783c5090ba617240e688f89e0b127c73ac5731cea1afa479c5cb0b9210dc52e48e99c56127a384c7090ba11a2e734853916622d8c0b481e30b9a172c2e48b3315fe12c45a68e3b1dba3c145a78b55073a046c21b80690c12182c30685dd0bc2178c32a868b0c7623a40ac824705820b0c0ff852f14b923a62e485cb09622d3471d8b4f073a174c00583590a5e157452f45399cd22cc45b1816903c6172c2e488f31c763b7429c81df16662d5457f8b4f07463c1476e8b550b9a046c47480691cce183416185e3058218ec123815c9e0b01d40378a911ce22ad2474cedd16aa10dc08d8e69035e23a4034807500de2a4455a8ef31ded) (ReplayFast.packedGroup 6 0x5162e5847107d617241b582e705c238ec05f81dd03c20754034860d0de219fc5c18145095a2cea0a2cf37062102fe1a68f7080170e4c0058397073a2e32005c11904a6172c034860d0de2186400581dd1eb22d3476e813b15c9002e1c9811900d21834378861904a6172c59c81d50016050c05f8b851dba0e7c57740bf84a60464034860d0de218640a18439017d050e2e58b3b1dba2b8c09dcf5508e102fe034860d0de2186430486ff0caa0abc2e585870af617042e485cd08e20fac2568edd04c602fc0b9813b035a06bc0fc81fd058e1a2c2978e6d0286051209dc60d0de218ec00c813b02b623ce2538316817f3cc405f8ae6895b1834378863b0c121bfc32a85c90b9a2d740b984ad035e06b400a813b02b2091c12880c515d912b647981fc80170464034860d0de218ec33f830d095a2cf41418b5f02e6056c0ae800b048e09441888aef07d6032a256c4ad16970b8c034860d0de219fc2e584b106220fac2384b398232172c5998efb169a3b741cf8ae48727094c1c98b911d222d5c0ee8b450232172c5b58b8b1dba2bdc1cfc471010a09441f584a88727079408c81db073e0e4c76e81e116662d1c572867382e61846128800687270e4c5c28391170d0e4e1cc839317190e7e7b7839f0a0f172c23883eb02323b740f08b3305022b921cfc1e116990a0604282510951094e1cf82530b92172c5c0425396720e7c5cc8b8f04a601d45b281d916ea075414044ab96822e642c1857b0b9217345c482b589b20a1625889ce84a72ce41cf8b99171e094c5ba81df16aa142414281e316810a1659c839f0b9207645b281fb02e62232129cb39073e2e6412981dd05033d945aa425396720e7c5cc839d023201a430587010c8a2d041298b550a120a1c0a081a484a70e7c5a08b3917320e7408c80690c1e1b6433984390b8207545b2817305020adc15a8e2104a6093c16385071c2d0a0608c8285050212ac0a2443583c62dc21cfc611167210d41cf8b4b03c63dca5a5c11b050e075c76f81d71cba01a45bc860f0db219cc15a8b4b05922d825a5c5c90b9a172c71d85d30aba27642a4832b16b90e7e308843516722dec7bd8b39086a18445bd88430b9617241b582e71c76397408d8b4b03b23ddc1cf8f3789623cda5a5cb4b1ec12dee2e585c906d60b9c2bd8e3b0b0613640ce8e5d02361734157828703d22dec03480771cca2e5c7a389d296f715ec2c184d9023617242e6860f0db219cc5c182b713a6275c29789d916f608244398157167d3dee03a807716e207645b04f7796da2cec5ae81fb1e892de62e485cb1c762e2c5b5c32b172d2d2e1928b6a90872cc45bc4611886a172c2e4836b05ce18440ee8b4b1ebd184621a85cb0b920dac00c85cd0c22075442181ac9dbf01d476f4843967215ec2e485cb086a38ec2c184d906d60b9c1b3884317053dd60628406908717542e985c90b9a0e3c2ae805b108603444eb89d30a5e2762421c5c910852e0e5c18b8a9087212c423852f1085184677d8f5e895f01a430786d90ce60b2415a414580d21834378863b1cda05740a282531c2d10d659c8437086a397408d8b8d00ee01a430786d90ce612bc5a7861116de078c0ec866d167a2d7c7a2c1731d3d184621b8b8d1722174c2e682871e8a075c7ba44af9cba046c5c6807700d2184435986db172217042e985cd03be07740ea8b6f167a15745af854913b214dc1428281095712bc2558e169eeb15745af854913b13d5e5c685d50b9a121c7ab8b1c9e8b0a1c08d82b7086e3ce61248b3c9673172c2e48f7516722e0671d8b809dd70d447104b399eea2e3c21c8f390b8217245ca80770722076c0f281e703c22d945a08b7516aa05cc0a081191cda01a4253860b0c1a150438086f10a86191431d85e1034a39ac0d9850b1e890e7e1cf8eeb16712d6e03a806b156d2ce631d832516722d6c0a0817302b53dd60f38f7303ca076c21a843702363ce42e585c91eea3ddc5bece3b06d60b9c5be8b7b86560cdc5bd4b7d96fa2e1a7bcc1731cd93dde2e085c9171a2d7c59e8077072a05040b980691cda1824305860d094e1bfc38086f10a821954322863b0a8607f40d281590366123c7a24f7583c210dc7ba4b7d864a2df27a7cabd039e06d47a74f759ede3a827b9cb7106563d827b8cefb1d413ce67b88f3903ce3d8279ccf7103ce3ce27b8c2871ee207847af4f71850e3dbe19581e116a13db61958b8c9ed70fac05d4f6997320fb457b4f678b961f827b2c2870b9217347a84f63973210dc372c5cb0b921b927b0c5cb0b922db45ba8e3b086e2dba7afcea1086e2d527aec3ed01753d6e01b805c9eb3077477d4f5788ee273270ececb1c3a2c3a1acc50906b12d2e1928b4a9eab0fac7a9c08501753d4628489d680130a1c004800b01b20d4c0d246138c262e2c1cc8b909e9f0b3414388b49e9b05047364ec18b9617241cd839f1d813d2e5b384bd16b92e0e1928b829d933b245c74f49859a280a7a3c4b1167d3d16129824f1c2d39b6736815a9d0b172c2e4839d07423a1271bce3703fd1bae38386eb0ae5181e02786070c7d3cce2e585cd1e660ac44e34f438b96280a7a0c16f004600f279fc28705653cf617283149e772db479cc32b16e12e061b58b8905ce0c945c04acf803e00845598b25159d3cde1928b388a73172c2e485389e6b0b340ff4e778496))) (q (ReplayFast.packedGroup 6 0x2bba2cfc61115d900060a084a70502395c1cd863f15ea1acc1288000886702f45ae8f3115ce2de4254843307d60c72285c61115c910ce5a38b7902820a02127c0090b962c045848b0715fa01d40b9824f08e20fec56e811d0c21093e00481e115fe0504765850b160205cc03a85cb0b8217242e68b7f161a3b047368069050218342a086f10a8618ec2f08e6b0366067c2cf824f138e10cc70b49a183ca0c344d08e69163e02f456381e10bbe2d7c339cb3d0ce62bba58fc0090b9615ec2c2811d02262dfc56f847108da2c162408404958f01cc03a8eb716b5177e17183990b961734074807f1cd201a4304860b0c1a1bfc38086f10bea177c30c863b15ae2b1c144cae3051202ea563c5cb0b9a03a4044807f1cd20504006802115a62b1c0b982511cd52b5e2e585cd01d202245a38ad10c6e2cca4d0c00906562c2a315cb1f167e2b5c31b8b60840b3c7458540bd9d96172c2e481db017a210c102850916de38ec79d4205817a07545a440bd83ae00242e585c90b9a18ac05e8e3b06d62c1c00b80e8817b18ac0ed8ecb0b96161c2bd85cd160a39a40748263002e01fc0ea820508e20fac7328e9f0a122cf45c28aef028209444d080bc9d3f39a45a78ae5023a3972732caf716ae2d145c5811d04a2050471389a18c361b6431e88f302bd08160ea85cb0b9a03a403f8e6900123b2c5bf8b871cba3a8459e8aef028209444b780b9033e186c45986d9040a18f44d0852f02bd39762e585cd01d201fc7348ecb073a14245998ae504a202e430d86d90c1e01a4039806b162a3a6c55a4b8780122dfc2e585cd01d201fc7348b991c4e397430d86d90c1e2e1c0344b0583aa3aaa315c0090b96172458285cb1cca11c41f5846d061a076c765857b0b0a3a7c734840503aa120458f862b06563db42848b508c5739a47658af716ae2d1459182510c553a7e186861300122c3c57e8b0909620b8c1888afb0d0204f40b786b30c7e056a732c0090b9617247328b0586d6005c1738e59160939962bd81db0b060c3426c8ecb0b0e1614309832b1d3e39a4131840703aa2e04757850905062e3c7328aee9d5f172c2e680e900fe39a40048b7f15ee3da45a2825109522e1e039806b170d3aae0048e1c9d3f00245854e6587da29225c0c57b0b060c3426c8b831701389e57b8b891689388608e8af715de2e4e2848ae49713094405c4b8796463a6c5624b8396ae12c45994b8196662b941288998963f0024039806b00ee2c7c55f8e9b16152dfe08e812115ea39a45864a53966e210c2e585830af6172426c8b6d0962294a004c0091ecd2dee103825b16d52de65af839b16c92dce78f82d916d73ccc7a14b398b9617247644891859a3d0a438ced316d11b962e585c91da11a660d78ee4895b2d941f68ae686b30b8c1ac43938b9617344e342538232046c5ba41439d5e01a2005c03700bd00260048f7b0016078c1c9400b8286002c129845f095a0e4c34c852d03f6172c2e48b3f16c22e1c16381731c76045c5c6839d1d3e077c5a8469983b20e4a256c0091086079c1c9c00916e2050e004814303ca210c1cb81e30959050e00585cb04a611c41f580090ba617341c98843072e12b40ec855d03f61a6476e83f303be1b942a48143022e034c571817310e1050e1cb80690c1a1bc430c8143068205cc74f8b528dcb033c59a8eab15ce021412684a88d33174c2ae8b3b16ba05cc2a48890895b002c12985cb08e20fac0048b6d1dba2ba40428117086b01a475880ba8727079c00582530b9611c40048b6d07e60d045b9400b80120cac21a832b0012094c1c988430742002c33f86f10c1a01a4069857b061a160c26c8b3f087312c477a4393865600240f38b708017002c17082e31eda0ad62e585c906d5002e1d085cb08e20fac7a383108013094c004807500ee2d841c982870016075c73282b486fb0944284896c856b0abc22f85870af617242e68b8d1e120b1c59f826304a2076c4b68509172d002e129800900e601ac03b8abf00ea2d841c982870b96172423681d7056a0d9c58f837d0902002a15ac1db171a2e5c28482b4872707545a842b5861a160c2bd85c90b9a0ad459f413b872e0794372400b865e0c945bf40098b9600242e48b7c8013002c1438253001204ec1c98b851dba10e40f28b91072e2e3221ccaef055e161c2bd85cd167a098c1cfc25112dd0e4e0058009050e3baa0f4c2cd135d04ee1cc8f6c8013002c08c82530b9601a430686f10c3200240f48f65170a3b7409d8aee83d3002408c80690c1a1bc430c82530b9611c41f581e903ca050c1c980bf170a3b7457741e98b9611c41f58f5303d10e4e2e5825308da11cc23883eb00160464034860d0de2186430587010c8a182437f8699050e117c2e48143028206941a780bf03d2076c14085410a86389c163cf0915e10a062538e6d02e605ec7a541e997163b7457b40bf82320a02004c00b00123d947b64009801207945b54009817e002c08c80690c1a1bc431d8009167a2d7c0b98145849239aa004c00b023201a430686f10cfe182c38086450c3e182437f8655033a0abc12985cb0b920024195847108da07a41f58311065e129c2a08543167e2d845c9817309023cd458f40bf8656076c5cb400b8232094c2e585c900160d341b582e7028a02fc0f082c70dca0e5c73242c78b92172c71d83a11705) (q (ReplayFast.packedGroup 6 0x104018802f1de22ab4415428184962b8a102c0010b9217345478a8706fa2a9205ec287072610dc1408b988043076c70e85870af6002413185cb16922d3c5998ae516ae09441ce8021061a02f423883eb017e000454885d50b0615ec2e98b5100e22ad40178205070a386c021819309a10816017806100be080478b40bd8b963d7c4c940218b0615ec5a684d917062662004c00903b6387410282850012076c70e80211dba0c3410285cb0b9210d45b78b191ec2210c2848ef3017a20ec0778ab8886b3b741868e1d050e10d47b28f57167110d61438edd061a172c2e68b231ec63bcc05e882301de2b12010c20500420a1609d85870af6096c062800f040e00fa010c57b0b06136410285c90b9a00841428b6e804315ec2c184d9050e008459e8b8508722e42010c5d50b960084236847107ea1222010c2870b9217347a88021173110ce1248b44850b2cdc5b688430962142452989cf01a23bcc41f42818a1212aa102c0010b96160c2bd85c90b9a2a3c54a8a9b154a0a1c28489c515123b7426c8285153104ee779813280430a1c2e585cd086e1e4a004c0010b962a445a78b3303b62d5c1ce8009004201a409d8edd08e22d345a883eb05c62e0c0388311156a1a0401780430d6605a431f88b1164d04ee0008a9115fe2d3c5a48b55086e011c2c3857b16f500865a78b57073a172c306860f0de21b6433f86b1027600845aa413b80022a445a78b57073a2bfc21b846508e63c42004cb4f03b62d5c1ce800115222bfc58a800900d201b455a80bd805e3bcc02182011ded00265ab839d0b961834378867f0012008676e8471169a0fac1718b83062100265aa84371ecd00062e585c90b9a000409d80090b92172c0008e3b0409000600081df050239a405e80011d9610cc598824f00423a6c7498ab115f10b1e36c8614804300847658e8f0a123afa010c0210002078c00082c7086a0764563443580ea00040048f18858f00040ef82c7017a0004765803b0b9a10cc59881fb049e0e841ce85dd0a6614c4750817310e6067c71c443383ce0002163cecb017a000414081df03ce093c598866d00d2182437f85f515ae14247a28b3c850300040ef81e71d5502f60ec80018012172c2e485cd00022c0c0748017017a0dac5b740bd80023b2c05e81fd966e050e0ee8b490a12079442140bd8012000471a8b030b961734074808915aa039407580bd158e3b0c5ac86370bee1c04300814302222c645b88e9b15720dc40284143817a00045ac80091c6a2c0c2e585cd01d2022456a8ac70c6e17d437f86170c1201fc03480bb07360fac2388b7480030084000413b81d2005c1b540218b92172c5be40019d9600040fe81dd1d5639a4710800103fa077475585cb0b9a03a403f8017017a2b1c734814300422e14577828100d204ec5c642818c1a1bc430c8280804300040fe81dd1d56172c2e680e9011201fc00b80bd158e39a4765824f02860084219806880433b2c0ee82890c1a1bc430c80210a122d34140c0bb07d60c52010c60d0de2186430486ff0bea2b6c5c58021007a02ec0c483eb1736130c18c41fd8286000405e85d50ba60a0473481fd023a044c5738af715de2b7c74d855d15e20e2c55585491d8d07f605e800102860a045638e6903fa19cc37241fd800202f40a18281058e07f4219c39d1d2107f677685cb0b9a03a403f8ac71cd201a4304860d0dfe1bc42fa86191c4e10cc0fe8acf159200f20fec0690c1a1bc431d86090dfe19540d78ecb02e607f42978e6d02ba04f41288ae088672b9c5c48b34858f172c2e680e900fe005c7348e5d1cc90a060048b0f16022c245838afd073a0a0408e8b7f1dba2b72140c07500d2182437f85f500ea00247a08afa8287000405e8ecb028607747558e69158e3884755830d0c260a047b685cb0b9a03a403f8e691d960a24034860d0de218647b5847085033aac2e585cd01d201fc734830d0c263b2c14080690c1a1bc430c8289058e14247b480ba858f3d745aa428997262bda140caef171e0fb421a424f96be2d1c2848b6882870c3400080bd049e39a458f80bd0002093c563830d0c26050c1958f6d172e2d2c59f4143800202f41278e69158e172c2e680e900fe0c3430980690c1a1bc430c8289000202f41278e690b961734074807f0b0e15ec1318ac7061a184c14082c71dda06bc0b9830d0af6160c26c8eaf1cce12c477a82b102850b1e7988ae7095a12a2140c24f1cd22b1c18686130bbe2e045c38b5f02820a0c7bc424f861a15ec2c184d90012174c5878b0115fa12c42ae8b0b0a9229da003c249028500060f289a1017a00242e5824f1cd2000408e812116fe2c7c23883f315e60d041634001817a26841278e69158e172c2e680e9011201fc000847107d6001c5718b3d0176185c30d86ff0db217d4307843300d1001e2e580bd1342093c7348ac70b9a03a400b8007050205cc18b859e85030c5c5ae40078b96000423883eb017a26841278e69158e1734074808903c201fc253800702e6142c72b81410c7e0a0435985fd0c3a10cc5778251018110ce05e83910c55001e05e8f3115ce3d2c0bd8006800302f44d0824f158e172c2e680e9002e000459a8b3b159e2d0418b8539097a01a45a18609031239fa000c0bd1342093c7348ac70b96173407481e100fe005c21981730a16167c18b80010c22) (ReplayFast.packedGroup 6 0x2ad40e08b570aba2d441c5854906e2279a0c6c18d008d068642181dd16922d640008a950ba617240c8855b16ee2cac0e68547036223d2096c12d16de00240ee8b4900960794421850916322d6416e85d30b9215745b8854905a2281a096c04b05ba00240ee800103422a6c0968b1c83430704004804b05ba06840ee8253050e07a402042538ba6157421a8b4683d317542e585d30b921734018802f1de200cc556838d104620941a7881e8383079400441a183ba000454981e503d104ee009831681a72bac0d2404b83ae00260258afd00122c0c58085870af60b6418840bf86a22242025c009009602fc16c800102762a5205fc04b166e00245ac8b6f1632043c03c80bf10863c1c03486090dfe1954168817103fe15245b840bf96b22c6403c810f05ba2cdc168817101a62dd45b88b59163201e412986090c1a1bfc37886550cfe02fc0ff40d38b9617242e6839b086e399c4d489ff033e07845a440bf8722172c2e485430a9615045bb84a7097a11c45b683eb1dc5012e0048001017e012c54d82d90275012e02580090ba602fc2ae85870af60b640d080d30382096c1648a0f0a920a1459f41c1833a0b642e985d50b0e15ec2e08b3504b62dcc124897b0d160b141a785d10e161b9c328897f071601240e085cd12de0a0445940d38012012c05f82d90342161c2bd839304b6034c1718b3281a717242e6828701a5068608c85c90b9a2da45a28b97072201f4034860b0c1a1c04378861f0c8a18ec0d08433059205c4730869902b106860008aa502322d5c7958141034206bc0da8ac51dee3a9c075828915b50e7e00085c90b9a2a4454e82870a123c32188c25b05c70b24142c24912f50a0e164897a85032dac068881b00b625fa05fc00905ba000405f8a9b16be2c741668e71163a175455e8109073d04b6140802f050502fe00482dd009610e4142812d017e0b2458985870af60b8c76e826315be09444bd42e396462c4c2c1857b09b22c6c2588a04817f000405f8e71151d02fe1718e71023201e41ce80690c1a1bc433f80010b9611c41f580bf150e3b747738a9885c70004739412d88be04642ea85cb021211b4238847307d604b45898b231d0a2abc0378069017e183456f86f11dba19fc7738b1a825b0464166807905c62acc077812c85c7046409680ef158a0e7405f80691556183455d86f105c612c433f8310825b172c2e4812c850b002416e82851ce200042e58a8b15123d22142c2dd0baa04242328285164111961668285073e2b0a21cc00115262cd458b887116d20a145b28e710232172c55b806d00d21834378867f08e20fac05f8ae71dba3ba221acb57162a2d441668549141d0e7e077883683d300042e485cd154a2a445458509050e07a21c9c5c90b9a093c79389d68097078400485870af617340258b5f169e0a1c12d82d91e720b244b042838002010454d4281969e2d7c2e985cd1e9d04b60968833106218c41a88f14817b183c034404b80120a040258b33050e39c459a8b33167e17542e985cd039e0e2c5598371036a22da025c009050202f40258e7105050df61c88ea88507172c23883eb08da120422f85d50ba617242e681cf07160a0c143837d16c22afc0da88c1117a0d3c45b437d87220df455b8ac100fa02fc555832715750df614385cd06e222dc0da8ed885072d1c55a8b5116a601bc1c88507064e2d32025c11900960a0c1438141050a2e541c88b6500fa01a430587010c3e19140d081af1dee3a9c0758ad90513020c06a4283850a2d52025c5d50b96174c2e681cf0716012c143828905062d845ca81b5086e22f2144cac3050b10dc5b942838b9617341b888b7136a06d421b8b648097172c55a8b5516a210dc02540bd80120a0473880bc84a70e44034807d00f62c5a05ec00905ba17542e585870af6174c1c5810904a611b4238848907ea098c05e42538ba6073c2ea85cb0b9a121c141828704a610dc41189b5138626a445e804d024e2aba141c5d5090e2d1c55a8b1516aa2d441b882cd08ee278a140c11900022a3c54e8a91152601f41c88287028201a430587010c8a06840d88a8c81a7142479740bd8baa174c2e6838b02120a0414380bd0506094459f8b1301a62aca141c5cd15be2bc40698aaa85032d4458a8b33156a2b941b880ef04a2205a129c5cd15862c845ca80d381de0dc440f40bd8b9617242e6896d12d20d3c4b1400983aa0022025c371143900862ff80528013160c2bd85c90b9a00240ed8e1d0232045c1298b6f166e2d244218ae91dba142426c8b6d14a612c406989ce8013161c2bd800904c6076c70e8021017a012c5b78b3710862ba4284824d010a000454a830d0b9617242e6896d131e03447b0881908e23bc41f580c10c361b6431e8e6b02d2010a025c5870af6098c2e6828700962cf41cf8aee8097161c2bd826300960816124828080970a1c2e585c90b9a25a44b68351086e0a242848353010a2d145cc814108e20fac05f80c10c36186436c86f10bca1924310800d0342035400e804b035e03ac02e8ac4817b00840ed85870af6002413185830b92136405e8b6f166e2db44218ae9096214244cb40bd8af6076c2c184d9004238742c3800904c6173414380bd167a2bbc5c8828304a225aa05ec02103b6387414385870af6002413180bd040a172c2bd85cd0b0a11b423884050902)))) (q (q (ReplayFast.packedGroup 6 0x17c145861b88b2394a30cc45b0bb5034e14380d28c2f3c4c0d2426184c2069230ac223048117ce1cb8cb0886b14841c941299d2a18b4094428b816202dc0458240849f093c06242578be60a2a12ac25704aa16320aec24d086a39e40ae412b94e604aa303c6071cd5184e23b863c880706e4201460f88b20f82306c3fb06290b1e2c785da801b0b1c006460b87ba0c22304c3eb094e0c72130c2610c8d16f62de84488c0f18f423b82788bc7178c0d1455b8ab6110a06ac1b51d7a000c06a4403805204fc78d40e7836204fc06a404f809e039c30142619d3239aa072c03501c9096612c858104c110062008402865b136c196460188ba38fa2ffc3411c6514462e185108a1f170c287450d8b861432145c5c7051510fe2e2843e887b171421e428d8b8e0a322fec2a51c1117e637c86ec8bcf1be434245e58df21b0a2efc7070d25177637886688ba31bc431a45c18dfe1a222dec67d0cf516ee33e866e8b7319f4332459f8cfa194a2c1c67d0c5115de35e86ba8ae71af4357455b8d7a1aa22a2c6bd0d4914e635e86968a671af434345318dce1b4a28ec6e70d29146e37386c488731c4421c45198e221b3228bc7110d95142e33b86dc8a0f19dc34d44ad8d661b6a255c6d90d6111de36c866a88cb1c0431944498e1e1742223c70d0ba1111638585d088871bbc2b944398dd215ca006c5e500190ace1438119056510d60428e9c8107043c04144338b8a3c8a1f4c45b1c910f9e2d285ba87cb163c71443e38b92146214ac5cd05290f862c883e2873f172c22243938b92146a1bec5cb088d0d4e2e584488623172c22142e38b220fa2166c59107c90b2e2c883e0858b16441f342978b921472149c5c90a2d090e2c98242848b164c12242898b1e16e2142c58f0b790a0e2e682968503173414942638b2638ba129c2ed062900060008aa0840b000454f41fd80022a5a0e0c001151906860008a84831b000454a40ed80022a8a072c0ff01c9035632181a28107020c07680d48287125c00d412d8a42176a089c6e70ca1039e37885f90079039602f805d1c2604d205fc5290399010e12480428173005c18b408188da11bc1df844880f31acc33a404382323cfc0218e6a80d33ca431f402d82e200b2021c63b0de219c2016c1771825009e33b86908013009c0738b5f05b2161c2bd80091cd209745778e7705062dba013cecb0086050c004802d1d36010c55c80e501ee2b5401380cf1c6a039c5ac80eb166e09340b8806916923c84776406980de39ac0da86068087002473480e705b200b474d85870af60974765806900f217542e9824b008501e62e981dd039e2b9c5558ae505920682034c0090b0e15ec734825d1d96039c16c802d1d3617542e9820500870e2c096402d8012161c2bd8e6904ba3b2c07382d9008605a40168b1916b207f416880cf1c6a044476585cb0b9a09344bb896106a23acc0d7819f1dda2d22016c04302d2002407385870af639a412e8ecb05b22dac1a8802d03ba044c72c811d0b0e15ec734825d1d960b6403f808900f201a45888acb0592092c7514069823a092c0344079823a2c5c5948ad304960632016c00901ce00b402140698b9a01e41668e6700d22584306819f0de22b4430c80b880870024073808100860022040c5870af639a412e82d900022a545498a87017e0b24125808110d607740b88a8e805b0b7473485870af6098c0b48ecb16d60d441a981130b961734074807f011207045898b111596094409e802d02b200342f3863e8383172c2e680e901120394075811d1cd2070403c82cd1d0d070659a8ad316523cc409e8e7b0171044e7348adf15ce2b840898079059a399c0d781b11dda2b9205fc1691d9639a40008a9515262a1c0e0811d05ba2cb45458081059a3bb40d780bf1ccd070607280f701d63a6c734800115262a1c5b18a83150a047401381c1009e1804380860b06fa2a720e0c001035e06d47768a90810339a40008a93165a2a1c545811d059a07045428081000239a454385cb01ca03ac094862f0c621bc436c86190c1e02ec03483eb073611c455041c180022a4454985d3164a2a0c0e781a1836a235a05cc0810171039e0eb80091cd2033c2bb85870af6098c0738e9b01ca03dc0ea81a11c6a2cdc55c8ad516923b141218b2b1e4209340e041a19cd23b2c74d85cb0b9a03a40d0824f801e01020e0c23d112504b60968b6a834300042ea85cb0ba62a3c54d8a8704a21dfc1a7838b0ef1039e004804b01ce0102021c04301cf00c42ea85cb0b9a039a0c6c2cb1d4504b61a7897e80973b2c0008a9b03b62a9428481d5152100262e9800903ba04b45818aff00962c0416c8afb039a0b240d888d6825b00240ee812d16de2d240c681c103ca210c28481a083d3227c4768273119907060968009031a2d640ee8b4916de174c2e481e51086142459581cd036205f442c418d8002063454a412d801207742e9804b03820a1c09681e903220b642b081e5049e1734164878a849f17242e68b67049e2da45b0854513a904b609681e904a63c5c099425380960b620f4c04b001207740f2800115262a6c2e98aa50aba0e7a0e0c00903ba012c08c80010ba62a445a38b4f038205a416c81cd059239c42e58ab5156201bc78588cd06a2399a0e0c001001207745488e83001207740258b4705920b645a785d50ba6) (q (ReplayFast.packedGroup 6 0x2c66139826912e52c5e13987ac962b09cc501497784d225da589c3b10bf12a2e10681d2923f0bcc5454905923e09b44824b1184da241a576c29d055620aa408caed10212c3e2a286c6921709b44854b0d87561c12585c6e10a992c262048e4a960f0a242df85a5085117fe04e8728865b0cb42ff46458766191472183cc96070bec34a86f49603027438e4aff84e627c257ec5e513c52bee0ea82d895f309d439f45bd854616f41694a358a5e28d2259c30f09652bde17d83f895eb0c5426c4af38812391a578c09d0ce525e61398978933b2824132899c93f709cc4fd4aef881a1f42576c29d05562092354c6a9093d2bae37a85b495d309a413a872e95cf13a44f14ae587561a92571c14d1c592b8610882d895bf09a44c24add84d21dea56dc7cb08261efa56cc2fb0945245e14e82ab10411d8e48b876295af170c38185190c9125e6134897895ab166c487491784da243a408c91705422042529c5c312b104ae039812a92df115c52940d38232034a072c5d301c91bb603e86ec88cf0e5423340d580de035207ac2a101e9014e014805286470cc419141f7823607da227c44f12dd279e2c889e686b30e641ac437d88a20df2545c45d151519d6228867495a7362c6c2832518110df606f837c8387053c0e14ad182622712567c22b04b52b2e2a8812303d60b7a564c4f711212b1e26d8288958b0be424e47018e020f8a561c58b04bd2b0609e816d02b120b60a0815e8db31b6414d82a1105920be14d82a1105d2afe17e8706957b0aac15688a69577114c1f04ab98b3a166453c4a8f8f720bf43e4465786562a7a196c657065917fe32b8c4b0bfe314232bc657151d013e00f804e956f04f40ac4ab587720e7a559c49500352ac63c4877304d21fe2557c4bd062d013e035804e8ffb148424b835d05251fee3fd814b029a1ffa3fdc7fb029e1ff2556c45715252aae258815a954b11641624aa3863e3122550c3b307992a4609e8a908e0b1c1423e4a9f953e0cdc19e8df2953f375c1a18ddc953b116c3434a9b88b20edc1624a9997aa2f6418f8bd6952f0c7c5e3432386520c8a095c12b0079014e0de80528bd717ac1d64a95833e383226bc4d7068d195e197832b06623802232c4650cad2a4e29385da952305ac736437398820dcc5d84a8f951e0d041a18df4951f37bc1a28df286470c8c6164a8d8b26386226bc5330df9134e26b857d09a52a2e294805b071d2a260a784a4950f122c1f74a8589161272541c32b066e3302419cbb7063e2ed233bc5a5051119362d382888ab726a433b43ef8b3a156c1f746418326011a285c45b0595061e164818703fd07de21b80d883eb045c04280c083df14240a081ef1cda056c781864103ea142c29a41ef83de068c3268f010a163a2c0fb853483df07c40f788330a6929ce2c98e2294a7042476d8632940f17342ed49e7876e16b42c649e385f62756246849c938b115c24349c3877e0c443588406936b0be4276849c9353105c27489a185f61a521e5c56f0796128a4cbc5d90212041c01a806092df0d7c1c6496d8a721b1a1ffc5ad07fd25ae11480a504851b8e2f286e292d3092c69048f58296129245ec3a70a9922de45b8c7b06de31da45bc37106e633e2448c5a3051121de211869890e30bf424e486b85fa110e22188438a8a0f3241fc34f1c1520ee229841f0d0d20ce2568f0e9063123424f46a78b721a9a411c3b906a5206622f843c896f12dc2c64793888a146c24e41498b8e0a7c0a447118b8e0522387c3bf06a517c62f883ce8ce719cc384470d8d360f32385c5b50dea1b042f68569093d095e17c88768293067c12b4147828e05242c6447586ca0dac22786bc88cf11d42334675877e19d2323c457083e0edc3234707891a128a380c2970a420d8a2f9c5f3196a0e74657460b8a12182a37fc341066e33ea2f9c3910be51be6311860500a11bde71d8e3d0de314841f146ef827e06c40d146ed8a9207fa374c3f306351b9e0e480608dcb0b6c08085da8dbb0ae411582808db7246c15488c68db3208415389a48da7092c67346d18916127a366c3b108160f3a365c5cf09163c12362c4530bb51b0e22982ca8d7b0efc1cf40b781120382059c0b7001e02ca35dc3b905951ace28f85da8d630bb418b46af8afe391a354c5e50da10c2e01c8306860b0c14009830a8d4b11142f785508d37151422346998b4a391a34bc44d07720f8234ac69f0d8212742b783cc8d270ee41624691844a090a345c5ad080d1a261db82cc8d0f0edc1f0464f8a32193a342c5930bb51a060d482988cff04c416d467d889e0d7c188467b88a219d233bc6b508f119d606f839e8ce71a841e7466f84260b7a2c1c583089119ae05482c48cd302ac121466584220b7a32ac1a907c5194e05582448a2314442da86f70da1194610682d88c931234288464781560f82322c3b3087d190e22783528c7f0d9c1b582e71c4918ee31f81170c7518fe31f8cd7023e343a31fc11d0232048466c463b82360464678463780ee01ac03a8c988c6b1244149463388ae0432318c6311b420cec6cc4631864a0cbc6ce402f805e017a317c08f01c118b6294838c8c57025411280e08c530efc22584690621187e04480f701c1182e0d8813f0bc5132601c860a84c30504143825104c1050e24c8142898b1314264858c8c3b3a9c07f80350392) (ReplayFast.packedGroup 6 0x37c15d8afb05051476131877305521d7a21dcb4d11510dde22e8b84837f252c15488ea80af0ddc02b89270d52326413181bf087627fc222851b0c8a14744ac88f914fa09944cf82f916822a24278888c8a3b1aa464c826306ee015c0df843b13fe249c222851b0c8a20fc28e8ddd11c520fe1bb86a91932098c02b81bf087627fc49384450a36191428e8b6f13dd19164998a2311ba053c383851d05f6285a21dc0570d5232641318377037e282c4948bd50a3a19144fb41bf88761ef449389ff0e061aac0df88f9107e239a0dfc927088a146c38186ab0892167c5b9895914fa29340a7843304ca033c4cf822b16820a64446819d03da06fa5b9c34f1c16251c5b7c14f16dd27fe1518cfa93c32b1c5a8451d8b4a116c2108bb5050a0bcc4f0437784c61aa402b851d06ed278626d8e388a3b249c52e88ef129e28741528b7286ef249c49089e113fe2334154814f088a146c28e8abf06ed0de61a78378887727ac4fe8a03141624a41da846117aa10ea382c3a90e091aa622e85cd170a32643fb41bb888a146c57341b3891a153c0d981bb0d52042a0e2c34d03e60a94224859f038a0124222851b0e0e0bcc1c34c998ebe015c3d68927054a17b437084e91931143e65a826504e21cba085c48d0a1d015e06f845100ae38fc1df835316fa0d94112823300260b9c0858bb50169015e22880df1c7e0efc321835b16fa335c02b81369c7f037c71a858b16f938f606f8b7c9c73170c71589d49c6b11bc33d4e3386fe0422717c14b0e5938a617d8aa08dc71b8c2a84e2785f62d622adc3ab0ab538962788b6296170eac27489a91615388617d84e907662d8a411c2650ef50f461e88b0f13a90dde1d282f906ee1c1c1a6814f1192233422d80df10452cce1a783768c932ccc38446458c8a248c20b82fb170e2d62322cddd0f3914c61a782fd1542191435180cf0a62192414c4e1d882e2d92492c925126d226615188989c2f0bf45508e13961e12924fcc5c305fa2afc363851b0a8a11141e683b113f1383e0838109006a02d25a9c5c316a5383613787769c1315145cd4df58d422e6e5c983ce972b10443df49f993f20a944724b938136090a4f7c93f082e2e524c5c0b50215260e4c58267110521f64c1826710f9266e2f686e115961c12492cb9b13dd242e1e78b9308f51b7e28b86de87f309a44cd42218b8629fa10fc2f707f1027e4858924801b0f3c110821f001a027a5cac3b3172a0d3c4ac4ddd87660d3c20b8b9585ee0e941e683770a3a1a8a085c06102152b3e36e81dd1632036c15c8acf04b216b406349278b862e5246ac8d5124e0a944534adb9292228c5ac4a4595aa16d2518c7e7082e1f2a515ca2b082e2b6a515ca2b08362912515ca2b082a28c2269c31509a529162068a449b43166c2cb89989b170ae46c2c0c704b1226644c82a51239348611286689a1f253c230894699f724a415288a89147228c1528922914b2294152892499e3335c14a4ce781b62df266cc4150fa1335e1188233003532d63bb82670e6125d62cd859912e904de09b8108995f32bc1618b7b196309943c34caf96f61eaa64cc3ab1c1d31ee2e285c314b52f5e2e287030d56382c1a787bc97ab0a8c15488d6976b0edc21082ca973709944c14b9984d2264a5cbc26913292e061158b8085a70abc09182d2967f0ae436e85ad167d2e562e28a5c87cb13dc1f24b938136048c0834b91829e0aa47164b598b8a2d625c7c22b0b4e2e022acc5ab0ab12e3615c82da9717166c4cf4b6796ce27fa5c4cde51be20c946244b8785460aa44684b858a4a0b1a2b6c56d047d21560a7814d10a9198633085718ae208fa5c1c2a911fd201e154880697032cfc14048d585460aa446a4b7f8b5210b25bec29903be0a525bdc27304d21dda5bcc4ed083a127c5bbce150b69214e0a7885296eb16442928459140d128e33085e5047e2dac251430b889a0ee41854b73829e1c245b8c5e516df0be43834b6d8b521632185c2cb0d2e0b9c1854b6b85e6026c1624aff95fe24ea5b4cb5111c52b7656e893e96cf09944c74b6585f62d8e4f1884390861b1a5b0c2a9088d2d7e17d870c96bb105c17d83cc96b7173470c4b5987661c325abc2fd0d2927d615c816313e92d5613488b296a30aa45a84237846e385a327c2a90c9d2d4e152844695fb170c57e870896a3053c58f4b4f84da2322324c19d0c912ca659486c6969b053442d4b4b84561b7415c85a703ba096a5a4c26911592d1e15c821305b12d162d5825e87ff0efc1ff464f829e13b458f45598dba0ae459f450d891a1c1c24f82f309b60e3c2ac8561009214b40f5850d0c9e07125a1c20b05bd2d062d38b34967f07745674b3d8e12179459dc4ed13c52ce64c2826513e12cde2f28ac7093d14e62c0828886f30bf4223870915ae14e42f2837903722afa59ac4f9051117462e881529667179455f4b1984560ae414a49f58b562b3a4c3c93d130e27d2482cb1912092cc624689b4965b1fc45058b2b84e62562594c54507a525f64f4826512f925c61348970920724741368902964f09a44cf46638cc616e42a284490ad60f42592c2fd0d371a6c1e94673876219ca591c3b105fa1c32590c2ed06c9261e1328986963f170c24688e8963b168c26c4a8784360ed45434b1b8b32166c4c646b78d6e16d2335c459060619aa4b7c13112dd))) (q (ReplayFast.packedGroup 6 0x8940df827f1192226c13288ae896714bc259427f924a1d9441185c313da27cc4b983b509d209fa0dfc00d036f115c2e682c70b02162c06f867b06a60dfc08484811c8d020e04181bf0fe2020c2b981bf001a1c1c0db813108ae173433c8685168614aa17ac14f0c9106de006867518f606dc29888db09d627a20dbc2f511da286c38486490d42053c0db894c8e0f020c0df87ca8ceb11a433a4573810606fc2b94679801a38f40988ce708ae2b4422f8e0f019e1f7c1d9843c8ae715cc51f8e3d14c20ecc0068ad108be2df4067843c8ae738f43e5857311ee28242758a5a8ae738f43e585730a4a17345468a6111aa389a219c433154115ce71e87cb0ae623b471088fa8ae708842b982a514c20ecc5af457394023884506454f919a3884469440b85f62b6c5c3870c837f21dc0064083810606fc2058e3d14fe29842988a268817020c3e581bf801a115c2e682c70a5606fc0988b4b0cde102c06f8927048204a425187f30a622374499850d8552389a251c4a310fe24ec13389848947128c43d893504ce2602251c3b511c624fc4c4888109e209fe2d0827e8253128c0948887131e099c4a441298252260c4a0412985f60ec41e68b630d46146c383812909e2218a251c87d126d102e006813108ae17344cb82c6837f1fcc5be80df001a115c2e682c70a56090415f81bf081614c44ef88991c4d102e4f6893504ca26045a0827110f506fe1da8b7d019e06fc29889eb126609944bf8b4110f20bec71242bf857e28a44728a191282053c4fc42bf943a23bc517894f05fa0ec40a7840a837f238c50b82bf106a2dc43564083801a115c04181bf026216cc21fc471090d0b4e5288a3f15020ec41e841bf837e1fc20e2c14f0a4a1c3422282f30a3614320dfc5cd11fe294451f83b1037e1494546895f029e0bec25141bf91fe28441528221001a115c54081f31c7a29845a985ed0a8a15cc33c83cf01360b4c067843f038a053c121895e81071fcc006808308ae17345c281be89df0034098845704c6383a13fc48d029e086413f41bf837e0ecc2a785a307a213ba0dfca3d09d22da40df44ef89de29da2a7c2fb158e2d8a275c2a51c4d0f4617d84e916c50afe0a781bf848224fa041c5cd001a115c5c282bf0b66249c04185a314ba28bc0df8a4114aa0ec427741bf89d623ba041c92716961f743a9848d145e13ac4c88a4107620f440df808312950f4612182890136136c17d83d089d706cc5218a5707622b24444814b09d62d44418854f129d16ce06f82bb05290afe15f8e3d0fba123471e8a03124e16cc41f82a311f21c2241fca03107e25de1d88a42907f1d4c5a98545079e026c121894e857f0afc5c745b39c7a28ba21ec43d0d5a1a8471444ef85f613845b14413888a146c3868707146d0b4e14a82d3020d06ce26e852f0365015e22d83e0801b13bc41f8057001a08ac5cb4057801a104c2d9805704562c9a02bc41300ae1fc2381cadf127516ce00684130b6308943b6441389de20fc006822b16aa2d442d8841289df0034112877289bf16a42c6834d89262aca17fc301058900363f487f3069a015c00682ff167e2ac217fc5b3162e20fa006c00d0b660bfc41f8b170ebe0aa41348b5109be13bc2738703131a29244fa88848e072f5c5ba87f68c8b09cc46545b3869a1dca2acc5b316a10bfe38182ff167e156471e8b99107d15661a68976882712344cf42ff801a104c41f82ff069a20fc381800d08261da44778a5d1486053c2cc864504d2137c4c9855914ad267e0a78b7892ef2df406f87688e0720fc1a68e3d162a1da2209c3b91c690d36334800c85ff104c3e742f594020a94476400d907e0d343e682631c7a1c0c4bb8927083203ac246890b09da2d444a7890f148a0ecc2cd86f50de62d8c21c869f05ea0bfc0064977933e09a44ac490b96aa22a2475c59b0f110d3641f8057069a249c3e6826312e22cf4596476384e6253a1d7cb7b0ec50d3641f834d06fb282c1318b2a869b20fc475841901be0a640ce84510b86098c4b8870915ae1a841a6835306fa0ebc22f890a92e32f5467d48eb93ee098c473c273127d214e4af8cb114211c0e6738702907f015c3fc47038dba0ae40ee8b810b5a362a367c6cf04e62c42367c9771241153e70486c6836f0bf45c983d2836706cc2f68703163e1b8428c854f0362042a0d9c1b30dc21b043678831036e042a366c89b04e62322286c385069a1432355c5a108851aa60a782a912e225e4324c5c30c9119162da8e15106117e634f8b9a8a3b14945ad443b829e10ea251c3cd08672c3c383440b90862afa1bcc5c306f1015e02b87e884ff10e435f8830810717e4384405780ae249c04182630a3a09fc3f9848d0b4a1c243f08b37029e1aa213fc959107e253a02bc64500ad04a60a68852810723ac28e8057169638fc041845b124e1fcc246870904fe04a41da89ee8253239c094898c84ff23bc4c98129829e086459b857f0945020e5a5827f124e0b0c07587030d5604a452e8a4d147210cc230808282531c2424689ff11f1020e38486a10bda1ad420586cd08f611e4041810f00f604a24ffc7cd07661f644f7c7890bf308642d085f891f3290c4c98a2f0432168458948eb84c61dca2adc4170ab5223629986c68d53169414483e709b61aa4471483f8b4a0f9c144893f09b61aa61d98e1c8c8b) (q (ReplayFast.packedGroup 6 0x10ce3d5840b8f0e09ac3a1438b84da09dc39742318b4e08c2140c457058d0236045808d0b1908c6117825a8443117431641f3921e09bc4344113874a044a0e2c3c7073d06ee2cb8a4882270bdc20b8de2820f1f3420687d881f308c420787a08107003422b8083081239040418409001a115c083822b0886044c29280f90911044e0418409020e044c0e281f3037608820e2c22b001a115c0e24221844209ce1398772844310544fe41c5838a20ea0f9c1070ff22c2404141bb845619a2089c1bb0eb2020c0dd840b0106102408381bb086616b40898e4714f5044e00680830812041c2218927086616b40dd838b0442128c115845703e613ac4ab814f088a044c2fe819d05020abc2de8123091113ae5798082894710247238a088377020c17a8107086616b404184090886249c1c584a309d613bc46a81bb11f513be2d68af289d7391c47044a38946020c083838b091a10cc2d68443124e2bcc46a84450a3613ac4ad814f15b113ae22189270375128e0418107086616b42048e470f9510ce04181070716128c2198a7f15fe103c4fd89588947020c083838b094613ac366840f0c8a2272275c4eb081e15644a344eb91ce27da251c083020e128c58488fe8947041c219838b12be2d4422fc4e91501110e1158e3c8867020c2048e4b020d0e2e1158240820f020c204800d08ae041c292851d091215e471e80f996fa03e431f838a820f041c2198d21075d10f620d874e8867041c17a80828817106c3e342f588361f3215fc41508361efa13fc41b082a237a118c41513d9041e083885301061024006823115e6115c2bf858107c207160e28488846308c4041800d10ee102c4714231801a115c041840904fe08c415f800c8463162c11882330cd60b2c180801a857f0bd40e282be84ff003443b8107010609fc219827f081210f45a884db0b7d10f6206876684ff10240df854f1c7a09fa219c40d0fa5041e0838082882716a426841078812041a1bcc3790f95102e206875086f310343eb4107801a115c2448225038a090a041c00d06f204c45c68083020e09a63b982690f110fe667c8bc1065633d21e8c4571c810df6062840486f30de458b808286f3041c3b9436588ae176a041c0830ff10bd622b8488838b03dc5be4083838a06fc006808308ae07145be848901ee0afe3578aba84432e1c45141e988261dc20e2c00d010610943fc41bf8b02391a0dbc2e50631041e6908082813f138453a4083813e102c04f8acf036e020c08381c5037e1c0a0e2c3f912a906fe5c584e7160616d2083c1b7001a027c04182250b662e2c3e387dd076637d4356810701360f3c2a286fd0b6a139c3f741078262115c08380cf103227120dbc00d013e0bd42e6800d08ae027c0e285790bb608ac112858b0262020c29582bf15ba242c0db864f037d071604f808304822b3c71e8add038a06da0dfc3b307a225720dbc99304d2253a094c3b11105027e0418129044a08ac0df81e9091a170c094822b044a15e410b8083013e14740db822104e6170c246822112060bf41b2889f11260ecc2cd844286cb0a941bc86ce844308843548b4884432484480891d0766166c43541b78af214741b2409f83d204a41158225010606dc13988a904e6088404f41b78252089404185af036e24a20f4c0830252089411589048253020c1be8083086604a41318e3d03d225c471341e98b5e07a2094c129086613ac09480831c7a098c3b14129810610cc71e8129119a07161d982fb09da2d8a094c1290866098c71e8a030a621e741d9800d08ae170c4b881c5125110ce0948083086627dc473808288671e7c3a782a50b26147424685c3088a146c4da87ae837f06fc1368273121106fe4bc89228253020c1208129010609040df88e71656088413988a884430a942738afc837f282c46b84e716a224a2094ca0f04e62572041c083025206fc20582208827053c47f440b801a0bd60988b42844315e428e822b044a23541b289870442267417a840b11fd0bd647682f51435088646a82208817053c21982fd12f906fe0418129037d08864988957114e0de44a641bf844a00340df8675147e088420588f70a1a296a205c00d0cea088453083b305f60f44219814f11f508864ab895b1c4225320dfc22b044a085c0df8a3f04420b4c47b8a4b0552053c1d882fb08250afe06f8e3306a506fe49e895712b6251448685c3091a19220dbc22b195d04a60068877036e003422b85cd058e14ac1158225046606fc098866f1c1e033c06f8129124e128c56883b308be10f20dfc1b7001a115c2e682c70a5606fc1158581051213e428741bf836e003422b85cd058e14ac11582250466085c52981bf026219bc70780df0252128c3b683b3091a102a0dfc225036e294c0df892f128624ec4518b22837f06dc1b2822514a608ac10b848d037e0afc1d9840b9266251c48782fd0d550d9611282330b16003422b80df06a60d94009898a837f089449f41b7801a21dc006823309de06dc11582250a9e16c40df892716ce0ecc205454f967224ea0dbc00d046606dc277c13109de0a3c16d41b78af2003428e822b044a085c2b981b70cf219ec38386a10a9d1c1e2c089e08cf319e43bf82650f451a861518e268cf70ecc17d83d1114a2d6233cc48d0b8625044a589070c930ec42d08e7515cd15ce2bc851d0456) (ReplayFast.packedGroup 6 0x59a0b5c03f18ce001c62e801702c20c5a01fc08f18b2001c62e81e318c6077462f8287088215241d084ae800f003c003816902e600fa003c441002e05ac63783a30982319c47985491e9a317c0ef800718c513062a484b11522316a23ac34518d905ae36b854908823c3c737816b18c6110400b860d18ce12c4003416b83be05ac62f4441811e31640498091002e046c637813d173a12ac5548aa708820fec63884c10639046608c807f002e05041438f4d1cae03641cc8639086231a4780836b0a0a06921fec31d08ea0ff228ac3fb0639133626384cd0b1911d628a84748ddb0d0c638463d868231b2308caaf18e1152e03b85368a9301d429bc13d173912ae2a58c6689370e841d1839d18ce31bc46d8c6888c73cf46324441868631aa01fc03f173910061958c668593386c127c33718c904f676a813d093631c209ec15f027a31740c88611002600fa09ec13d18e62abc0098040827b316c0238169027a318c3978e990cb2064c63082c90dda31aa123c013062904f609e815f88ce319a0aac1e718e504f60ef8c5f18b6011c0c98c61027a05a40aa824702b218e478086ef0a0a18f425581e718e6142463486b109ee252c76a82531c760efc21883eb0d62129c59082ed128a2a6c62b815f18b211046378401023e10bc2398462848f091c62e824d049e315a090cc730a920e5c03e84a70242315c08e8f0f095a14da090c3130241057e0af8e7903e9252e36b8c7283df0e740f7494986822e722b9c0910ae505be09f816f02b51b5e1cb8c6a8c23130c18b454b865631aa233cc6b08ce0cac5ce4441888238ea0c3c4bd18e2132c62e8175094e079c0f08c6318be395c74c865918d6152c0c345e38c22315a233c31f1daa31920b5c14102d6319c0b88aaa82d7050462d816b0362056c25386b118d2142463585490bc504861cb8315062e0fac1fd83f7094e31bc63681210a6e119c25586d6928b0fdc6368c65066631aa25dcb05080d12de25d84b69287250c617832b1bc5250e18f8325188d23be20d88ee8e230a7c10e87109283149c10781cc922324f414f82a51221231e50289d305622662459c8d711660ac446345e380fa178a277c78909de1eb22ffc5ff0f990ff61fe858c927b0a8c154829d11690e1622e83849277083c0234183830634a40c58bdc830706040c18c008bff17fc3b94937812a038249ac989137e0ac44fb49319382263415889fc925f0cac18f8c3292530edc5b649258426066a2c1c3a908f903d62c180f4924714a470c49218b021624267491d89b60cc454f490d921a24745d281b1175124760da81b917c1126e62d849b18c9243e2258352921b2e9c5ef81bd1805242e5bb89d4921306a402f81d0920f13641298292920b05540ca490382c613ea450c4d909fd2196432814b114124061bd896d094923ee06f8b1891f3106c3b248f783521b72477c41d0f8523b673a849c8947128c3f4428d8436067c14648e78a06104a472c4590c2518662c8861891bf078c26c48db87e6094a321c0b70c85235634a8aea8dc72fac1978d4889670cdc6ce44658302061437184a483f3138c259410f822e043c5de415380ea04fc01181b102fe07e42328152919b176408447538b22172c3a948af8bb2073a15ac2b505ce0022452cb3b08362dda451c83b08a6107c44fc039059519e62488678913b116c162489982c6065a449c4f90b7d223e0a6814b1125222627884e9111d221e2c886c49107114c244426198c6315c62c8c5d04c2317a43ec24919b51e8612687a090f7148c1404879811e031a435c23d01e61c5a05ac0310169218e176831c90a71eb43f481270e5111e61d1839708f120fe7388194906b149c0e6482386be190a40cc087019114e629c82408fbf124c18984d489cf139c385c70b0aca158c47447dd81563932309c5c90a420b1a13dc61304f5135e26b85b486230d8418847d383ba065a3e3c39b072a0e8c6fd465d8986386a283c5070cb91efe1768e3b0dee124418e47ab889a2ad23d0c24b1ab91d8e1928de68ea711342ed4655813a0f4a21cc217087117c62f885b48c7f148c32a45d786ce149431f40e58bae0392142c5a5050919e628f86788443016c110405380de014a227c521089d1aa622586a881bb114406e46bb889a1aea1c4c087018d0e1e1c485d9070d1cbe1248ab6800718f42fd803d0006056a142c42305091c1e11482428e07171c15085ec8d9f030c18b84048c6704c431943bd87720ef407446cd807202d2322c64514210f061e082f083772ae40dd46af9aa231440b78d728d5b383439846758a7a19d42ae46ab85362252354c4690d791a862e385c313ad19ee2e285c7138d19e629d83e2838b07146ba8c9b037234da0e2c1c5036206f464a41c5991206d469740dd81ba0712269c41309a519d60ea81db07c5193e32787728cd70a7c14e88a88c9f09d43a242b5856a0022324c58b048515662ac88fe8c8b276c15889a28c5b09dc3a245fd84da21b22decc151b360c946cf45b3853e0a944d945b18b5608b42c6459785ca14c22bcc41d19b115ce049858c8ab329fc0cf89da8a63089c114801a845b08b4298454f887a28c2298c22f003503e607c87aa878716b41e1822f0b19147617a8a308a1f10543be450d882a1d9a139c7ad04e61fe2277c2b10f3513ae20b8b9489471f84221c4610fb1))))) (q (q (q (ReplayFast.packedGroup 6 0x1266116801b0932279a164c4ed059111d619d8321176d119e137887488c7246c415809d137d11660358ed686e31f0404e876880430dc40104391876e1b0a010c3910041113e3d4874104e21dba220c18f03ba072a21dc7e50f52049c393440b8d4e08fa1fac3f50c5e1af2202c2ab054224520f0c5890b0207740f084d0880303841a942b1834a0ac2194c329125d0ff62c88928855f114c157411d88aa04720acc5c902b102ee2d480ba87f706bc48842ff88b20bfa1fbc5c910f50fae1088834874316a43ef41bb8b5e06ea0a2c0ff02890e661db88a2872b168c57a41b38b8606ca1c9c23508750de628f867486d70afc1bc43558716102a1a8c0af016600e435d415d82ee057218ec57f1585025604a8943065e0c9c1908c2c812b025418e833b066630da18ecdd7068230a204ac0951bb10c0e17e841911a90b263848e510bca15944da42b78d8226d42b485ec8567223470342b1856200320abc4f10b420c3c245815709690ac62948b5a855f10941f0428d84a22bda143c099060d09862e8860284b714a4503425789c2122c7158ac484a32c3c24e424f8b46391a04ac0951bdd087653c8a810a5e29fa0fbc35f0c860f1c0588039006a113a0fac39303c20a4a0f7c4eb15de1f0a0f6c45905950746202808706f9070e10d829d047d06fe0df8240837b10942df41a58a422d6a0c4c5c7043a1baa09ec14f0d82197c2b8849e824304f4090418787ea032a0c1c5c315c905ee0bd88050536200a0bdc2a5053e20720bccc2d06e230aa0bac8b719ed00ae00f802900562f92008c011002a02c2095c111025505ce17d825682df13dc326416b8e1215a424e415f9c0237a40adc33718a1056629182c682ab149c3a940f5854203d20a2c03500bd05060ed81d50e0104f60bc8182813f13b404f4121830605dc0b68bf0823b15d42bd8e22813f13a404f4119803206b40f087fc81af00ac03680ef0df2035a078c5230352074206cc3a90a99034e2928e10819f172435940c18a4e08442b040bd86062a9205dc4930626133a05cc52903a5026600b8013015d001e0038c9d191606c464b409788c2293a04ac943066e30e2049c49109f502460eb82d8811f06d42f0407f85e6242a03cc21b0556053c146819f038603c411f4069841a0b7a01fc52303520e4a013c5890afa096a002c39500e20dc421b80d70c4e188c013860506aa00140284007800e35dc0dc8d38800f06f40da8d308007000c635846718ce04f45ce833708c5000e0018c6b08ce319c09e8b9d000e315c08f808e800f31ac2338c67027a2e741fb863c800731ac09e8b9d049e119c63382e50006317c635846718ce01a418b81df062a318c0f08120800731ac001846718ce01a403c8c5d027a2e740b98549007e3d32001cc6b00d201e462e8549027a2e740b98003000e318c1cb81548007119c6338003018e0fec03f4079827a2e74635840118d604f45ce80790cba093a03ccc6b027a1bb45ce406998c201e462d8c6b18c201a409e8b9d012217d474b816f03aa317a048c13d173a152c7a04069827a2e742558c6b027a2e7401fc4a70591001e62b811d0bc5000e0af8069000e315c048813d173a000c05c8069000e315c26584c303ae07746398c7118c2317c0f185470a920624631811d007e3c3c15885e903fd000e001853680ff31ac1ca8c6e8007000c05c807f18e206240bd807918c101fe261817718b9000e03280670172129c0038c5700fe005c18a83eb017638c40018c5d0996130c6398c71093611d2048c24d18b901a66358017062a01a463783f318da04f44a4408f98de0fcc31e40698a96005c18a83eb000e315c03f811f072a12a201fc03f18c201a403cc1d718b900fe01f8c59012e025400b8aa9154e01a462e84cd062d01a60038c57023a01fc00b825100d219c415b40699d6a3a640608609105900fe0038c57023a0abc0ce807f002e033c01f80d9086201e462e8141011e31a471d850504c2034c0ba861100d1023e03f800718ae047401f80d9086201e462e82510282005c047831d07d612a40fa83510c2d023e25381ef030e31ca03cc00718ae04740ce80cf00f23c3c25681e518e6023c25384c709861bdc6388c690a8e142429a408f800e315c08e807f002e0c741f5824b095101e60f2806998e60e8c1ce8c6f18d21efc37b8589013100fe0038c57023a188c05e803f18ba07944a5403f8c4a01e432586211d3205041288f2502b207b4159400780fe005c5548aa7011e02440498c590882001c63981db03ce07846308c6318be15241438069007e319c28a8c6f07fa31a40fb839b1d1900fe0038c7303b631840f28c5d02e2079c63181e118be05140038c7303ca31740478c5903ce318c0f08c5f050e05040ed8c610a92110403f80170c723a647808e951dc2069406c83990a0a00fa034c00718e6079462e81e118be05040ed8c610a92079c631808f18b2024c0488aa9154e129c26284b718ce31c40ba811900d2056a003c00718c207640ea81d718c6317c62e816b0c720dac253824910590dae0b58639000e31840eb8c5d03b2318c0ea8c5f0172319c1248eb882d7023c62c800718c2076463181d518be0a1c0eb8c5d0282110403f80171e023a540d280d90a0a142401fc43106d631a2003c0930122005c00a8aa9154e001c62e803f18ce05ac266831d0186) (q (ReplayFast.packedGroup 6 0x1a44276804901f205ec30d80c70312102413f840f815612ac02b40f981f2012400686910b32088e256840e81f31a44276804904c605ec30d80c701f20622063c5ab0446058c726825f0142031a0c4c4150b6a1bcc37a87df02f6173c485848d05e618142fc8189053e269421c89a683132d3c4658189116917e60bd841512160bcc302848d0b6a1bcc37a87df0b9e0a9414d8b4f117610e61d884390bf1186e30d88d1053e26ba30dc2a5053623022ccc2250b56058c35944d785f2242a256c2a5054e09b4400440f906e0ab446b40f98b5e1024220866901f20a6c3c7840f0f211106220878b05421c72220c2a705361c6a20ac5990b3625d414d896686f726ec14d89f08093098c30a8049095a016458d869109da0c3431e89eb053609b44b1430d93ee0a6c13689648093194c30a8b1b04c61a44276830d0092229436c404986f6186c024430d861a1e9a1bdc4f50f8101263488263009210544178790861b0a9c14d8824809313b430a8b1b0d2216d437a86c104c6209c43e82410092207c4f240498b12160427685b50df617bc37a85df05f222f41d384d706f614b4186804909b21104490487d966227ac40fc2a70536207a100c1610402065243ac245041a21ec02f830505161b54217887490f700d401884410329017e10682450ca602b4438805f08811de62d485890ef214c202cc529048a21e414580590402074a43cc201017102fe05f81dd10e1186e29482410b0e186a43ac245014e21c42618191012921c6020819490cb0bec17c87ae8ea71d4c0e547a18336078401781ca85ff12ac17f88028e5f084c27a872e895b16bc2564495892a1e82348c6150d211de618984d88d231a443bc885f882a1f62348c69110ca098c35084ed05ea217a432c5a9083e0edc41d83990d86137e43281d0856b0ad42c9859709bd21962cb824090bf39442b3859b17162d944c446918d2216bc28e877989da1de42e187f28d23215442f85cd8b9a08941fe8493092a1a4242fc4ed0d421de242ac41d0fd1214600d8244909b0c4c4024843844e006c05e8530906b364c3038d72905b09b43d3477991d63942256c0f904da12b22f6c7090bca17b437a85b50aca166c3bd88710ef120ae2c5824089d713ac44d829f122513ae15484ea84ff16bc13f82a501f12076006877c8ddb14a4376480b947226fc4fb8a9511c51ffe23480dc8ddb083412081e103990ed652783b514bd195632a87ff053e202a36dc6ed054a0a6c45f469180361a42335c28f016e090a2f5c66b0db50efe03d85ea81bb0efc06e8f74900b162c114837c9007090412280a70a611f7e3ef82a5053622aa3efc961053e22b2355c26d0f590fee49e83fb0d56225a356c38b0d5918fe113863e8cab0ab4150889485fb0bf432a47c19282083c3e943079076026418347bf8a52186a191c91d064630a419a8c368bfb17f439847a98a621e8600d82428efb1df414d82a511851df6469829f13610f3e15583ce8ec70ab4154880a8ea739c40cd472f82c2065a380c1310019023604680b08df3083436a46cf8b5a1b3a376c8cf053e26b224cc44b0bb505ee0bd849905420ab445a46eb90f2096236bc6d705520a74428435387721134200808906a51b5e42f829f10990e4e1c988688b1b16442e583b90b1916c601882c4877716441dd85b08d67097c11180c7010e090a353c4150e6d006e056801a84b708ac12d829489330a9c0bd430787320c1a205c89f07c10c1e183839087ff172424c40a588d20ffa00dc0a500350f3e1d8809d08160f3a349c5cb01a519d629285608ce3107c1c84669815612ac55d465f88aa29ca095c0230255051e0a381ac8a330bcc04d868882171afc28c810a86e717640e9436f806e1b9a0bcc17906e60dbc1ba8bae8cbb01040cc46579206066a31fc0110485097648f89d484b721e412e41a5828618fa041c25b034a020a324c593019d190e29482c686070bf418185650ace210c24e463d96ae2baa31cc58f01a518be15683b315e1184e22e86128c4f08341228ecd03350c461e383110035189618081ec8ae715cc063417982f22eb2311c3251ac507e624781f88997132c43e8cdc8be3158c2b585f083130ec40c44621815619a42c583e08c2f076416d46118a4a1a12146c2fb09160a32306c0ab1139182e22686928c1311a44e142e381560b8a05cc05b0171181605586491139180e24583b10b3a0bec47645e982e22f822f1c5270d0917863d08ceb0492338a2e8c52f0a99167e24584dd093901e635f86c91d5a167c2dc80788b430be4480457589e2138444543298652312c3b18df28ae308746ea44d58b12160426a81e512410ca632b83291879152e1d283ab13710b8e22d82e28a9337546e285091afd151e42a88648a6f07740e645359a1e254228ac07d0c1513ae14e88b8874713b44444397872e0e8c1ce8df8878f0f1c1e2801a82eb22dc0ba8c7906ea340a1acccf319d633a41ac8cec80170e0400544cd85420a7440941118b8e276a087c10f179a04445dd428f851e24da0dacd2d190e06d469a44cb849a25a2263cded1b1214246f044c5853a200a260c39310d212de0a5814d115112be393809d0edd12b63bd8787081e1df2255c58b0cd112a617e8b2910e1127e270848b15890fbe20883b508c20fba24dc76b082e1d921d4c3a90aa1014e0298ebb1df1) (ReplayFast.packedGroup 6 0x9142db85890516004c27e853f0122188c12982d903aa0a5a048cb1d11be0242123cc31154630ea012c025049a31da0a1c14307c5007600e81c59d9a091200ec2d3003a01b610984c8803b098c169863f003a14e4060806d035a0dac21581d70cea018c0e2885b09e205fa072c173005901b600e853906d610ac00f832d1e7a0cb4129802d02e60e1c123805c805b37a46f18343185d007e27886ae803b098c00e81bf06d61a4431f81ad00da15d41228ea7003e071416c81e30bf21caa00fc61505aa075c303401d8d2218fc0d6806d0c2a0b4c21584290b5e13cc24184810966090412281670c56039429285530aae162c14582d9073e004c18d8369048a0a2c00e8223058608d42d58689003e00b40b9859885bb075c0f182dc851f2fb46a6832b1a9500e601c830880db185416982c3046a15d416f82db0482091411185570aaa075c2c385810b120a3c14586850026007401a806d037e2bd427f406d8a8610ac214847f0b5e13cc18d847308aa112c1b485ab09be2a640bc806c8d230b4c32dc3eb03be2b82303c2490f1112ce2158429090609042c382c6877f12cc6d1439b825e093437f8d0481df2ff46b283371ad901b6087806d049a2f145e38bcb07360efa036c06d102e17cc1cb87c701de344a036c10f0c0e01b45de8bcd17b201c432d4607821e2e8c5d08b9f176201ec32d412f82ee181c13c84770bf611646488337192501b6036812e805b05c40bb802c8bf317e40b88177182d17e65fe81851ab1173e3598bfc8493173c126824919dd173e3698d5e803f173c00f80250d2116ae2d585f882ff31446a886af02fe075c6d34689848216042c9858704c6162c0a382c3046a0b54344890d0eb10b4e3f9859305a6090412285870de716042c4803101191bb60db832c8d570b9419642d385a616bc1b584ed08561aac111815e8db3005c00980b08d6735941928d6a8d570124169469d8bf61162348cc91194e142465540498b5e13ec0248502872b34246b9824d10690b4e1ca82d28aeb185406342d386d60b4a1cac5390aea0e5427e46898a9e19a60c2818102ee347a31ecbe917e614245ef462797ce2fac18f8be4872b0e540f381db05b117e62fc8bfa89bf173426f4395848a0a2c00982410b12188c16c81d70729188e0f183948c2f06040bb8d2b1a3a142469145f997ee0c7c5fc402d805a174660c85091805173e2a785cd82ee16ae2d58337065635822d5c6231ad11676647833719190ca66058c530a12310a191c323065116666038c350a1230aa2bac2451d9a159e10384c88a9f09f423b85fb007a116403b8cad064a32a2287c337064a33f226fc27d08ee17ec74484590929132677e82d8895f00e412244ad826a0b7a255cc4d1882142460444a9988a30342848c54892b32041958c7e88cf14ac02e838688cb01040568244887b0f74047c301011d10e63f384110fad01160228244883304d40c54097812e29aa20ac58905e10ebe2c4849309290e464e888f08717145c34e437b85f62ca44f14355833e238204bc09714bd0c3617d8e1315ed0c0e01c84c9002e02c217fc05f0a050ad637482f08447088c12242a7888a146c17d849d0ade1c32136cb290b3d062e30b82de82d7122c25441278d8205aa047c18b048500360068783105a003600686ab011e106c3bd408f8d561ddc006840909da0ad41368719054e0ebc04782ff0ce1023e38c82a70f02049c71c82f30d761a24131877f0136023c3ba42ff85e638e215ac6ab0a1e0032136c40f075d0036006826d07161dda136c00d04d90a96189829b885e0df213fcb010f3d09b62d7835508cd00363558783075e00342e186ab09da36844bd82630eea0a6c728425d9466127c509420f895e1f220fcc3ab0ba1074e293820f039a074c0ee883e807700ec482418b8b16210a09ec4190605020e22e8082823713b42ba40f9855204f207ac29f0ec5023e2e380f480df01bc04740bf83161192002c11b000902e6291890880ff16740fc40498c2a0124204807f001a1a4413180b9087a23bc156829f07a2106c41040b98092102405c8855105620ec1cc80f9072102e60068049081201fc348826301720f442bc404984c601fc05f869109da0974024874f053e1e3a12ec759053e1e5a05fc0bf00fe003405582ff0486161c397852b0c31088e01c828a81f316a426f40c790321c1c06440bf8d2201fc13180b981720ab414f871a81731c54150874880ff0034106807f017216bc43a862680ff0834122807f10f6017c145407f841a090437687a080bf0914056820d017e21c402f81dd0ea50126452856716c9003634885af009203e4063800d081201fc0bd82230a9e0624152829f083226aa111c0ab153901fe2e688ee801b185434880f9018e088c00687df0b361a4407c80c704460034276861b00fe22940c4407f8fba02ac25587df113a166c03f422381f21a4430a822283130624464829f13490626152829b117103e62d780c704fe14740c4827f01f2098c30a869109da09b427686c113420dec598825d13b909fe32980f8818f098c0248691018e09fc15a841b05361e7a15ac41b0f1d09fe0248263018e062427686910c2a09b44d0830c84db1bd42da859b12f5062634882630c2a0a6c136877481f31a441318440818f18542d4883b076e25ac056841f03a20b0415a83908093))) (q (ReplayFast.packedGroup 6 0x36aa072c3050059035e5418cc3064a332a063c8331771023e486808f066e0cac6cc8d8302a6350a047c90d0b7a2b4c0a981b4803f00b400f833b0666312a00fcc330682379a00ec245003e00740538040803f007403e801d003e194c214407d8daa076433f401f837e007a025cd050dfe2f22015c0ab011d007e01584af003a103c00f86ab061101260eb819a803f012400e83d106f2007a024c01d005601f4310830480570074171836b005a007401582e306d6007e1028a8d0a42007c02487f880570074171836b005a164c00e82e306d6081402585db003e13ec281801d1006124c04a8253097a130c0ca820d03aa00aa016c02d018e0cd40ad40c7988e0cf4700404b803e007422b82e306d61144068401f803e007406380d7095e194c214830506121b541bb82e70095035e00e842b085a10f405586330262199477f40c7803e00740638e470af616041bb824301560c12063c01d018e103c00f836b060a081430840c7803e007403ec45b08ba0c1200fc01f00fa031c722831a80fb007c03e801d0c0a10a409886d50cfe185474086850aae0c8a063c01d0c0a10aa00fc07d003a031c2df860506d608143428525005a24941b581730242007c0eb855e803f079400f40c780fa00742a182c30c0a06fc1b582050d0a155c29284c90127025427f84a7098617e407781731a8e30bc6ce88b100ea38da03ec01d08b6115c214801d08b6115c0f7845d0baa17642c9807d048a0404372866f03c6007c072407d837e185400e845b08ae07bc2ea85d90586164c11a8241048a031c2c08589020a03f408086e505be19bc16e81df0aaa13fc26c80ef04a611bc06b402b852e14aa012cc1d063e308200ec01d08ca00ac1698024808713b422f402580860094103819a804b010c0158025095e01f412085810b2e13ec04981610329024e27d8093031e14fc26c40d188d6019c2518dfe80fb009400e824507ba06fa033c54f0fca0e9c3da4025808600ac00e8025012609042c584fb00ce0b2c2ec809504a612f431a40678482089c12280ad0f5216042c585c907b61a140b0819503aa0da4032c2f10a261362012c04302d200ac2e4801d058608d42d78ac911ca185412281bf018e02b41ed84c9058e063c37381d50636043c2d58025049a189c13d8ac0808700ac2e4801d0b26090412285810b12010c28f80cf110e01bc1ed83df037e019427f815e80cb147c29d89068087007412280ad048200ac021806507ba165c19640658056010c12085890b0201bc191831b0a7e1342021c503003a09140568241044e16242e481bf00de10941ee83db058e13f43d4804304a612f414b81df026a0b6a021c5890b160bc42898b1c80570074021841908a609041228587044e02b434287a900560c04295806d04c61854122801d0086090401583dd037e106422985870d0a02b411387a9060214ac17281ad0b12160406382c3046a01bc032812109aa166408d839480cb154c450402b80de00ac022c207032900ae037801d083209042c586c3084a114c2c3868500861854063824504c603b416f82d90c3e12043d580d10042079c2af402184c618542c982410b0e034c2a1824505be3a9c30f8227035a11cc16182350aa6175c010807d023e0114097402180ce01942f983970f8e00ac6a98e051b2a37f46d481b10041047e30b811f02cd034620c801d0482162c36180ed05be010c1228ea7084a114c068411f82fa181a076c20b0086106400e82410b161b0c2128587048a114c0c5861d01a303b420c801d0482162c36184250a0501f60a2873e80df075c0f182d8808b01f4022824d02ea1d3438f87b301a21e32022c637008a16740378459066e2964670811f1dc103460cf80d119a905e6126810f87f2143c0874117865218dc13c86670bba3a5c32c8e6b03fe35d2037cce51a1a35546ab8c8f022e01ba022c0451add04be097807d895605e40b3807d03fe141c1d641678ba2304a097c279025e11dc34e859c828b1e0c13787f081db0e8c07686850a5617ec1c340d78736035a087ca971785035e5e88bc918862ecc6178c4f04fa043c5ed8437010a035a012c5ab0b9a009202fc5ab02e2173460885bd063e303a021c01d0586164c11a805f12d618541208263048a196c0638587044e05140b381cd08a61b1432f84fd0a72048408d85990c7a071c1ca83dd0586071c0f0854101c20c8c129873f098e152425483371ae234440218d9083c30b5424386e9064507360e681bf0a0215d20e6c42d09fa14e20a2c01d048a02b412085870cb6017c0e684530cbe137c21282ff03c2080c16f81450395073612281cd0a52080c31ec2df05b20514311c1df0395137e2c581bf0596140c26f46078c2e18f20e6c203039a077c09a82d68bf7094c19145998d4e1d0a0afc5bf0236057a2bac5bf02361bb40afc37902bd153e1d283ab0f71137e2cb84d486f315e421c404597fe0cdc6b3401d8b2600742e4804504821bcc122404586f21324022427d985e2ecc1ba8c46804b09f423b85fb025e153c22c802489672fe41908bf688ff148c5454379840e01121b4c253097a0a5a0bfc17f17f60cec6b1417f86820ccc5fb4045808a05fa089ca1f144a28ec0898a6882ff00740bf82d3848216241bc417f86d20b4c1b5842b074605fc1118de905f61cd21b4c50305a700740df85390482) (q (ReplayFast.packedGroup 6 0x6fc36c84ef01da0dac1be8201062d00460088244803f21946d8401180361b6402480110072007c43b83e50db20c6401c809480b3370c6be85091ba500c651b81491379007e0188049000e025400f801b0db2004402c83170bb2112c22a84b906c607d409d824080b3012424480108093006c02c82450516004c11180070022012443b8ac90119012612282410b0e074c00380110cbe102404d80430882012408882a70f95012602485f10f990166122801b00b20c0c0038011159221dc04840ad800e13ba050c5c90259023618c80928117172c24c405d854e1f3202cc01b0606001c00d809b08120b04008859300b201740068645031a1fc43e580d308be0dea02ec01108aa148472f838e80b3006c21584090022001c04d817b00b202dc35440598cf601243e58b250f75012627685ec8037001c099801b1106004200dc245003600c60038132805b121c1b382b48037004421282410036001c08f401b815a14c420f83d708a6023421f40118022091400d828b048208940e281d30116016411180070d420b0409c811709b621ec0f584ef0882019c68a86a50875006e00882410b1608942c081c503a6089c12280ad003600b4312805d1c8e162c024803101410176185835280631604426402d802209141208227003602b411281c503a6001c16083dd005a108404982ed06a611ac25184ef1b9236cc19b8c24805b09041128007085a012418980928023098c0458011000e003427781bf0eba1e643c387110fe10046122805d002200c4145401180ba022c003842f002206b4111828b006a00b4003811a805b041416084ef00ce34fc6518d7b1b5e06e4016413b842e04be00684ef0eba1e640a487f080bb001c02e808b001a09042c08b350ff10176131805c8243168c5bf405d800e022c120858100ba391c08fc00d0ff101760e2805c81031de40c880ba80bb0904045822710a20914056805d048a020412040918636024a040c0070b0e0f74056862b012602040248421063502061ed83dd0582024c176831306a6119c1c6808109de128c04840ed81da308a08dcac9070e1ac40494117858213bc0338daf1b960cf46104105885210bc2d28b34820316940e8406f844a14c408c806e81df13e458340e589d213843f540d189c2231a049c2c1012502c628f853d052502861bc842d0c4a0342048c0671b91023600b844d06c21002045c007048a0904131808b0b1616042c482c1011a0a2c11180310122147c0fa8b35085e1474050825309de36c4053cc23064a36ea050cb35051600c414d813b02ea075433c4091811a088c122800704c60b04048842903de13bc6d880a103ee2192050c46b0946373a048c08d0446091414580310026001c13182410b1216042c5808b0121024e277802481230b0404881f709de0284049831700490286217851d00ce371a049c53f09ee05842094091818a11b4203814102ea0c5a046c2410b12023428f82090a7a11941f181dd032902360038241048a098c113801b011a0b0409c846509de024423584a310a6345a048c3e7048a02b400382630582090402485810b9205c440283dd0049012627d80490cb902361b0835280df1624298835d0869017e24b8296804311bc1cf401d94da29842308a50800f071430a800700fa05dc0038021003a178c108866515c2040c0ef88ae803b001c00e806f004219dc2d2880300be005c00984fd069a0c4c04881e704060b62037c02100be001c2c989230ca6039202fc20d0991012e00b85a905490086010808d05b2079c2af8021011a001c26d804b06ee091416c82df000e00740f3855d0a3e0fa42d28b350d32078c0ef812f058603fc04d8409046a017c0a287f3023e01ba02fc30500bd012e010808d05b2077c0f381e3048a001c16f812f0a860b0c11a80ab020203fc28e842f0c9218442fc8305012a03bc0258145049a045c3c1408d848208a42c0858b000e007404680930cee0a6c0a9810481270084003801d012613f416c81e303ce1de4009880281270084264408d8ca6001a010c20b004101be1bd8734805b0be417d88d88043001c1208581048a029c05088030ca600740108289040e075c27e81db0ef100862c0858b0a3a10bc14d8153062613ec016400782ee185420c806f05b20b7c04681e3025e001c00e859301a6150c43b82c304c6091412082d30cd6162c2c085890452079c32d86a90976054c33880b100260c5c269855d0042120404982f502361d0a046c4c900df082c003c419048a001c32f808d0c79001e2b382450832007443b808d05b20b7c03781df1d4e140c1d18121000e1caa046c08d05aa062a046c2450482164c2b385810b16075c2c48419003a21dc16d8e7d0976054c0ed8671011a004c473831682ef161c12041758336130c0ca4171862605d2047c171030205dc692405f8b56043c02f808f049a213a09dc13b051505d61d783fd044e21420b8cbeb02da2fea072c42f0a3a03920b3c3251a91057e2d4834d09b1056e10584ac82a712bc2cb4145964219e435840ef82fe03ba097ce7d0e0e031208dc11b02e205fa08dc11b025e0cec1a08d9a825f30541998c0e82370efc60b4105820a10bc00f40e58a060392082c3b70c1903f617d87c881db371c19b8db0803f007c016834506720cfc616402581da009419283371b7103b66d78c1b0656) (ReplayFast.packedGroup 6 0xb9c1c1804b022e05fc0998397000a2d6473187cf19420fb463a4005983e2efc5e78c21175602140024039926a231c3018930805b002400f85811c8e00442c382810b12162c22b81c50156007400382c1003603ac0b48305005a13bc29580ff035e0c142a08111026600e40278c9f066e328a01cc30505f6306a00fc01b003a1504003800d0582191404f401d8482007c008801b1006004c00480070ca600741fb806f063600ae27781c5060a0b04012401f801221dc00ec01b09f605c200dc2630482091400e80110156006c0038ac906d610ac16084ef0086374200ec011100613dc11480070582006c00880c9003a052417284c3097a18141b5842b049200ac02f81d5038a05d200ec245000e13dc2c485810022026c055801f09b2064408f87fd0039007e27b801b002202ac215836b0452032400382c1097e092400f802b801a1e1a00fc01109ee006c00480070156026c22b859301420b04215836b060a03b400f401b84c609040088803003602ec0f283a0805318a4234880305da037200dc0111006006c003800910ee0044323821700260c4c040824500521ff443c812e8053026c43b801d860a0b0400e401b8b52002400884bd097e200c3ff801310ee08a42c3858b0b52191c2c98029005612ec54680e9119a39c41c1837f003500ae11480c480530c142c485870b1616a422b817706ce01942ed401d81da0092004c2630022200c00e80090f82001c00880090282054c00e8029001a19143508019058206b401582f305ce0b94175803914f2122c27080710f2500e605d84cf024210e402c87f0805700640d68007001a0b0430280ef0c8a00ac05d8a3f05f629e42708db4805728ac2138db100ee35f200ec00902a6001c26d84f909ea074c014800d0d4200741798a79150a01c4715401d801200e429280110032074c0038153005206b4006801d09f213d426d82c10c0a024451f82fb070a0bb46d58025005612c40c88d5a812336dc6c0807785f6044a01cc019002200240e9800702a600a40d6801d09f204ec01c40718b6623fa025cdc11b9a0cac6134039801a0b0430280390ab235e2015c6db1c7229c2014c013002e147c0a181d50ab9007600384f909ea136c32288c7001a147c24b829305ce1814048893516061392004c153000e0b0400880930ffa003400e88790232002403882f300560b94174804b013e01dc072802880ef0b046ea80ad1b01012e46384e1009501c60a980930022002400e80710c0a1ff443c8119000e0b0403b813305f636d46bc80ad89c213a41c88a6e80ef001c16086051baa36dc17d84e10f8901c6008860502a6024c3fe8879001200740038935118e1a8417d80d11bda2a140bf8e2a8013054c04987fd002221e403b801d09f60ba4172802b015a136c003800900531a840bf8133054e1024080400990f2001c16081191b020b9c004836d01d608d40b48d41027e2a341c18ca51b9a01c4014805103720982089ca3706aa26f203bc113002205240a9809310f202b408c836d000e0b8416081371b6e35e46d68509073a0d5c346868f14b2192c0b48d3b027e1bbc0d18d9702a2064c60d8daf00ee00f209bc01102a6024c3fe860510f2001c17d8138822702b400382c102c102b626d80110126054c3fe8879003a001c05682f3009502b6003801102a6024c3fe84db10f20074302893505f6012e46386a111662a1428d804b088a06cc30d404b8d422074222401d82a6007405d80930022001c3fe800d05822b24322804b05ca18145158427150213a46e8404b9242090200ec0930022001c0a987fd001a0b0427b8645003a05241728313044218145158427023201646d882fb146d0076003801102a6024c3fe800d09ee19141608593003a00ac17382e90012248c08c8a81009628ac21380591b8e0eac533404b89ee012a00ec4f70926004c00c8605015a0f0417883c7003902b627b8013002e0d6c00e80250322057a049c11301260b9409b80110c0a001c0a98179015a0b040bd84e909c228845478a63074a36ba0bdcdb51baa0bec0994179812604dc008814902a6017c0ea87d28227024c17782e5002218140a48153000e0b041898179001a2b245158427022504de003801101260b943028153029205ec09b81c509de0b04088813305f6019c6d7417f8efa186c29786da826f0bbc009801700320a4c27d85d90a460c6c34c8061026e1ba4188417b85de0b9400382c1062613dc515842702f20034089c6450226371a0bcc013002e006414985d90a46018409b846f0621024e008813b012609040bbc58b082905c60e2808c8127001c0e282e7012505860e28024826f03a409b4101848a04040f7415383ca076c0e2819482930bb44014145888a1a6c386851b079504e63508189089216ec09c414191262cd42c082430156041209dc653060902c624b80b08273202c4c44133947a28d451c412d82f216aa08dcdcb065636fa08bcc251b7a0cac6e44111984e36dc19b8dcc813f13ec04f8570803b109c515846b003a373a076c645126a024427682fb07a61a8c2a2851b0dfa16d42b2849c816f1c2458f8e2d0bca0bec12e40918c8a106c49a408d8336075c0cc40499b6200e617c82fb142900c601888e080230714131801080370c8c178834d09f5004600382c1003601240088241048a162c2c082290446)))) (q (q (ReplayFast.packedGroup 6 0x246205cc2a9053a2312032c2fb00c902a62e38058814b257c1518a108097012c0fc40a3876208dc33940a180d6111c38485450bca2d742b784e9093901de032895c80d715a42b58b5d09d20942032c41700b22a142b580d10d8d016634d823d0289012e36f807e807b13a41d5855b13522c2c20b86830d6a1b8423c834b08fa154403a82cf022a399a017cd431a8a0cac31340238436012a008c02f000e029400888f9004600bc052840907a2004402c803d009213b43af85ff0fc2053c2e2807880b30044052802308120afc2258469090900460178023007a13b4052805908120f44008806508a616440248039163e028403b4059805e008c052840907a201ac42f4039829e38ba011c02f000e008c47780a48047029402c80a5014600e401e8049004613b40a784090af21f842e28b910a3201e2051c0a5014600f401140a3814a00e402c845b09da0aa40a784090af21f8434385c5017100e601c864e80cb1d1c13a872a80730ee422680a50812102c34b803901320d4411680870af201940b18b448073029401e85af0072029401e802f11f6102435d82f30d2e13b42bc85eb014638e43508b910ed9029601e84ed0ebe02943b940a3814602a422683ff040e0d8438780f705bd02e604d807880d716b41cc883b015e08bc061825f02c601aa058c6c101f22dac54440a58552029201ec0b1000e00f4058c0b101a6193c05880b9018a066a069c20d0c9d03462a28b5c817302e4003803d017302e432740c98572096a05cc0b901760322042c6c10109032605c85af09f6058c1068195018b0b64738862281770af457040b9800a02c62d78272814f171c2318acc8127249c47b867a8103036c14c40798e12198447440198a42006202fc38701fe2a92025c48b012100ee03c883080230044017c5af007a09ca015c80d0542244a008c01100561854327402b802200ac053401d800a00da008c02f10aa13b401d801105561ca2008c01100760014017895d12a224cc40a82a1055a246c454820d05b20b7c15c812315aa1adc2c140118076004402582ab05522bb441c8809003a2d1c1f58155108e206c0ce883d091a166c1a78510809700ec00880051266205415082ad123622a400e8b470eda2b5426b403b89da1ef4025820d035e00bc32d800502d21fa413487f70e5200ec091812505ae024c15c80808097017c02588dd014b053c38540938d6a1b841d480d908f23aca02fc0051266012e16485630b6a0adc37a403b8e0a160c2b186b6802313b4008802f814a1854327803b014a16bc017803b014a1854025805f00921fdc3af814f10be139a02fc0a50c2a1dca025c0a50c2a01240528615017213b443285ff05ea1f342f8869a8077029430a864f014a196c2768615042602ec025806300761d7c39487bd0fda1f64187814f05f2013464181b7190900ee28681bb1266251c042895305f20c3c35f86c70916145c29984b500760d22025c0a50c2a02c405d8b4701720314276805f0cf6012c17a875f0e521f3404987e08097012c2ff893f126605ac4a9404b8096106c12b892a80bf18a4358805e805f0834328802f0cae0652017c20d005e188a062cb4700dd02ee10984f5113102e620f830681630fac0ef8650814b029400380a6815b198c2b68e2c815700ac13440a795d207ca052c00504d1027e1f0840b050e0b2a049c5c50c5d02462e283ee811713a414640859266127c4a9403f92de07241b240378e2e0a843b0401d817200dc00e800f0026182c01f858901c61a0201fc363007d020639487030f35017e2d6844b00be0fd4052407b87a62a841b8872280ef2be43b6402187721134010858c80e71db414e89d680e3257414e89d8803708ac15c86dd03ba006a037c65501ea0aac2624065876e1a1c205806480d720ec1cc83b7083e019604c86cf015d017e225860880b310743b54051841a07ea027c405101d012e20d89388093012415582a90e2901263a382ad0e2d008649b8020806f02e401b80f0807b001431687ac8057001c015403980461d7201ac6ad086500c60858830805b1b444e7402b805609dc706402b800a17f2014c3b30251008e20e8754803f13a4153401d817200d4078401b8dd60a52002c615000900661af81f480231ef43e6813d0fd1003635880b1062d00260068009014d00366d58c1b065e36c2004c33b06423072002c263000e0b04008800908ae164c00280cf001a090432985870b02034c59a864500320c14215836b00910066008800908ae001412085870ca6160459a80070b26033c006864501a60d945568217058200a41b380310482162c2c985870b02051c59a8653000e00342a18169060a0bec69d8d791b5a05c42a985571b5e024428a8d96800b098c0088803048a001c00d801f001221dc00880ab0636001443c802a800b001c00d801d003e002443b8593000a022c00884ef002e0f14066843100320b040d6852b06b6243c07d80f7038a21dc18d852b08e603ac0b4836d0a82008c69f8d3d06562f8a011c04b0046301460f8bd318422eac284807b0805008e011807300d631f2011c023007a17d42fb85c1165e0d64028812b0929001612282410012004400f8877038a02ac00b80c9003600742a086a1000e0b0407581690b0e085c2c082811c8e0a2420484db005a21e4074831b08e218ec01c802505e6) (q (ReplayFast.packedGroup 6 0x24b2038c3fb054d01763b282710f3d016600885a70512136c723842510ee02cc02c8065089e08540a581f1196e01743b2806b861a1d9a02ec27104fd01662d38e470512136c2128409169619ec037805c809f0044440403d857a19fa01cc7390ed209c43d1402384e21e72006c6150019006e1bd873e801b00c400680bb004600340d7801100b2006c227803909e200f424d8271009d00f6052827100fe1e7a01cc44f00361cc401c807110c20bec01e806b09d2023a038c2a301b61cd202cc0231c9610245a580590ed601c43e1879505f602a202cc0110c9a136c725840916960164039876f0c9a136c7258409014b01fc3b2408f8e1a15bc3c9407380e61fda03fc2fb13520eac34180bf06950166434888110e60bec2e3829d00b1008e30a800d00fe004404285a7051213cc26d8e4708120f9c00881550192011c0498023011e2542011c46b0046254c4a3853501a600043df893280471fb43ec879b00461f82047c7e30f2a1f442518a870fb501fe008807f010b009c3a2407f8fee193426d8e4b0812169c1f380c90fd201cc3b940778dc22b2c23e40738f360eac2e3829d133501c614e8794801b185400640658e9609c43a3404f882e1e7a01cc4170e6900360068031803a009e3d682710ee5006e39d87a504e21daa00bc885061a2202006c0070036005c0068011008e009c1f38031096e07041bb820b060a219401c4031804e0f9c3268011008e39145a586a109b61b5c1c981c106ee02da013ce4b0c9a00440238429004e12dc0e086190aae01da013c0471c8a136c26081c106ee1cec39b873d01a61cca00dc0110c9a392c2d38047003613f401382d9003a078c00a402783b2075c01380308037392c00d842880431db40a7885880370f9c03b81d90035005e09a80d0801f1cb439a87130e7e02741bd400d8c9a17240078e450a3e003400b86130c3201dc3208011004100e6699818517c900760088744802f056c007cb4b0022003c0378613002e0f9c275830505f6019c2608d44802f034432680111696003c36b84fd008e006c16a8165002b005400b401b85b2075c071400f9c96169c00d8491003a003c03b803183b209640ed8f2c801f193400d84c3003a0f9c00786130022011c010c4c1060a2194017401d803a0af4071401d82ca006a00bc6690bd22f7200ac17d02da06045fa400f8036163c72585c90922003c00e801507ce2d2c00880e1026a193432085a703aa005c02784bd05b6019418e868b08da208c018401780720b6a00ac5a7092200442e48b4b1c9610a4010846f0b1e15cc07081350c9a190425382db002a128c2608016803b00741f3858f1c96172400d8491001e2d2c008864d0b4e0b640ef80e10072013c25e8065063a1a2c2368823008e00c6182806710ca00c46a2406587e20952027c49109b20f8c14b83f30bb21af437b40398c9a169c00a403180ce00e4047872a803b392c00d842909222d2c00884090b4e008416f88e5024611ac251801d00ce353a00ec67b08f6151a00bcbef19be349c0ae8d0a802b124425f84c311bd003e00a800f002e0f0c1dd84288037193427e801180220014032801b003a2d04052401d968200145a3895f053a276a00dc01b003a00143b9401d80ca0a8c3d6401b80ca0014008801d003601c410686510daa0ae4061401b8022019400e8031000a1934725887709b6109400d807f102200ac57680c5009d00c6002803100e2083447b86d5018501c655e80b9057219fc403881280630014725807f169601bc016c0690906056200ec065000a0044076801d005a1dc403280ed003a00b4008829d00620ae44ed403184760a7411c802d041a004416b89db0dba2c644fa819d043a150401880f7197500b60028ac90c9a392c328854100d2136c20482b901ae048c016807112a20eac23e80850d6900b611c829d005a1b1c2bb80731396152c23e4073805a1b0437086c70aee01cc4e48583136d01ce03981f9139900b6418802c803b001400e80110ee20074032829d01da23dc0088798803b03b447b806502b201a407880ef11ee0072078c06902b22bb4077c10308fd03b603280ed000a00444af8011170503b60028b4b0bd5035e32880510a520b1c3008068818f035c06340d1857a0b6a032c065057a034403240e980221fe2071c2311b09034610382d880ff081c36a4077857a0b62032c0d100fe21dc5a0807702de00141f387ed01c6137403287cc81c71f243f780e515f9036e00f82fb00d501fe06885a7168201fc723816f084a03663ec87f701431f3404587ec80ff034406d80d1168201fc05087cc80ff03445a080770fee1eb4274816f0fda01fc2cf82f30d7610243f487f30b86060c1688b0c80ff1afc28b87f300fe1f6203bc0d11682036443b800502de0f9c3f687cd00ee1374032c77300ca1fa203bc7cd0fca138407e807681b303445a080d902de1fb43fb808b0fb102863f480a10fed036606885a701b2037672384250f99036606887cd01b2036e25187e916821f843ec87f70b8a104472740d981a205bc06c87ed09c21ef424f82f90d8e14cc3f48e070fb103661dc846f0cf9034e17c82b3093d0346002827281430bec050403b829e00ea062c3b1081a2d92018c23905562114420884909ba00c2015c9170055030e2668919055620a201ec2fb007902e605c88a7053e) (ReplayFast.packedGroup 6 0x8442938537002a13e443640219c961a642df800b09f2396c12781b7046a0134015400b8b7e099c005801189f21d12005c2190022122c1798009001e16fc26d8e470b2a15fc34c800b09421b242dc823f03860aac01086ca801700241338741029e23f4723857b0016190c29483811515002e1068e470afe0c142648ecd00ae0f8400583728043212c4ec83b507a238d2004c0210fd21a641278009036e00441d587d9061e10446f7402180421a641278009036e01540078e4b009e206400e8cff049609346dd81e31ad50086723857d0afe16fc2a1858f046a387c1e88699020e114c157840b013e04741e88235015e022404c84db1d9a01140ee81e303ca33c437887290f361d7c01d87f280130044723857f0d32392c004898d00422654361808b13110086028897f011607b44c440098012004412786990fb20eac208830f063637ba004c23504ce0024008800f1c8e15fc1278699003200841e880b30636041c027c01d199900860278a468013150c008800f049e16fc34c8e4b00420164297831b00b2002402e805b096203340438cc108ea333202ec2c303ba13f402e801d07122eda02ec18f00ba18c4197832500ea361c0738d4680bb063c318807500ba0cec6c180e71a8501766c680e71a95002602e805b003a0194031800919fd01960048bc280c70cec1978cf50013092c0f1800880bb09342588cff17860cec67a405b8b9e12cc19d832f1ac100862df86990042025202cc31b00b237dc6f5832518a5016602c8ddf065e30d202cc321067630fa00ccecd0599003e0078011849e1fb2007c6990022016c72385810136090c2df84db0afe28b434b82cd001e0bcc4a3823b047a38b2008c09b0022391c2c0805880230174449805b00aa026c723857d0afe086403180650c1e1f0c51e8011091628e40488019145d0196031805d1126016c723809b0afe093c34c80650d2e0b3423581b7061e019c2518df080cb1f0c0288a1680c7026c723857f15760f442c082430bfd01763a2809b1c8e01542c0824304ce1dca02dc05b00aa16fc02e84f904ce1d1202ec3c9049e1a6406c405b80aa391c2c0809b04861a644a3805d0ed6016c43483b102ae0e2c5ae405b8d32016c4a3405d9c8e160404d824307920f442ff405b9126022c4ae405984861dca02ace4b0f11014e1ba805280631724018405189c2034a027c08b0f850136447885d029e213a021c0230fd100ce0068788804700343c4804f0e52008c0148285037a0a242d180330f6e1ec43d784e1051900ce01482890af611543218029051215ec2df8409037a0a1401987730432010c31c875b0f921f540a783ce808700a40de82890b460a1405087d8806700140284023804600a6014800d000e2ac2011c02306da06f418280330a4e0a1414485a30636158449d832280670a242d181bd050a0362011c02300661d7414281bd0512168c3a8874f0eae087c351851b093d00ce1b68023009e014403180550052010c3fa80590426013417c819b008200cc6414059800a008c0f4404380a20014011805503d2150c02683a70086168202ac04f06da01440318005009a06f405985ff000501463a2826b04ce1dcc00387ac809f01f4025c00d0f5a1e241358265008f1dcc01fc0050e8900a60148272804f39c4013403d834e0aec141403980aa073a018cac9006219442a0805080530014014403787ba1b3201ac43108d500c627c80c080570a3c3718341064e2f9a014c00d0069009e0868109011202d2011c00d0155008625e831a803f1f2420687d4803b1fb418787d88037010476a85b0802f2e24123832b066e376a008c4e30095003e2e28a42801b03a430a80310b4e0034144800f003a172c723842510ee163c3e680170022172c2258a9309b6102434984c110ca1294363830d0a8a1d9c3d882fd0e41003e0088085001a169c7238289001e007422585cb09b610942048877169600840ac8643007a008c350801b0ece03143b6401b829a2bb400d801e804700ac350876510ca2b8a010c00d0b4e391c1448b4b09b6109443b803d0f9a01bc0598011081200843fd80a7003f007c39340218f9a004403780b30982029c035801b813a01e200bc3650aae1b52007c6150022021400b800d0b4e391c1448011003a112c2e584db084a10242c78b4b0bb6056432181730042003c09886d50392043404d801a80432184437887f053a38e200bc00d0022169c723828909b6109443b84c1002d00762d3800d0512391c21288770b1e004400e8615004200e4011805909b610245b280270a4e084433286d5008e120c2ed80cf01661c940d0402390ee00442d38e47051213cc30a84db0812016417d83cd0d46146c47a84c10942122c3ab4021801a004400e8023010a169c1448e470cb621dc01484f309b61094204858f16ca00dc22b86d50c82155c06782c70042070201bc2fb00f61a8c28d8a8510ce2a2442b40238b4e391c212804e803b1854018800d003a008c01c85a71c8e1094144858f169600dc36a896f007e190402d830505f607f202cc3b312ed00de01180930b4e0a2426d8e4708120a9c5a585a70512136c723842508120bec03d86a30a3612940a68036807300342d380dc804718542d3828909b6391c212840910ee163c0088059007a019401c814b0b8a017470b8023010601c2011c023061a))) (q (q (ReplayFast.packedGroup 5 0x2c7668027006a00e40338de51c060cf4624400f8052116c0068001051215fc1628ecd124a0062000c0190052000c00086190b6e116c075801100160b0c0b48b350ace39c400d86410082011416c8eef077a00841488035039614ac282803900ce363c65980d51b490006014800d08b6004400585851ece0b1401a8ecd00010036014845b0022002c00682c71ece00d476a800180720002006c0290016000c006864d01960f7444881b71daa003c0f1800700661dcc009803106620d0c665823d1a9100c6018824b0235004e019800b003a2f0c1258c1c801f00a400c800d0c9a224400581b70196065c0ec8033003a1782006c029000616dc01b80290026002c001845b07ba001c27e800d1daa032c3b984c9041a063c00782d500a6132c3c4400f821a003c1b7403988861fa2018cd010656341a016c6830bce049a013c00b01ee11bc013402587560c3c271834680470bdc20b8aa0802b149472a400983520134291854d075214b40f58039034900160148005002a004401184db0ee60024012820d0092014c0184025801200143b980110046136c00a802d004a0124018c7cd05f602b2012c047002200fc5648015004900b602380050ee6004401f8ac9002a014c012c02d006200942a0830510ca33246618ecf197901566678cc7063e334a029c14f0ebd002602380090cfd011e002801100fa02ca01fc4f90045005600c801500a600142ff40158cfe026c00c80098cda011c0148005007e18cc0018423002a39c40308eff0011014e008802880a313a43ad404f81be1f82016c02d000501361198080808b0ee43f0403b8c161f82013c7ab0fc1005600185d90ba60044098803b004e005201fc6f9003100962948455008900562128025138a013c00a803f01660132027c42308e60c6c0098042804b11cc02780250085013e0068186809b17fc0634025804a004c3744025821e00343c4812d0496078c012401389ee0062004c013062a002475280c680430084158404780420d92022c0210bb500ee01083650262003a01bcb35003100be00a80468057001400c40218b1e00a200fcac900331d1400ac015000e00cc13587ac802b1dcc133803280231094001400f870623340868089006d002e1f38028801300bc313833702cd000e00387730022002c00482351c8e15fc127869900061b0c16686bb0a16006404b846b01320c6400b40038012004434c801f001216fc00a800b001e093c34c8169063602540c98e711d9a32fc0018cc519a2014c65c40159c960044004874104ce1e12008c0111c96099c3c44011802216fa005c0090016392c3c2800b0b7e392c27c8e5b0042) (ReplayFast.packedGroup 4 0x4c00a8700801f003c3fb4015809e00f2009c04f057606ac14140118022136c000818b0262003c3e687f7000e1fa2008c0290002062c091800f005e000c2048289112216542d280430f36171c14e87d90fda1fdc38287bd0c261f34051848f0fe5003e00c80290002000c0028104800f00a41d5800308120bec34a86b500ed000600380010026003c7ad4007800e003e00780188017007c01440078032005400380130eb63b5403640078052005456480290a86004c17980010006001c008800b08121d5c3a887550092014418783ab005a0d1a00ac029002e006c27c8014803700a456487f70052000c008801305e6001c3b983d907aa1024072800b01621a0c3ec87ed004a1fa200bc0290002004409a8029000600040058013159206dc1ee80110cde019c394801d199632b40798d18802700a400980170c82000400884ac802f00a40008011026a006416d81d91dfa0b5a009c01305be00a40098019051215fc5648001000e00440058213002e39c4020831b1d9a02f401d803500ce00e402a8d1b196621ac6a74017811a0062009c0290002004409a400f80520004008800d826a01a2000c0290002003422d801100160a24448857f058a003c766818b00be009c431846f0072005a007c00f031600a422d800d00020a242bf82c50022)) (q (ReplayFast.packedGroup 2 0x1d6a003c029001600040018009081200ac2ff800f000d002e00087cc800f0064002800b14ca13a4003400f85f609b2004c18b02621fa4014818b002204c400080030026171458384db001e0084091802f08120eac23e86b50d7215dc2ef869f0bde2d8400a8a1711c6002451c82f91665005601187bc8027) (ReplayFast.packedGroup 1 0x9600a400080190006001408280070f9200a40158001001200640018005020a001c1078b0709b600bc20482fb07a61a8c28d8a89001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23281 : (runProg 6 (evenMask 217) (s23281,get4 s23281 0) p23281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h82 h87 h94 h100 h104 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u50 := (R (R (R (R (R Z4893 u12 12) u63 63) u76 76) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s23281 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4922,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1209 87),Z5630,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2237,Z6816,Z2237,Z2237⟩,⟨Z3373,(R Z7844 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5156 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1450,(R (R Z5872 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2487,(R Z6941 u104 104),Z2487,Z2487⟩,Z3649⟩,⟨⟨Z691,Z5314,Z691,Z691⟩,⟨Z1743,Z6252,Z1743,Z1743⟩,⟨(R Z2717 u100 100),Z7276,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3868⟩,⟨⟨(R u28 Z984 28),Z5464,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1968,Z6620,Z1968,Z1968⟩,⟨(R u121 Z2957 121),Z7659,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4969,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1251 57),Z5744,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2271,(R Z6851 u104 104),Z2271,Z2271⟩,Z3445⟩,⟨⟨Z472,Z5201,Z472,Z472⟩,⟨(R u62 Z1510 62),Z6020,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u50 Z2584 50) u58 58),Z7002,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩,Z3710⟩,⟨⟨(R u7 Z725 7),Z5344,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1820 36),Z6340,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2806 126),(R Z7492 u82 82),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R Z5507 u63 63) u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u7 Z1996 7),Z6715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z7714,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4829 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z5049,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5793,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2336,(R Z6869 u104 104),Z2336,Z2336⟩,Z3506⟩,⟨⟨(R Z519 u3 3),Z5231,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6088,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2647,Z7145,Z2647,Z2647⟩,Z3776⟩,⟨⟨(R u1 Z823 1),Z5382,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1836 36),Z6440,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7538 u82 82),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R (R Z4765 u12 12) u76 76)⟩,⟨⟨(R Z1100 u54 54),(R (R Z5558 u63 63) u127 127),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u121 Z2123 121),Z6756,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3124,Z7781,Z3124,Z3124⟩,(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5078,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1392 u92 92),(R (R Z5837 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2402,Z6890,Z2402,Z2402⟩,Z3566⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5275,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1659,(R Z6180 u82 82),Z1659,Z1659⟩,⟨(R u50 (R u36 Z2669 36) 50),Z7219,(R u50 (R u36 Z2669 36) 50),(R u50 (R u36 Z2669 36) 50)⟩,Z3827⟩,⟨⟨(R u87 Z950 87),Z5418,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1914,(R Z6516 u104 104),Z1914,Z1914⟩,⟨(R (R Z2930 u104 104) u128 128),Z7605,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,(R (R Z4785 u12 12) u76 76)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5600,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2183,(R Z6795 u82 82),Z2183,Z2183⟩,⟨Z3320,Z7806,Z3320,Z3320⟩,(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4936 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z1215 87),Z5648,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2242,(R Z6824 u104 104),Z2242,Z2242⟩,Z3382⟩,⟨⟨(R u65 Z418 65),(R (R Z5171 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,Z5968,Z1464,Z1464⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6955 u82 82),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3661⟩,⟨⟨(R Z702 u94 94),Z5323,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6272,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2735,Z7288,Z2735,Z2735⟩,Z3876⟩,⟨⟨Z989,(R (R Z5472 u63 63) u127 127),Z989,Z989⟩,⟨(R Z1973 u104 104),Z6644,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2962 121),Z7665,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4977,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1271 121),Z5753,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6856,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3458⟩,⟨⟨Z484,(R (R Z5207 u63 63) u127 127),Z484,Z484⟩,⟨(R u62 Z1518 62),Z6032,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2625,(R Z7011 u104 104),Z2625,Z2625⟩,Z3722⟩,⟨⟨(R Z779 u12 12),(R (R Z5351 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1824 36),(R Z6360 u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u126 Z2818 126),(R Z7499 u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1058,Z5513,Z1058,Z1058⟩,⟨Z2044,Z6720,Z2044,Z2044⟩,⟨(R u121 Z3058 121),Z7731,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4835 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z5054,Z247,Z247⟩,⟨(R u28 Z1346 28),(R (R Z5810 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2346,(R Z6875 u104 104),Z2346,Z2346⟩,Z3522⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5237,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1611 28),Z6108,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2656,Z7151,Z2656,Z2656⟩,Z3783⟩,⟨⟨(R u65 Z856 65),Z5393,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1842 36),Z6460,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2888,(R (R Z7547 u82 82) u104 104),Z2888,Z2888⟩,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨Z1118,Z5567,Z1118,Z1118⟩,⟨Z2136,Z6760,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7788 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4865 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R Z5087 u63 63) u127 127),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨(R u28 Z1398 28),Z5850,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2428,Z6895,Z2428,Z2428⟩,Z3583⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5288,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1694 65),Z6200,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u50 (R u36 Z2678 36) 50),Z7229,(R u50 (R u36 Z2678 36) 50),(R u50 (R u36 Z2678 36) 50)⟩,Z3833⟩,⟨⟨Z970,Z5423,Z970,Z970⟩,⟨(R Z1922 u69 69),Z6532,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2942 57),(R Z7613 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R u87 Z1177 87),Z5606,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2188,(R Z6800 u82 82),Z2188,Z2188⟩,⟨Z3326,Z7813,Z3326,Z3326⟩,(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4948,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1223,(R (R Z5652 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u36 Z2247 36),Z6832,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3388⟩,⟨⟨(R u65 Z427 65),(R (R Z5191 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,Z5984,Z1487,Z1487⟩,⟨(R u121 Z2544 121),Z6974,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3670⟩,⟨⟨(R u7 Z710 7),Z5327,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1791 u3 3),(R Z6296 u82 82),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2744 u54 54),(R Z7390 u104 104),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3881⟩,⟨⟨Z1006,Z5485,Z1006,Z1006⟩,⟨(R u7 Z1981 7),Z6672,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7680 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4983,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1279 121),Z5772,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6860,Z2295,Z2295⟩,Z3472⟩,⟨⟨(R Z488 u76 76),Z5218,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1554,(R Z6048 u82 82),Z1554,Z1554⟩,⟨Z2632,Z7026,Z2632,Z2632⟩,Z3754⟩,⟨⟨Z800,Z5371,Z800,Z800⟩,⟨(R u36 Z1828 36),(R Z6400 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2828,(R Z7510 u82 82),Z2828,Z2828⟩,(R (R Z4755 u12 12) u76 76)⟩,⟨⟨Z1077,Z5518,Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R Z6726 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u28 Z3080 28),Z7772,(R u28 Z3080 28),(R u28 Z3080 28)⟩,(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5059,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1358,(R (R Z5816 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z6879,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3531⟩,⟨⟨Z609,Z5243,Z609,Z609⟩,⟨(R u28 Z1623 28),Z6124,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2661,(R Z7163 u104 104),Z2661,Z2661⟩,Z3805⟩,⟨⟨(R u50 Z883 50),(R (R Z5402 u63 63) u127 127),(R u50 Z883 50),(R u50 Z883 50)⟩,⟨Z1885,(R Z6476 u104 104),Z1885,Z1885⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7562 u82 82),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z5578,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6775,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),Z7792,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩,(R (R Z4869 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5112,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1405 28),Z5864,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6899,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3609⟩,⟨⟨Z657,Z5304,Z657,Z657⟩,⟨Z1706,(R Z6216 u104 104),Z1706,Z1706⟩,⟨(R u50 (R u36 Z2682 36) 50),Z7262,(R u50 (R u36 Z2682 36) 50),(R u50 (R u36 Z2682 36) 50)⟩,Z3854⟩,⟨⟨(R u28 Z975 28),Z5432,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1928,(R Z6584 u104 104),Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R Z7625 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z1195,Z5613,Z1195,Z1195⟩,⟨Z2219,(R Z6804 u82 82),Z2219,Z2219⟩,⟨Z3337,(R Z7824 u104 104),Z3337,Z3337⟩,(R (R Z4899 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4962,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),Z5717,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6838,Z2254,Z2254⟩,Z3425⟩,⟨⟨Z436,Z5197,Z436,Z436⟩,⟨(R Z1498 u94 94),Z6004,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2551 121),(R Z6987 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩,⟨⟨(R u7 Z719 7),Z5338,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6316,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2767,(R Z7469 u104 104),Z2767,Z2767⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R (R Z5502 u63 63) u127 127),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u7 Z1990 7),Z6708,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z7705,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5011 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1299 28),(R (R Z5785 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2313,Z6865,Z2313,Z2313⟩,Z3500⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5225,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1580,Z6068,Z1580,Z1580⟩,⟨Z2642,(R Z7091 u82 82),Z2642,Z2642⟩,Z3761⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5377,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u36 Z1832 36),Z6420,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2851 u23 23) u63 63),(R Z7520 u82 82),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,(R (R Z4760 u12 12) u76 76)⟩,⟨⟨Z1082,Z5539,Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z6743 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7777 u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,Z5069,Z292,Z292⟩,⟨(R Z1388 u92 92),Z5832,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2391 126),Z6885,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3547⟩,⟨⟨(R Z625 u5 5),Z5258,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6160,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2665,Z7185,Z2665,Z2665⟩,Z3823⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5414 u63 63) u127 127),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R Z1897 u5 5),Z6500,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R Z2925 u104 104) u128 128),Z7584,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5585 u63 63) u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2173,(R Z6788 u104 104),Z2173,Z2173⟩,⟨(R u126 Z3207 126),Z7799,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5147 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5868 u63 63) u127 127),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6911,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3615⟩,⟨⟨Z680,(R (R Z5309 u63 63) u127 127),Z680,Z680⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6236,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨Z2710,(R Z7267 u104 104),Z2710,Z2710⟩,Z3861⟩,⟨⟨(R u28 Z979 28),Z5439,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6600,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7652,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R Z1203 u23 23),Z5617,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2226,Z6811,Z2226,Z2226⟩,⟨Z3353,(R Z7834 u104 104),Z3353,Z3353⟩,(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4923,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 Z1210 87),(R (R Z5631 u63 63) u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2238,Z6818,Z2238,Z2238⟩,⟨Z3375,(R Z7846 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),Z5157,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1455,Z5956,Z1455,Z1455⟩,⟨Z2493,(R Z6951 u82 82),Z2493,Z2493⟩,Z3653⟩,⟨⟨Z693,Z5316,Z693,Z693⟩,⟨Z1756,Z6260,Z1756,Z1756⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z7278 u104 104),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3873⟩,⟨⟨(R u28 Z985 28),Z5465,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1969,Z6628,Z1969,Z1969⟩,⟨(R u121 Z2958 121),Z7660,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4809 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4971,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1265 121),(R (R Z5749 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2274,Z6852,Z2274,Z2274⟩,Z3446⟩,⟨⟨Z473,Z5204,Z473,Z473⟩,⟨(R u62 Z1513 62),Z6024,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),(R Z7004 u104 104),(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3712⟩,⟨⟨Z758,Z5348,Z758,Z758⟩,⟨(R u36 Z1821 36),Z6348,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u126 Z2807 126),(R Z7495 u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5508 u63 63) u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u7 Z1997 7),Z6716,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R Z7723 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4830 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z5050 u63 63) u127 127),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5795 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2342,Z6870,Z2342,Z2342⟩,Z3517⟩,⟨⟨Z535,Z5232,Z535,Z535⟩,⟨Z1606,Z6092,Z1606,Z1606⟩,⟨Z2649,(R Z7147 u104 104),Z2649,Z2649⟩,Z3778⟩,⟨⟨(R u1 Z825 1),Z5386,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1837 36),Z6444,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2878,(R Z7539 u82 82),Z2878,Z2878⟩,(R (R Z4766 u12 12) u76 76)⟩,⟨⟨(R Z1101 u54 54),Z5559,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2125 121),Z6757,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7783,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5080,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1393,Z5844,Z1393,Z1393⟩,⟨Z2423,Z6892,Z2423,Z2423⟩,Z3569⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5276 u63 63) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),Z6184,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u36 Z2672 36),Z7220,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3828⟩,⟨⟨Z952,Z5420,Z952,Z952⟩,⟨(R (R Z1919 u69 69) u103 103),Z6520,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2938 57),(R Z7607 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5601,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2185,(R Z6797 u82 82),Z2185,Z2185⟩,⟨Z3322,(R Z7808 u104 104),Z3322,Z3322⟩,(R (R Z4884 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4938,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1217 87),(R (R Z5649 u63 63) u127 127),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2243,Z6825,Z2243,Z2243⟩,Z3384⟩,⟨⟨(R u65 Z421 65),Z5185,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,Z5972,Z1469,Z1469⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z6957 u82 82),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3663⟩,⟨⟨(R Z703 u94 94),Z5324,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6276 u104 104),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2738,(R Z7317 u82 82),Z2738,Z2738⟩,Z3877⟩,⟨⟨(R u28 Z990 28),Z5473,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1974 u104 104),Z6652,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2963 121),(R Z7668 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4813 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4978 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1274 121),Z5754,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6857,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3469⟩,⟨⟨Z485,Z5208,Z485,Z485⟩,⟨(R u62 Z1519 62),Z6036,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2626,Z7015,Z2626,Z2626⟩,Z3733⟩,⟨⟨(R Z780 u12 12),Z5363,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1825 36),(R Z6368 u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2821 u114 114),(R Z7500 u82 82),(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z4751 u12 12) u76 76)⟩,⟨⟨(R u87 Z1064 87),Z5514,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u36 Z2047 36),Z6722,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3059 121),Z7769,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨Z259,(R (R Z5055 u63 63) u127 127),Z259,Z259⟩,⟨(R u28 Z1347 28),Z5812,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2377 126),(R Z6876 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3524⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5238,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1612 28),Z6112,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2658,(R Z7153 u104 104),Z2658,Z2658⟩,Z3784⟩,⟨⟨(R u50 Z877 50),Z5394,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u36 Z1844 36),Z6464,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2897,(R Z7548 u82 82),Z2897,Z2897⟩,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z5569,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2145,Z6761,Z2145,Z2145⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7789 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5089,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1399 28),(R (R Z5851 u63 63) u127 127),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6896 u104 104),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3585⟩,⟨⟨Z652,Z5289,Z652,Z652⟩,⟨(R u65 Z1695 65),Z6204,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u50 Z2679 50),Z7258,(R u50 Z2679 50),(R u50 Z2679 50)⟩,Z3835⟩,⟨⟨Z971,Z5426,Z971,Z971⟩,⟨(R (R Z1923 u69 69) u103 103),Z6572,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z2943 57),Z7614,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z1182,(R (R Z5607 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2189,(R (R Z6801 u82 82) u104 104),Z2189,Z2189⟩,⟨Z3328,Z7814,Z3328,Z3328⟩,(R (R Z4895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4950,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1226,Z5713,Z1226,Z1226⟩,⟨Z2248,Z6833,Z2248,Z2248⟩,Z3390⟩,⟨⟨(R u65 Z428 65),Z5193,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u94 94),Z5988,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6977 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩,⟨⟨(R u7 Z713 7),Z5330,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z6300,Z1805,Z1805⟩,⟨Z2748,Z7396,Z2748,Z2748⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z1015,(R (R Z5487 u63 63) u127 127),Z1015,Z1015⟩,⟨(R u7 Z1984 7),(R Z6676 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7683,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4818 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4987,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1280 121),Z5779,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2306,Z6861,Z2306,Z2306⟩,Z3489⟩,⟨⟨(R Z489 u76 76),(R (R Z5221 u63 63) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1574 u23 23),Z6052,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2634,(R Z7028 u104 104),Z2634,Z2634⟩,Z3756⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z5372 u63 63) u127 127),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u36 Z1829 36),Z6404,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2837,(R Z7514 u82 82),Z2837,Z2837⟩,(R (R Z4757 u12 12) u76 76)⟩,⟨⟨Z1078,(R (R Z5520 u63 63) u127 127),Z1078,Z1078⟩,⟨(R u57 Z2089 57),Z6727,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u28 Z3091 28),Z7773,(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R (R Z4851 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5065,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1359,Z5828,Z1359,Z1359⟩,⟨(R u126 Z2386 126),Z6880,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3534⟩,⟨⟨Z615,Z5244,Z615,Z615⟩,⟨(R Z1630 u64 64),Z6128,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2662,(R Z7164 u104 104),Z2662,Z2662⟩,Z3806⟩,⟨⟨Z885,(R (R Z5411 u63 63) u127 127),Z885,Z885⟩,⟨Z1888,Z6480,Z1888,Z1888⟩,⟨Z2905,(R Z7565 u82 82),Z2905,Z2905⟩,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R (R Z5580 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6784,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z7793,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4872 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5114 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1407 28),(R (R Z5865 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2454,Z6900,Z2454,Z2454⟩,Z3610⟩,⟨⟨Z663,(R (R Z5306 u63 63) u127 127),Z663,Z663⟩,⟨Z1712,Z6220,Z1712,Z1712⟩,⟨Z2697,Z7264,Z2697,Z2697⟩,Z3858⟩,⟨⟨Z976,Z5433,Z976,Z976⟩,⟨Z1931,Z6588,Z1931,Z1931⟩,⟨(R (R u57 Z2948 57) u58 58),Z7628,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R (R (R Z4798 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1197,Z5614,Z1197,Z1197⟩,⟨Z2220,(R Z6805 u82 82),Z2220,Z2220⟩,⟨Z3341,(R Z7825 u104 104),Z3341,Z3341⟩,(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4965 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1242 57),Z5730,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2256 36),Z6848,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3427⟩,⟨⟨Z440,Z5198,Z440,Z440⟩,⟨(R u62 Z1504 62),Z6008,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u50 Z2576 50),Z6988,(R u50 Z2576 50),(R u50 Z2576 50)⟩,Z3696⟩,⟨⟨(R u7 Z720 7),(R (R Z5339 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6324,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2770,(R Z7480 u104 104),Z2770,Z2770⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R (R Z1022 u82 82) u92 92),Z5503,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u7 Z1992 7),Z6712,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z7707 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z141,Z5032,Z141,Z141⟩,⟨(R u28 Z1300 28),Z5786,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2316 u46 46),Z6866,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3501⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5226,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u87 Z1581 87),Z6076,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2644,(R Z7094 u82 82),Z2644,Z2644⟩,Z3762⟩,⟨⟨Z811,Z5378,Z811,Z811⟩,⟨(R u36 Z1833 36),Z6424,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2852,(R Z7531 u82 82),Z2852,Z2852⟩,(R (R Z4761 u12 12) u76 76)⟩,⟨⟨Z1087,Z5547,Z1087,Z1087⟩,⟨(R u121 Z2117 121),Z6748,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7778,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z5072 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1389 u92 92),Z5833,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2393 126),(R Z6887 u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3550⟩,⟨⟨Z631,Z5266,Z631,Z631⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6168,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2666,(R Z7202 u82 82),Z2666,Z2666⟩,Z3824⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5415,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1902,Z6504,Z1902,Z1902⟩,⟨(R Z2926 u128 128),Z7597,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5586 u63 63) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2175,Z6789,Z2175,Z2175⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7800,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4876 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5148,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1416 28),Z5869,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6912 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3619⟩,⟨⟨Z683,Z5310,Z683,Z683⟩,⟨(R u50 (R u36 Z1726 36) 50),(R Z6240 u82 82),(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7268,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3862⟩,⟨⟨Z980,(R (R Z5442 u63 63) u127 127),Z980,Z980⟩,⟨(R (R Z1950 u46 46) u54 54),Z6604,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),(R Z7655 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R Z1204 u23 23),Z5621,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z2233,(R Z6813 u104 104),Z2233,Z2233⟩,⟨Z3355,(R Z7836 u104 104),Z3355,Z3355⟩,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4924,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 Z1212 87),(R (R Z5646 u63 63) u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2239,Z6820,Z2239,Z2239⟩,⟨Z3376,(R Z7847 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5164 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,Z5960,Z1459,Z1459⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6952 u82 82),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3654⟩,⟨⟨Z696,Z5317,Z696,Z696⟩,⟨(R (R Z1759 u100 100) u114 114),Z6264,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2719,(R Z7283 u104 104),Z2719,Z2719⟩,Z3874⟩,⟨⟨(R u28 Z987 28),Z5469,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1971 u104 104),Z6632,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2959 121),(R Z7662 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4810 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4975,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1268 121),Z5750,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2280,Z6853,Z2280,Z2280⟩,Z3447⟩,⟨⟨Z476,Z5205,Z476,Z476⟩,⟨(R u62 Z1515 62),Z6028,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z7008,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,Z3713⟩,⟨⟨Z762,Z5349,Z762,Z762⟩,⟨(R u36 Z1822 36),(R Z6352 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2812 126),(R (R Z7496 u82 82) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5511,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u36 Z2041 36),(R Z6717 u82 82),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3047 121),(R Z7724 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z5052,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z5800,(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2344,Z6872,Z2344,Z2344⟩,Z3519⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5233,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u28 Z1607 28),Z6100,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2651,Z7148,Z2651,Z2651⟩,Z3780⟩,⟨⟨(R u1 Z827 1),Z5388,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1838 36),Z6448,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2884,(R (R Z7541 u82 82) u104 104),Z2884,Z2884⟩,(R (R (R (R Z4767 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1102 u54 54),Z5562,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2126 121),Z6758,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7785,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5081,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1395 28),(R (R Z5846 u63 63) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2425 u63 63),Z6893,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3570⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5277,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1689 65),Z6188,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u36 Z2674 36),(R Z7222 u104 104),(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3829⟩,⟨⟨(R u87 Z961 87),Z5421,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6524,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2939 57),Z7608,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5604,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2186,(R Z6798 u82 82),Z2186,Z2186⟩,⟨Z3323,(R Z7809 u104 104),Z3323,Z3323⟩,(R (R Z4886 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4942,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1219,Z5650,Z1219,Z1219⟩,⟨(R u36 Z2244 36),Z6827,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3385⟩,⟨⟨(R u65 Z422 65),(R (R Z5189 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1472,(R Z5976 u82 82),Z1472,Z1472⟩,⟨(R u57 (R u50 Z2512 50) 57),Z6963,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3665⟩,⟨⟨(R Z704 u94 94),Z5325,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1765,Z6284,Z1765,Z1765⟩,⟨(R Z2740 u54 54),(R Z7327 u104 104),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3878⟩,⟨⟨Z1002,(R (R Z5480 u63 63) u127 127),Z1002,Z1002⟩,⟨Z1975,(R Z6656 u104 104),Z1975,Z1975⟩,⟨(R u121 Z2964 121),Z7669,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4815 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4981,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1276 121),(R (R Z5760 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6858 u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3470⟩,⟨⟨Z486,Z5209,Z486,Z486⟩,⟨(R u62 Z1520 62),Z6040,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2630,(R Z7017 u104 104),Z2630,Z2630⟩,Z3737⟩,⟨⟨Z782,Z5364,Z782,Z782⟩,⟨(R u36 Z1826 36),(R Z6376 u82 82),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2825,(R (R Z7507 u82 82) u104 104),Z2825,Z2825⟩,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨(R Z1074 u69 69),Z5516,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2054,Z6723,Z2054,Z2054⟩,⟨(R u121 Z3060 121),Z7770,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z267,Z5057,Z267,Z267⟩,⟨(R u28 Z1349 28),(R (R Z5813 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2380 126),(R Z6877 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3525⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5239,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1614,(R Z6115 u82 82),Z1614,Z1614⟩,⟨Z2659,Z7154,Z2659,Z2659⟩,Z3801⟩,⟨⟨(R u50 Z879 50),Z5395,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1871,Z6468,Z1871,Z1871⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7557 u82 82) u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R (R Z5571 u63 63) u127 127),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6764,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7790 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5101 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1401 28),(R (R Z5852 u63 63) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6897,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3589⟩,⟨⟨Z653,Z5290,Z653,Z653⟩,⟨(R u65 Z1698 65),Z6208,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u50 (R u36 Z2680 36) 50),Z7259,(R u50 (R u36 Z2680 36) 50),(R u50 (R u36 Z2680 36) 50)⟩,Z3837⟩,⟨⟨(R u28 Z972 28),Z5427,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,Z6576,Z1924,Z1924⟩,⟨(R u57 Z2944 57),(R Z7623 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z1193,Z5608,Z1193,Z1193⟩,⟨Z2207,(R Z6802 u82 82),Z2207,Z2207⟩,⟨Z3331,Z7817,Z3331,Z3331⟩,(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4951 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1234 u72 72),Z5715,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R u36 Z2250 36),(R Z6834 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3417⟩,⟨⟨(R u65 Z430 65),Z5194,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u94 94),Z5996,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2548 121),Z6978,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩,⟨⟨(R u7 Z714 7),Z5331,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6304,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2757,(R Z7456 u104 104),Z2757,Z2757⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R (R Z1017 u82 82) u92 92),(R (R Z5493 u63 63) u127 127),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u7 Z1986 7),(R Z6680 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z7686,Z3018,Z3018⟩,(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4988,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1288,(R (R Z5782 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2308,Z6862,Z2308,Z2308⟩,Z3491⟩,⟨⟨(R Z490 u76 76),Z5222,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1577 u23 23) u63 63),Z6056,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2637,(R Z7030 u104 104),Z2637,Z2637⟩,Z3759⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5373,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u36 Z1830 36),Z6408,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2848 u23 23),(R (R Z7517 u82 82) u104 104),(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R (R Z4758 u12 12) u76 76)⟩,⟨⟨Z1079,Z5534,Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6740,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7774,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z5066,Z290,Z290⟩,⟨Z1379,Z5829,Z1379,Z1379⟩,⟨(R u126 Z2388 126),Z6883,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3545⟩,⟨⟨(R Z620 u5 5),Z5245,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1640,Z6136,Z1640,Z1640⟩,⟨Z2663,Z7176,Z2663,Z2663⟩,Z3821⟩,⟨⟨Z917,Z5412,Z917,Z917⟩,⟨(R Z1893 u5 5),Z6484,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2911,(R Z7573 u104 104),Z2911,Z2911⟩,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5581,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2164,Z6785,Z2164,Z2164⟩,⟨(R u126 Z3198 126),Z7796,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4873 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5126 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1409 28),Z5866,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2459,Z6908,Z2459,Z2459⟩,Z3611⟩,⟨⟨(R Z675 u46 46),Z5307,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u50 Z1720 50),Z6224,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2699,Z7265,Z2699,Z2699⟩,Z3859⟩,⟨⟨Z977,Z5434,Z977,Z977⟩,⟨Z1937,Z6592,Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z7639,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4799 u12 12) u76 76)⟩,⟨⟨Z1198,Z5615,Z1198,Z1198⟩,⟨Z2222,Z6807,Z2222,Z2222⟩,⟨Z3351,Z7828,Z3351,Z3351⟩,(R (R Z4901 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4966,Z35,Z35⟩,⟨(R u57 Z1248 57),(R (R Z5731 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2259 36),Z6849,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3428⟩,⟨⟨Z459,Z5199,Z459,Z459⟩,⟨(R u62 Z1507 62),(R Z6012 u104 104),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z6990,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,Z3707⟩,⟨⟨(R u7 Z722 7),Z5341,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6328,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2771,(R Z7489 u82 82),Z2771,Z2771⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z1023,Z5504,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z7708,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z5035 u63 63) u127 127),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R u28 Z1302 28),(R (R Z5787 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2318 u46 46),Z6867,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3503⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5227,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u87 Z1584 87),Z6080,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2645,Z7120,Z2645,Z2645⟩,Z3763⟩,⟨⟨(R u1 Z814 1),Z5380,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1834 36),Z6428,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u87 Z2855 87),(R Z7532 u82 82),(R u87 Z2855 87),(R u87 Z2855 87)⟩,(R (R Z4763 u12 12) u76 76)⟩,⟨⟨Z1088,Z5549,Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6749,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3121 u92 92),Z7779,(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5073,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1390 u92 92),(R (R Z5834 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2394 126),Z6888,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3551⟩,⟨⟨Z632,(R (R Z5267 u63 63) u127 127),Z632,Z632⟩,⟨(R (R Z1656 u94 94) u128 128),Z6172,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u50 Z2667 50),(R Z7206 u82 82),(R u50 Z2667 50),(R u50 Z2667 50)⟩,Z3825⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R (R Z5416 u63 63) u127 127),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z1903,Z6508,Z1903,Z1903⟩,⟨(R (R Z2928 u104 104) u128 128),Z7598,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5598,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2177,(R Z6793 u82 82),Z2177,Z2177⟩,⟨Z3318,Z7801,Z3318,Z3318⟩,(R (R Z4879 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5149,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5870 u63 63) u127 127),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6937,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3620⟩,⟨⟨Z685,(R (R Z5311 u63 63) u127 127),Z685,Z685⟩,⟨(R u50 Z1729 50),Z6244,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z7273 u104 104),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3863⟩,⟨⟨(R u28 Z981 28),Z5462,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1957,(R Z6612 u104 104),Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z7656,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R Z1205 u23 23),(R (R Z5624 u63 63) u127 127),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2235,Z6814,Z2235,Z2235⟩,⟨Z3357,Z7841,Z3357,Z3357⟩,Z4905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4935,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1213 87),Z5647,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z2241,Z6821,Z2241,Z2241⟩,Z3378⟩,⟨⟨(R u65 Z415 65),Z5168,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5964,Z1461,Z1461⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z6954 u82 82) u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3658⟩,⟨⟨(R Z701 u94 94),Z5319,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6268,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2731,(R Z7285 u104 104),Z2731,Z2731⟩,Z3875⟩,⟨⟨(R u28 Z988 28),Z5471,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1972 u104 104),(R Z6636 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2960 121),Z7663,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4811 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4976,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1270 121),(R (R Z5752 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2289 u100 100),Z6855,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3449⟩,⟨⟨Z483,Z5206,Z483,Z483⟩,⟨(R u62 Z1516 62),Z6030,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2613,Z7010,Z2613,Z2613⟩,Z3715⟩,⟨⟨Z774,Z5350,Z774,Z774⟩,⟨(R u36 Z1823 36),(R Z6356 u82 82),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2813 126),(R Z7498 u82 82),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u87 Z1051 87),Z5512,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u36 Z2042 36),Z6719,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3048 121),Z7728,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R Z5053 u63 63) u127 127),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1341,(R (R Z5801 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2345,(R Z6874 u104 104),Z2345,Z2345⟩,Z3521⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z5234 u63 63) u127 127),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1608,Z6104,Z1608,Z1608⟩,⟨Z2655,Z7149,Z2655,Z2655⟩,Z3782⟩,⟨⟨(R u65 Z854 65),(R (R Z5389 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1839 36),Z6452,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2885,(R Z7542 u82 82),Z2885,Z2885⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z1106,(R (R Z5565 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u121 Z2128 121),(R Z6759 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7787 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4864 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5083,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1396 28),Z5848,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2426 u63 63),Z6894,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3581⟩,⟨⟨(R Z650 u69 69),(R (R Z5284 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1692 65),Z6192,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u50 Z2677 50),Z7223,(R u50 Z2677 50),(R u50 Z2677 50)⟩,Z3830⟩,⟨⟨(R Z967 u67 67),Z5422,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6528,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2940 57),Z7609,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5605,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2187,(R Z6799 u82 82),Z2187,Z2187⟩,⟨Z3325,(R Z7810 u104 104),Z3325,Z3325⟩,(R (R Z4887 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4943,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1221,(R (R Z5651 u63 63) u127 127),Z1221,Z1221⟩,⟨Z2245,Z6831,Z2245,Z2245⟩,Z3386⟩,⟨⟨(R u65 Z424 65),Z5190,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,Z5980,Z1485,Z1485⟩,⟨(R u57 Z2518 57),(R Z6966 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3668⟩,⟨⟨(R u7 Z707 7),(R (R Z5326 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1773 36),Z6292,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2741 u54 54),Z7367,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3879⟩,⟨⟨Z1003,Z5484,Z1003,Z1003⟩,⟨(R Z1976 u104 104),Z6664,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7679 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4982,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1277 121),(R (R Z5767 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6859,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3471⟩,⟨⟨(R Z487 u76 76),Z5212,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1553,Z6044,Z1553,Z1553⟩,⟨Z2631,(R Z7022 u104 104),Z2631,Z2631⟩,Z3739⟩,⟨⟨(R Z783 u12 12),Z5369,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1827 36),(R Z6380 u82 82),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2826,(R Z7508 u82 82),Z2826,Z2826⟩,(R (R Z4753 u12 12) u76 76)⟩,⟨⟨Z1076,Z5517,Z1076,Z1076⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨Z3071,(R Z7771 u104 104),Z3071,Z3071⟩,(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5058,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1352,(R (R Z5815 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u126 Z2382 126),Z6878,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3527⟩,⟨⟨Z599,Z5242,Z599,Z599⟩,⟨(R u28 Z1618 28),Z6120,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2660,Z7155,Z2660,Z2660⟩,Z3803⟩,⟨⟨(R u50 Z882 50),(R (R Z5396 u63 63) u127 127),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1879,Z6472,Z1879,Z1879⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7558 u82 82) u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R Z1126 u94 94),Z5577,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6770,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u62 Z3183 62),Z7791,(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R (R Z4868 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5105,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1403 28),Z5863,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6898,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3596⟩,⟨⟨Z654,(R (R Z5291 u63 63) u127 127),Z654,Z654⟩,⟨(R u65 Z1701 65),Z6212,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u50 Z2681 50),Z7261,(R u50 Z2681 50),(R u50 Z2681 50)⟩,Z3840⟩,⟨⟨Z973,(R (R Z5430 u63 63) u127 127),Z973,Z973⟩,⟨Z1925,Z6580,Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z7624 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z1194,Z5609,Z1194,Z1194⟩,⟨Z2210,(R Z6803 u82 82),Z2210,Z2210⟩,⟨Z3335,(R Z7823 u104 104),Z3335,Z3335⟩,(R (R Z4898 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4955,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R (R Z5716 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u36 Z2253 36),Z6835,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3422⟩,⟨⟨(R u65 Z431 65),Z5195,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u94 94),Z6000,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2550 121),Z6980,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3677⟩,⟨⟨(R u7 Z716 7),Z5336,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6308,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2766,Z7458,Z2766,Z2766⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z5499,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u7 Z1987 7),(R Z6688 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z7697,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4822 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4990 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z1291 28),Z5784,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2310,(R Z6864 u104 104),Z2310,Z2310⟩,Z3498⟩,⟨⟨(R Z492 u76 76),Z5224,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1579 u23 23) u63 63),Z6060,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2640,(R Z7084 u82 82),Z2640,Z2640⟩,Z3760⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z5374,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u36 Z1831 36),Z6416,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2850 u23 23) u63 63),(R Z7518 u82 82),(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩,(R (R Z4759 u12 12) u76 76)⟩,⟨⟨Z1081,Z5537,Z1081,Z1081⟩,⟨(R u121 Z2112 121),Z6741,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3105,Z7775,Z3105,Z3105⟩,(R (R Z4854 u12 12) u76 76)⟩⟩,⟨⟨⟨Z291,Z5068,Z291,Z291⟩,⟨Z1386,(R (R Z5831 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u126 Z2390 126),Z6884,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3546⟩,⟨⟨(R Z621 u5 5),(R (R Z5246 u63 63) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z6152 u104 104),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2664,Z7179,Z2664,Z2664⟩,Z3822⟩,⟨⟨Z926,Z5413,Z926,Z926⟩,⟨(R Z1894 u5 5),Z6492,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2917,(R Z7583 u104 104),Z2917,Z2917⟩,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5583 u63 63) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2166,Z6786,Z2166,Z2166⟩,⟨(R u126 Z3204 126),(R Z7798 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4874 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5138,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1412 28),(R (R Z5867 u63 63) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2463,Z6909,Z2463,Z2463⟩,Z3613⟩,⟨⟨Z679,Z5308,Z679,Z679⟩,⟨(R u36 Z1723 36),Z6232,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2701,Z7266,Z2701,Z2701⟩,Z3860⟩,⟨⟨(R u28 Z978 28),Z5435,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6596,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z7641,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z1201,(R (R Z5616 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2224,Z6810,Z2224,Z2224⟩,⟨Z3352,Z7829,Z3352,Z3352⟩,(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4968,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1250 57),Z5736,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2269,Z6850,Z2269,Z2269⟩,Z3443⟩,⟨⟨(R Z461 u12 12),Z5200,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 Z1509 62),Z6016,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),Z7001,(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,Z3708⟩,⟨⟨(R u7 Z723 7),Z5342,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1819 36),(R Z6332 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2800 126),(R Z7490 u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z1032,(R (R Z5505 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6714,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7713 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z5047,(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R Z1313 u58 58),(R (R Z5788 u63 63) u127 127),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2320 u46 46),Z6868,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3505⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5230,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u87 Z1590 87),(R Z6084 u104 104),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2646,Z7124,Z2646,Z2646⟩,Z3775⟩,⟨⟨(R u1 Z817 1),(R (R Z5381 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1835 36),(R Z6432 u104 104),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u87 Z2864 87),(R (R Z7534 u82 82) u104 104),(R u87 Z2864 87),(R u87 Z2864 87)⟩,(R (R Z4764 u12 12) u76 76)⟩,⟨⟨(R Z1098 u54 54),(R (R Z5550 u63 63) u127 127),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2121 121),Z6755,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7780,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5074,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1391 u92 92),(R (R Z5836 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,Z3564⟩,⟨⟨Z635,Z5268,Z635,Z635⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6176,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u50 Z2668 50),(R Z7212 u82 82),(R u50 Z2668 50),(R u50 Z2668 50)⟩,Z3826⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5417 u63 63) u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1905,Z6512,Z1905,Z1905⟩,⟨(R (R Z2929 u104 104) u128 128),Z7601,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5599,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2180,(R Z6794 u82 82),Z2180,Z2180⟩,⟨Z3319,Z7802,Z3319,Z3319⟩,(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨Z387,Z5153,Z387,Z387⟩,⟨Z1447,(R (R Z5871 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2481,Z6939,Z2481,Z2481⟩,Z3645⟩,⟨⟨Z689,(R (R Z5312 u63 63) u127 127),Z689,Z689⟩,⟨(R u50 Z1732 50),Z6248,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7274,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3866⟩,⟨⟨Z982,(R (R Z5463 u63 63) u127 127),Z982,Z982⟩,⟨Z1960,Z6616,Z1960,Z1960⟩,⟨(R u121 Z2956 121),Z7658,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R Z1207 u23 23),Z5628,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2236,Z6815,Z2236,Z2236⟩,⟨Z3372,(R Z7843 u104 104),Z3372,Z3372⟩,Z4921⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23281 ok23281)
