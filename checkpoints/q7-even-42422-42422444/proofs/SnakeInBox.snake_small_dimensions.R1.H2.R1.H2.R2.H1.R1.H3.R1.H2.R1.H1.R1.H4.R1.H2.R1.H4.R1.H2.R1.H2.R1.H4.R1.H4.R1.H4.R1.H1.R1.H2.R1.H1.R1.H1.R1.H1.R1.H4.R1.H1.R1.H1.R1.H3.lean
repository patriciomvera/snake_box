import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s16436 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035927976699134006) (lf 90117) (lf 90117)) (lf 129205167022243) (lf 15772475619) (lf 1106016)) (node (node (lf 1155085) (lf 112156897624140) (lf 1155085) (lf 1155085)) (lf 12550824099) (lf 811091) (lf 131950455947360)) (node (node (lf 1237015) (lf 6272559594774731063308) (lf 1237015) (lf 1237015)) (lf 55531042086981) (lf 3309873) (lf 864783492264230952)) (node (node (lf 11476983971) (lf 7674737355146901635140) (lf 11476983971) (lf 11476983971)) (lf 14027448523) (lf 3342703) (lf 131953878499386))) (node (node (node (lf 1204359) (lf 981890277923422272) (lf 1204359) (lf 1204359)) (lf 1062946280693907620) (lf 15504007335) (lf 105562176553024)) (node (node (lf 253963) (lf 8634112174264247173210) (lf 253963) (lf 253963)) (lf 11585104750433446281242) (lf 208915397509180) (lf 10469670940)) (node (node (lf 50031738707987) (lf 7305631306099873546252) (lf 50031738707987) (lf 50031738707987)) (lf 126457663250566) (lf 3408201) (lf 1080956277062533160)) (node (lf 94569275629700) (lf 101553310987325458780586000) (lf 3416479) (lf 819272))) (node (node (node (lf 9463472261) (lf 112156897542216) (lf 9463472261) (lf 9463472261)) (lf 1433767) (lf 129758144512170) (lf 6711476231)) (node (node (lf 2214731789) (lf 5682227753418909384712) (lf 2214731789) (lf 2214731789)) (lf 1532079) (lf 3244301) (lf 1053928081825792028)) (node (node (lf 10478020865789331144716) (lf 7674566191972782178324) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 120410282221763) (lf 3490133) (lf 128654404042796)) (node (lf 2751782949) (lf 1531287650685304900) (lf 92368037117992) (lf 15704342612))) (node (node (node (lf 1122313) (lf 131948912230472) (lf 1122313) (lf 1122313)) (lf 106114751766673) (lf 13503521126143398363182) (lf 9060515924)) (node (node (lf 14027202705) (lf 7305649318299359805448) (lf 14027202705) (lf 14027202705)) (lf 13356277955) (lf 3227941) (lf 105564391079976)) (node (node (lf 10625612834976808796176) (lf 7305793446681575456800) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 130305886871693) (lf 3514795) (lf 12214403126)) (node (lf 11879653541) (lf 990912328639266970) (lf 94567328907308) (lf 15435874404)))) (node (node (node (node (lf 155659) (lf 981886979388538938) (lf 155659) (lf 155659)) (lf 8633913991695749628042) (lf 15772442787) (lf 15435874315)) (node (node (lf 95118293082253) (lf 6443155540) (lf 95118293082253) (lf 95118293082253)) (lf 3691307031) (lf 1859763) (lf 1080990363466727526)) (node (node (lf 12282159251) (lf 7453151215494289850380) (lf 12282159251) (lf 12282159251)) (lf 112163408068740) (lf 3506491) (lf 864783494143279144)) (node (lf 15235113123) (lf 1695947) (lf 3457393) (lf 12885606464))) (node (node (node (lf 1335435) (lf 1053947873035092032) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 1974503) (lf 105562176782400)) (node (node (lf 81605370723245044590002182) (lf 882780302010253320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 102816283967642) (lf 3195139) (lf 126454307012636)) (node (node (lf 837755303000948874) (lf 7231889365801174908940) (lf 837755303000948874) (lf 837755303000948874)) (lf 44535120453641) (lf 3195211) (lf 1035920280117837864)) (node (lf 88859811084653856798556166) (lf 131955422773452) (lf 3539325) (lf 13690896460))) (node (node (node (lf 11074117765) (lf 5772050504) (lf 11074117765) (lf 11074117765)) (lf 62125695672361) (lf 16175177963) (lf 128652189450312)) (node (node (lf 3288604689) (lf 7231790284410349322248) (lf 3288604689) (lf 3288604689)) (lf 4362575921) (lf 3260687) (lf 918820092602056732)) (node (node (lf 990879889489084564) (lf 7305793441184017317910) (lf 990879889489084564) (lf 990879889489084564)) (lf 8634004080183119200394) (lf 3473751) (lf 864785692092792876)) (node (lf 2751782921) (lf 1540295949585891398) (lf 1035920282332479528) (lf 819286))) (node (node (node (lf 9740205152083120300038) (lf 6711672904) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 132504104607889) (lf 202317723713616) (lf 128652189450324)) (node (node (lf 1812127763) (lf 7305658325498614562824) (lf 1812127763) (lf 1812127763)) (lf 13624729795) (lf 3260711) (lf 11274993704)) (node (node (lf 12953329821) (lf 7305703376888051138596) (lf 12953329821) (lf 12953329821)) (lf 8117504253868195217548) (lf 3424613) (lf 12214599734)) (node (lf 1400875) (lf 121510666272924) (lf 1080958477897957420) (lf 131956831289446)))) (node (node (node (node (lf 548883) (lf 1053944574500208698) (lf 548883) (lf 548883)) (lf 24741897609229) (lf 13134604253569890156580) (lf 918834388602028086)) (node (node (lf 112711552835717) (lf 126450683084884) (lf 112711552835717) (lf 112711552835717)) (lf 12282290327) (lf 958549) (lf 756690505747988508)) (node (node (lf 1237129) (lf 6051225687487578062860) (lf 1237129) (lf 1237129)) (lf 13691822212) (lf 3547567) (lf 92364748685352)) (node (lf 10773096719422698307588) (lf 62128917192783) (lf 3424627) (lf 126456722931776))) (node (node (node (lf 1597603) (lf 1080969471202066496) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 16108011688) (lf 9060384840)) (node (node (lf 1695889) (lf 792723702625468452) (lf 1695889) (lf 1695889)) (lf 4362575917) (lf 3482023) (lf 7527091322972686172188)) (node (node (lf 1286173) (lf 6125012668180596998164) (lf 1286173) (lf 1286173)) (lf 1477224663142137864) (lf 3490125) (lf 11543314476)) (node (lf 127004935774371) (lf 131955422757008) (lf 85766739034123) (lf 126457528238156))) (node (node (node (lf 73735) (lf 126450682986568) (lf 73735) (lf 73735)) (lf 91882494582086001678942224) (lf 16175177901) (lf 112159514869836)) (node (node (lf 10805715085) (lf 7674521149379438624776) (lf 10805715085) (lf 10805715085)) (lf 1441187618913386528) (lf 3227927) (lf 981870486714236956)) (node (node (lf 2214846491) (lf 6051252716781923729434) (lf 2214846491) (lf 2214846491)) (lf 44535388921925) (lf 3440987) (lf 981879282807144492)) (node (lf 3288670217) (lf 14832853203) (lf 1080956277062172683) (lf 14630518874))) (node (node (node (lf 106507) (lf 126450683117640) (lf 106507) (lf 106507)) (lf 8855301943827497320592) (lf 16175177905) (lf 9328918614)) (node (node (lf 12013723795) (lf 7674638242969750470664) (lf 12013723795) (lf 12013723795)) (lf 15235375299) (lf 3195179) (lf 126455112319016)) (node (node (lf 1335331) (lf 7305703377987562766374) (lf 1335331) (lf 1335331)) (lf 8707854109071898083468) (lf 3359079) (lf 105565599039546)) (node (lf 58827831861283) (lf 23623114784) (lf 12483387450) (lf 100061330079798)))) (node (node (node (node (lf 1138821) (lf 1035930175722520634) (lf 1138821) (lf 1138821)) (lf 97318390292645) (lf 61029808136231) (lf 100064618643510)) (node (node (lf 7527046280383705464964) (lf 6711672918) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 20938407976) (lf 1007723) (lf 94568469331996)) (node (node (lf 87970997764232) (lf 7674539165976971395084) (lf 87970997764232) (lf 87970997764232)) (lf 98531217785703672605851654) (lf 3227975) (lf 918826688598081576)) (node (lf 94569275629730) (lf 62127843418129) (lf 3187075) (lf 688200))) (node (node (node (lf 1409359877) (lf 112155823800392) (lf 1409359877) (lf 1409359877)) (lf 11879702695) (lf 13355992209000575549482) (lf 6443040775)) (node (node (lf 1695919) (lf 909835984634986566) (lf 1695919) (lf 1695919)) (lf 1581243) (lf 3260681) (lf 85767544700956)) (node (node (lf 15944730714125) (lf 6051252713483388846100) (lf 15944730714125) (lf 15944730714125)) (lf 99740291179273090748661770) (lf 3375445) (lf 119858310889516)) (node (lf 8486322024707362447494) (lf 14698569923) (lf 774711504212951080) (lf 14630469716))) (node (node (node (lf 1122439) (lf 6443155528) (lf 1122439) (lf 1122439)) (lf 132503030849709) (lf 62129856929839) (lf 9060401236)) (node (node (lf 11879456905) (lf 7674566185375712411656) (lf 11879456905) (lf 11879456905)) (lf 4765294659) (lf 3178785) (lf 774711499716657192)) (node (node (lf 35736342749213) (lf 7674566195271317061658) (lf 35736342749213) (lf 35736342749213)) (lf 1495239061920104516) (lf 3408225) (lf 1053936877918814252)) (node (lf 97318121824393) (lf 14698569931) (lf 918828891312324652) (lf 819296))) (node (node (node (lf 1155211) (lf 1080990361923141704) (lf 1155211) (lf 1155211)) (lf 3959873587) (lf 974947) (lf 9060515936)) (node (node (lf 1220629) (lf 5682263784414951669772) (lf 1220629) (lf 1220629)) (lf 55531042021443) (lf 3522861) (lf 819747496929968168)) (node (node (lf 11208532131) (lf 7305703380186586021930) (lf 11208532131) (lf 11208532131)) (lf 7449747535) (lf 3162479) (lf 12483035194)) (node (lf 96218878664867) (lf 1859683) (lf 13691347020) (lf 1053942375476953142))))) (node (node (node (node (node (lf 155653) (lf 918836583665827898) (lf 155653) (lf 155653)) (lf 6862972516324592599178) (lf 15504007363) (lf 1106020)) (node (node (lf 42334217805837) (lf 1080976068271849548) (lf 42334217805837) (lf 42334217805837)) (lf 12550824083) (lf 679987) (lf 126452897726564)) (node (node (lf 47830836371475) (lf 6493920523659648335884) (lf 47830836371475) (lf 47830836371475)) (lf 55531042021381) (lf 3211577) (lf 7527136365566029725736)) (node (node (lf 12013854883) (lf 936857581526843462) (lf 12013854883) (lf 12013854883)) (lf 14027448519) (lf 3375473) (lf 12885491776))) (node (node (node (lf 1335431) (lf 105559559307328) (lf 1335431) (lf 1335431)) (lf 1062946280693907596) (lf 15503777959) (lf 105562176651328)) (node (node (lf 385055) (lf 126450683117664) (lf 385055) (lf 385055)) (lf 12550824107) (lf 1941725) (lf 10469687324)) (node (node (lf 102814874558611) (lf 7674566187574735667212) (lf 102814874558611) (lf 102814874558611)) (lf 1035941177349128326) (lf 3457353) (lf 92365419888680)) (node (lf 1368103) (lf 101553901283135817486237712) (lf 3441021) (lf 15435874376))) (node (node (node (lf 10000343173) (lf 1035940071326974024) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 129758144315562) (lf 9060515912)) (node (node (lf 2214731785) (lf 5903588682303826657288) (lf 2214731785) (lf 2214731785)) (lf 1499311) (lf 3162383) (lf 1080949679992668188)) (node (node (lf 121506572230797) (lf 7305793440084505690132) (lf 121506572230797) (lf 121506572230797)) (lf 129206375243971) (lf 3359063) (lf 131952938975276)) (node (lf 22542605918217) (lf 1531287650685304852) (lf 92368037134376) (lf 16107044948))) (node (node (node (lf 9740061023700435124228) (lf 119853479051336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132504104607917) (lf 13503516619794991923246) (lf 9328951380)) (node (node (lf 7674638256168252833928) (lf 7674584199774221926408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 13624713411) (lf 3162407) (lf 11274879016)) (node (node (lf 10625756950164884652048) (lf 7674728328156437577760) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 121510062301325) (lf 3539297) (lf 12214501430)) (node (lf 11342749833) (lf 14832853197) (lf 94567328940076) (lf 15704342628)))) (node (node (node (node (lf 286731) (lf 102261024423994) (lf 286731) (lf 286731)) (lf 1417261) (lf 1053968771877191842) (lf 15436177510)) (node (node (lf 112710479126669) (lf 6711590996) (lf 112710479126669) (lf 112710479126669)) (lf 12282388647) (lf 1728691) (lf 92369446043676)) (node (node (lf 100065692762246) (lf 7674512144379207122956) (lf 100065692762246) (lf 100065692762246)) (lf 112163408068740) (lf 3350935) (lf 8486367057400671240232)) (node (lf 8338730055520019054755) (lf 1695943) (lf 3482023) (lf 119859653066816))) (node (node (node (lf 1597579) (lf 1080969471201968192) (lf 1597579) (lf 1597579)) (lf 3288719403) (lf 16175128745) (lf 1035933476472012864)) (node (node (lf 1187979) (lf 666609718516678668) (lf 1187979) (lf 1187979)) (lf 4362575931) (lf 3318163) (lf 128653330300956)) (node (node (lf 981870491076804746) (lf 7305703363693911605260) (lf 981870491076804746) (lf 981870491076804746)) (lf 44535120437257) (lf 3244363) (lf 100067101294636)) (node (lf 88859811120682653817520134) (lf 114912791199888) (lf 3383707) (lf 13690912844))) (node (node (node (lf 11074183301) (lf 119852807913544) (lf 11074183301) (lf 11074183301)) (lf 62126769446957) (lf 15906726093) (lf 131950455947336)) (node (node (lf 5436088337) (lf 7305577260705321746440) (lf 5436088337) (lf 5436088337)) (lf 4362575905) (lf 3293455) (lf 8486421093999130017820)) (node (node (lf 990879889489084556) (lf 7674728322658879438870) (lf 990879889489084556) (lf 990879889489084556)) (lf 8634058124478226456714) (lf 3490135) (lf 864785692227010604)) (node (lf 3288670245) (lf 1794139) (lf 1035920282600914984) (lf 15435874390))) (node (node (node (lf 11342520453) (lf 126450683084872) (lf 11342520453) (lf 11342520453)) (lf 7084346957107568115856) (lf 202317723713584) (lf 131950455947348)) (node (node (lf 12013707411) (lf 7674593206973476683784) (lf 12013707411) (lf 12013707411)) (lf 14161600707) (lf 3309863) (lf 119858042454056)) (node (node (lf 106113677893777) (lf 7305793448880598712356) (lf 106113677893777) (lf 106113677893777)) (lf 8707800064226900869260) (lf 3457381) (lf 12214632502)) (node (lf 32438747504683) (lf 1794255) (lf 12214919222) (lf 131957099724906)))) (node (node (node (node (lf 548899) (lf 918836584202731578) (lf 548899) (lf 548899)) (lf 11068316686594672508964) (lf 1603345245796859940) (lf 100064618512438)) (node (node (lf 112711552966797) (lf 128649974775892) (lf 112711552966797) (lf 112711552966797)) (lf 100617260679318) (lf 7986798679) (lf 756690506016423964)) (node (node (lf 1319061) (lf 6125012663782550487052) (lf 1319061) (lf 1319061)) (lf 1630279) (lf 3227973) (lf 92365419773992)) (node (lf 95119098552483) (lf 53331750395977) (lf 3506547) (lf 128655746220096))) (node (node (node (lf 7158066364012550996100) (lf 105559827857472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7449468971) (lf 1925227) (lf 9328820296)) (node (node (lf 1433739) (lf 882795695173042212) (lf 1433739) (lf 1433739)) (lf 4362575901) (lf 3383707) (lf 837755297430192156)) (node (node (lf 18143888236565) (lf 7231817312605183361044) (lf 18143888236565) (lf 18143888236565)) (lf 1663051) (lf 3178833) (lf 112161729380396)) (node (lf 127005875314855) (lf 5839167571) (lf 85771235786780) (lf 128656551526476))) (node (node (node (lf 188423) (lf 128649974677576) (lf 188423) (lf 188423)) (lf 91882494649641645491191824) (lf 15906480301) (lf 112159514951756)) (node (node (lf 11879456909) (lf 5903651732698609958920) (lf 11879456909) (lf 11879456909)) (lf 12953460897) (lf 3277079) (lf 85768618557468)) (node (node (lf 2214846487) (lf 6125039693076896153626) (lf 2214846487) (lf 2214846487)) (lf 44535388921869) (lf 3490139) (lf 94564443029548)) (node (lf 97318121824421) (lf 14832853195) (lf 11543863340) (lf 14630551642))) (node (node (node (lf 221195) (lf 128649974808648) (lf 221195) (lf 221195)) (lf 8855301943827497287824) (lf 16174948529) (lf 9060515926)) (node (node (lf 14161207443) (lf 7305793433487435923464) (lf 14161207443) (lf 14161207443)) (lf 8338874188302428700867) (lf 3244331) (lf 131952670539816)) (node (node (lf 2617548835) (lf 7305793449980110340134) (lf 2617548835) (lf 2617548835)) (lf 1695823) (lf 3457383) (lf 12482838586)) (node (lf 90067113590792198824411146) (lf 193520556703776) (lf 589831) (lf 981884780365283382)))) (node (node (node (node (lf 1204357) (lf 918839882200711232) (lf 1204357) (lf 1204357)) (lf 97318390292621) (lf 13208400242012121219142) (lf 1035927978913873974)) (node (node (lf 253969) (lf 131948912345174) (lf 253969) (lf 253969)) (lf 20938489896) (lf 1007707) (lf 774704902646890524)) (node (node (lf 1269787) (lf 6051252709085342334988) (lf 1269787) (lf 1269787)) (lf 113263053914246) (lf 3260743) (lf 918826689671823400)) (node (lf 774711505958748292) (lf 62128917192777) (lf 3219847) (lf 704584))) (node (node (node (lf 2483101701) (lf 112155958018120) (lf 2483101701) (lf 2483101701)) (lf 1450159) (lf 13355992207350703931434) (lf 9060483144)) (node (node (lf 927837190414745734) (lf 936857581996605510) (lf 927837190414745734) (lf 927837190414745734)) (lf 1581239) (lf 3293449) (lf 85767678918684)) (node (node (lf 33537051025429) (lf 6125039689778361270292) (lf 33537051025429) (lf 33537051025429)) (lf 99740291233317385855918090) (lf 3391829) (lf 11543511084)) (node (lf 8486322024707295297670) (lf 14698569875) (lf 819747500218302504) (lf 786516))) (node (node (node (lf 1237127) (lf 6711590984) (lf 1237127) (lf 1237127)) (lf 132504104607919) (lf 62129856897071) (lf 9328836692)) (node (node (lf 14026940553) (lf 6125057697579801018376) (lf 14026940553) (lf 14026940553)) (lf 5033730115) (lf 3211553) (lf 774711500521963560)) (node (node (lf 53330676293663) (lf 7305649331493499338784) (lf 53330676293663) (lf 53330676293663)) (lf 12248998395249496195084) (lf 3440993) (lf 94564711563308)) (node (lf 11879653543) (lf 14698569883) (lf 94567060373548) (lf 15435874400))) (node (node (node (lf 1269899) (lf 1080992560946430024) (lf 1269899) (lf 1269899)) (lf 12550856883) (lf 974899) (lf 9328951392)) (node (node (lf 10537312403) (lf 5903624713299868942348) (lf 10537312403) (lf 10537312403)) (lf 46734412161093) (lf 3178801) (lf 819747497601056808)) (node (node (lf 11476967587) (lf 7305793455477668479024) (lf 11476967587) (lf 11476967587)) (lf 5302214727) (lf 3244399) (lf 12483067962)) (node (lf 129204361732267) (lf 6913040483) (lf 1106004) (lf 918834385179476022))))) (node (node (node (node (node (lf 286725) (lf 102260219117626) (lf 286725) (lf 286725)) (lf 8633859947400709554314) (lf 15504007331) (lf 1138788)) (node (node (lf 81000833945388945089052676) (lf 112156897706060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 837769598262853778) (lf 111830139851395718072385586) (lf 131950455947364)) (node (node (lf 10256632915856606773254) (lf 7231790286609372577804) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 97926681079912863791333380) (lf 3277113) (lf 864783493069537320)) (node (lf 15235080355) (lf 1712335) (lf 3408241) (lf 112163071557696))) (node (node (node (lf 1597575) (lf 105559827742784) (lf 1597575) (lf 1597575)) (lf 1062944631225090188) (lf 127008828350631) (lf 105562176667712)) (node (node (lf 647199) (lf 131948912345184) (lf 647199) (lf 647199)) (lf 12550824091) (lf 1933532) (lf 10469769244)) (node (node (lf 120407060603027) (lf 7305649320498383061004) (lf 120407060603027) (lf 120407060603027)) (lf 44535120453701) (lf 3490121) (lf 1080956277062549544)) (node (lf 56628540153895) (lf 132505178595533) (lf 3473789) (lf 15704342600))) (node (node (node (lf 11074084997) (lf 1053954470104891464) (lf 11074084997) (lf 11074084997)) (lf 62126769446959) (lf 1062978719843958954) (lf 6711476235)) (node (node (lf 3288473609) (lf 5682263782215928414216) (lf 3288473609) (lf 3288473609)) (lf 105565600006318) (lf 3211535) (lf 918820091528314908)) (node (node (lf 121506840682637) (lf 7674728321559367811092) (lf 121506840682637) (lf 121506840682637)) (lf 129207314784459) (lf 3408215) (lf 819749695013699628)) (node (lf 3288670247) (lf 12544308434414017740820) (lf 92368037216296) (lf 14630469718))) (node (node (node (lf 9740205138888510980100) (lf 1035947767908483144) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132503030833297) (lf 1974385) (lf 126452897726548)) (node (node (lf 1204243) (lf 6494001586253917896712) (lf 1204243) (lf 1204243)) (lf 14161584323) (lf 3211559) (lf 112161460944936)) (node (node (lf 10625756967207516225552) (lf 7674737335355692335136) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 121509793800333) (lf 3375461) (lf 12214517814)) (node (lf 11879653513) (lf 14832853149) (lf 1035922481624170540) (lf 16107044964)))) (node (node (node (node (lf 548875) (lf 102261292859450) (lf 548875) (lf 548875)) (lf 26941055131685) (lf 1603345245797105732) (lf 16107233392)) (node (node (lf 112711552868493) (lf 119853479051348) (lf 112711552868493) (lf 112711552868493)) (lf 12282388631) (lf 15168323762) (lf 7527028272577902870556)) (node (node (lf 1237141) (lf 666609718046916620) (lf 1237141) (lf 1237141)) (lf 13222035588) (lf 3408193) (lf 918826688061177896)) (node (lf 1351717) (lf 1712209) (lf 3506545) (lf 12885688384))) (node (node (node (lf 1335443) (lf 105559559405632) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 1892521) (lf 1080969472745799744)) (node (node (lf 1187975) (lf 666609718919331852) (lf 1187975) (lf 1187975)) (lf 4094124077) (lf 3350935) (lf 131951865233436)) (node (node (lf 981886983818403978) (lf 7674728317161321299980) (lf 981886983818403978) (lf 981886983818403978)) (lf 1477224663142154308) (lf 3375437) (lf 102266124582956)) (node (lf 88859811120685952419553286) (lf 1080978823360118928) (lf 774704907143184412) (lf 13690994764))) (node (node (node (lf 13221666949) (lf 6443139144) (lf 13221666949) (lf 13221666949)) (lf 62126769446953) (lf 15906726061) (lf 112159246417996)) (node (node (lf 5436219409) (lf 7231799291609604079624) (lf 5436219409) (lf 5436219409)) (lf 35738221944865) (lf 3326223) (lf 981870486714220572)) (node (node (lf 990878240020267148) (lf 7674737329858134196246) (lf 990878240020267148) (lf 990878240020267148)) (lf 8634058124478159274122) (lf 3359067) (lf 918828887084433452)) (node (lf 26940786647049) (lf 1558312547387064394) (lf 1053934681110429736) (lf 15704342614))) (node (node (node (lf 11342585993) (lf 128649974775880) (lf 11342585993) (lf 11342585993)) (lf 8855301943827497320616) (lf 202317723467824) (lf 119856096297046)) (node (node (lf 14161191059) (lf 7231916385199915925512) (lf 14161191059) (lf 14161191059)) (lf 15235342531) (lf 3326247) (lf 11275075624)) (node (node (lf 12953329809) (lf 7674728330355460833316) (lf 12953329809) (lf 12953329809)) (lf 8707854109071898132620) (lf 3506533) (lf 126456051843126)) (node (lf 32438613270563) (lf 1786062) (lf 12214951990) (lf 918834384642572342)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886979388637242) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11068316686594672508940) (lf 1892455) (lf 100064618528822)) (node (node (lf 6346382602072256233604) (lf 131948912345172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4362526761) (lf 7986798647) (lf 8486258964412544385052)) (node (node (lf 1220745) (lf 7231817308207136849932) (lf 1220745) (lf 1220745)) (lf 56630687899719) (lf 3162439) (lf 92365688209448)) (node (lf 95119098552453) (lf 62127843418185) (lf 3252619) (lf 131954281152576))) (node (node (node (lf 1089541) (lf 1035933474257403968) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 61030076604459) (lf 9060401224)) (node (node (lf 1695883) (lf 891820486613844036) (lf 1695883) (lf 1695883)) (lf 4094009373) (lf 3178761) (lf 864776895194464284)) (node (node (lf 18143888236557) (lf 7305604288900155785236) (lf 18143888236557) (lf 18143888236557)) (lf 58829979623499) (lf 3244369) (lf 11543412780)) (node (lf 6715398561535624495238) (lf 6107603027) (lf 85771235803164) (lf 131955086458956))) (node (node (node (lf 319495) (lf 131948912214088) (lf 319495) (lf 319495)) (lf 91882494649641645491159056) (lf 1080994218401956012) (lf 1035940073541779532)) (node (node (lf 14026940557) (lf 7231844327605877866504) (lf 14026940557) (lf 14026940557)) (lf 12953452704) (lf 3293463) (lf 8486484144393913319452)) (node (node (lf 2080595991) (lf 7231844337501482516506) (lf 2080595991) (lf 2080595991)) (lf 42336231399437) (lf 3318163) (lf 94564711465004)) (node (lf 92919941079177) (lf 14832853147) (lf 94567060275244) (lf 128657491050586))) (node (node (node (lf 352267) (lf 131948912345160) (lf 352267) (lf 352267)) (lf 8855301943827363070096) (lf 132506990543024) (lf 126452897726550)) (node (node (lf 12013756563) (lf 7674728314962298044424) (lf 12013756563) (lf 12013756563)) (lf 1613893) (lf 3309867) (lf 819747495990444072)) (node (node (lf 2885984291) (lf 7674728331454972461094) (lf 2885984291) (lf 2885984291)) (lf 5436465227) (lf 3359083) (lf 12482936890)) (node (lf 90068884478223274941366282) (lf 193520556703776) (lf 1105992) (lf 100062269603894)))) (node (node (node (node (lf 1335429) (lf 105558754000960) (lf 1335429) (lf 1335429)) (lf 130304007577771) (lf 13208400238163494748198) (lf 1080963975187660854)) (node (node (lf 385041) (lf 1053962166686482522) (lf 385041) (lf 385041)) (lf 1531963) (lf 1007675) (lf 105563585773596)) (node (node (lf 50031738724379) (lf 6125039685380314759180) (lf 50031738724379) (lf 50031738724379)) (lf 1035941177349128326) (lf 3293511) (lf 92365419872296)) (node (lf 92370051022980) (lf 62127843385361) (lf 3375485) (lf 14630469704))) (node (node (node (lf 4630585349) (lf 981896874993221704) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 129207851638955) (lf 6443040779)) (node (node (lf 1187857) (lf 936857582399258694) (lf 1187857) (lf 1187857)) (lf 1581231) (lf 3326217) (lf 85768350007324)) (node (node (lf 18143888187405) (lf 7231844334202947633172) (lf 18143888187405) (lf 18143888187405)) (lf 99740291233316286277107722) (lf 3424597) (lf 11543543852)) (node (lf 1384489) (lf 119860928987282) (lf 864783491727163403) (lf 819284))) (node (node (node (lf 1368199) (lf 126450683002952) (lf 1368199) (lf 1368199)) (lf 106114751766697) (lf 110620845065368920025317422) (lf 9060483156)) (node (node (lf 11879587985) (lf 6493992579054663139336) (lf 11879587985) (lf 11879587985)) (lf 5033746499) (lf 3244321) (lf 774711501595705384)) (node (node (lf 35736342732817) (lf 7305658338692754096160) (lf 35736342732817) (lf 35736342732817)) (lf 1495237412451287052) (lf 3473761) (lf 1080958476085788716)) (node (lf 11342766217) (lf 14698504347) (lf 94567328809004) (lf 15704342624))) (node (node (node (lf 1400971) (lf 112156629172300) (lf 1400971) (lf 1400971)) (lf 12282388643) (lf 1007715) (lf 126452897726560)) (node (node (lf 10537312389) (lf 6051198665889813790732) (lf 10537312389) (lf 10537312389)) (lf 55530505183301) (lf 3211569) (lf 819747497869492264)) (node (node (lf 12013838499) (lf 7674728336952530599984) (lf 12013838499) (lf 12013838499)) (lf 7449731147) (lf 3285391) (lf 126456320278586)) (node (lf 129204227498147) (lf 7181475939) (lf 1138772) (lf 918834386253217846))))) (node (node (node (node (node (lf 548869) (lf 102260353335354) (lf 548869) (lf 548869)) (lf 8633913991695816810634) (lf 15772442819) (lf 15436144742)) (node (node (lf 81000834017446539126980612) (lf 1080976068271964236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1499191) (lf 1859795) (lf 1053968765702455398)) (node (node (lf 10256777031044682629126) (lf 7305577262904345001996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 13691822274) (lf 3359035) (lf 864783493203755048)) (node (lf 12013887651) (lf 13893198023) (lf 3441009) (lf 12885590080))) (node (node (node (lf 1204363) (lf 1035933474257174592) (lf 1204363) (lf 1204363)) (lf 1062946280693858444) (lf 127008761233574) (lf 105562176749632)) (node (node (lf 647215) (lf 1080990361923141732) (lf 647215) (lf 647215)) (lf 12550758555) (lf 3187075) (lf 10469802012)) (node (node (lf 120409073885339) (lf 7231871351402665394188) (lf 120409073885339) (lf 120409073885339)) (lf 40136939708425) (lf 3162443) (lf 8634058103580927934504)) (node (lf 88858040197222780681601030) (lf 132505178579089) (lf 3506557) (lf 16107044936))) (node (node (node (lf 13221568645) (lf 1080976068271767624) (lf 13221568645) (lf 13221568645)) (lf 35737416605737) (lf 129207784521898) (lf 126452897726536)) (node (node (lf 5435957257) (lf 5903624711100845686792) (lf 5435957257) (lf 5435957257)) (lf 1581121) (lf 3244303) (lf 918820091662532636)) (node (node (lf 720662262378037388) (lf 7674755343157132083220) (lf 720662262378037388) (lf 720662262378037388)) (lf 8043708269824413548682) (lf 3424599) (lf 864785691287486508)) (node (lf 26940786663433) (lf 1531287650685190164) (lf 92368037249064) (lf 786518))) (node (node (node (lf 79791760605864921497911300) (lf 1053962166686400584) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132504104607913) (lf 62129856716849) (lf 128651921014868)) (node (node (lf 1543675923) (lf 7231871349203642138632) (lf 1543675923) (lf 1543675923)) (lf 15235326147) (lf 3227943) (lf 11274977320)) (node (node (lf 10805813393) (lf 6494001601647080685604) (lf 10805813393) (lf 10805813393)) (lf 8707854109071898132676) (lf 3391845) (lf 119858981978166)) (node (lf 792726454291169416) (lf 14832738461) (lf 1080958477629521964) (lf 128658296356966)))) (node (node (node (node (lf 286739) (lf 1035930175722291258) (lf 286739) (lf 286739)) (lf 33538393350187) (lf 1603345245797105700) (lf 100064618414134)) (node (node (lf 95118293049477) (lf 6711672916) (lf 95118293049477) (lf 95118293049477)) (lf 100617327796375) (lf 958565) (lf 756690504942682140)) (node (node (lf 1319063) (lf 7231799293808627335180) (lf 1319063) (lf 1319063)) (lf 112163408068740) (lf 3522881) (lf 92364614467624)) (node (lf 55528357437477) (lf 62127843434573) (lf 3359091) (lf 12885721152))) (node (node (node (lf 1597587) (lf 105559827841088) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 1974441) (lf 112159514787912)) (node (node (lf 1433745) (lf 765688910319009804) (lf 1433745) (lf 1433745)) (lf 4094124061) (lf 3416479) (lf 819740898920677404)) (node (node (lf 981886983751221386) (lf 6051225691885624573972) (lf 981886983751221386) (lf 981886983751221386)) (lf 1477220814650114056) (lf 3457357) (lf 105564659515436)) (node (lf 96218610196643) (lf 131955422773392) (lf 10470121500) (lf 13691027532))) (node (node (node (lf 13221798021) (lf 6711574600) (lf 13221798021) (lf 13221798021)) (lf 91880723694654925561987088) (lf 16175177933) (lf 112159514853452)) (node (node (lf 9731940489) (lf 7305586267904576503816) (lf 9731940489) (lf 9731940489)) (lf 4362477601) (lf 3162391) (lf 85768618541084)) (node (node (lf 990879889489035404) (lf 936831193247776790) (lf 990879889489035404) (lf 990879889489035404)) (lf 1679437) (lf 3391835) (lf 94563771940908)) (node (lf 2751766537) (lf 1558312547387064346) (lf 1080956278606266408) (lf 16107044950))) (node (node (node (lf 756683911430455428) (lf 131948912312392) (lf 756683911430455428) (lf 756683911430455428)) (lf 8855234388183685070992) (lf 16175177937) (lf 9060483158)) (node (node (lf 10403111059) (lf 7305703361494888349704) (lf 10403111059) (lf 10403111059)) (lf 14161633475) (lf 3162411) (lf 11275108392)) (node (node (lf 105563922071696) (lf 7674737337554715590692) (lf 105563922071696) (lf 105563922071696)) (lf 8707854107422429315212) (lf 3539301) (lf 131953610063926)) (node (lf 58827831877675) (lf 23623114832) (lf 12483354682) (lf 100061195862070)))) (node (node (node (node (lf 1106053) (lf 102261292957754) (lf 1106053) (lf 1106053)) (lf 11068316684945203691532) (lf 61029808365607) (lf 100064618610742)) (node (node (lf 7526974222789667537028) (lf 1080990361923141716) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 171528109342760) (lf 7986667575) (lf 8633832917002489233436)) (node (node (lf 1319049) (lf 7305604284502109274124) (lf 1319049) (lf 1319049)) (lf 98530627489893313900199942) (lf 3211591) (lf 1053934678895558696)) (node (lf 774711505958748292) (lf 62128917192781) (lf 3449251) (lf 13690830920))) (node (node (node (lf 872488965) (lf 8634112159970596012096) (lf 872488965) (lf 872488965)) (lf 11879702699) (lf 13355992209000575549514) (lf 9328836680)) (node (node (lf 1695879) (lf 936856482887630916) (lf 1695879) (lf 1695879)) (lf 12953542839) (lf 3227913) (lf 918820090991411228)) (node (node (lf 33537319477275) (lf 7674539170375017906196) (lf 33537319477275) (lf 33537319477275)) (lf 99739700883462732043010058) (lf 3342673) (lf 11543429164)) (node (lf 8486285992611741450374) (lf 6107619411) (lf 85771235885084) (lf 704596))) (node (node (node (lf 581639) (lf 119852807929928) (lf 581639) (lf 581639)) (lf 106114751783085) (lf 62129856929895) (lf 1080976069815566412)) (node (node (lf 10805715081) (lf 7305631303900850290696) (lf 10805715081) (lf 10805715081)) (lf 1597507) (lf 3522845) (lf 94569274638376)) (node (node (lf 1318945) (lf 7305631313796454940698) (lf 1318945) (lf 1318945)) (lf 44535388872717) (lf 3375457) (lf 1035922479140896812)) (node (lf 11342766245) (lf 121510733373595) (lf 94567328710700) (lf 131956025983066))) (node (node (node (lf 614411) (lf 1053968763756265544) (lf 614411) (lf 614411)) (lf 1466419) (lf 1007735) (lf 131950455947350)) (node (node (lf 14161240211) (lf 5534689831825006821388) (lf 14161240211) (lf 14161240211)) (lf 55530236715075) (lf 3457325) (lf 819747496795750440)) (node (node (lf 2886000675) (lf 7674737338654227218470) (lf 2886000675) (lf 2886000675)) (lf 5436465223) (lf 3457387) (lf 12482953274)) (node (lf 90068884532267569981440010) (lf 193520556703776) (lf 1138760) (lf 1035927976699035702)))) (node (node (node (node (lf 1597573) (lf 105558888218688) (lf 1597573) (lf 1597573)) (lf 792728653582860428) (lf 15504007367) (lf 102263641669690)) (node (node (lf 647185) (lf 1080983764853358682) (lf 647185) (lf 647185)) (lf 11585104750433446281258) (lf 1007677) (lf 10469572636)) (node (node (lf 50031738740763) (lf 7231844329804901122060) (lf 50031738740763) (lf 50031738740763)) (lf 126457193447558) (lf 3342663) (lf 92365688307752)) (node (lf 94569074278532) (lf 62128917192721) (lf 3391869) (lf 786504))) (node (node (node (lf 1409392645) (lf 112156629106760) (lf 1409392645) (lf 1409392645)) (lf 1433771) (lf 129758144512202) (lf 9328918600)) (node (node (lf 1140957193) (lf 5460866824533992112136) (lf 1140957193) (lf 1140957193)) (lf 1532087) (lf 3195149) (lf 85768618442780)) (node (node (lf 33537319477269) (lf 7305631310497920057364) (lf 33537319477269) (lf 33537319477269)) (lf 129206509478091) (lf 3473749) (lf 126455380754476)) (node (lf 26940786663461) (lf 46734814781461) (lf 92368037019688) (lf 15435874388))) (node (node (node (lf 1630343) (lf 128649974693960) (lf 1630343) (lf 1630343)) (lf 132503030833321) (lf 13503521126143666798638) (lf 9328918612)) (node (node (lf 14027071633) (lf 7231862342004387381256) (lf 14027071633) (lf 14027071633)) (lf 6644359235) (lf 3277089) (lf 100066832859176)) (node (node (lf 53330676293661) (lf 7305703374689027883040) (lf 53330676293661) (lf 53330676293661)) (lf 114912724082885) (lf 3490145) (lf 8634058105779951190060)) (node (lf 97318121808009) (lf 120410684874907) (lf 94567328825388) (lf 16107044960))) (node (node (node (lf 1663115) (lf 1080976068271833164) (lf 1663115) (lf 1663115)) (lf 12282388627) (lf 1007699) (lf 128652189450336)) (node (node (lf 85771907383428) (lf 6124985642184786214924) (lf 85771907383428) (lf 85771907383428)) (lf 55531042054213) (lf 3244337) (lf 8633895973994342301736)) (node (node (lf 15235063971) (lf 7674737344151785357360) (lf 15235063971) (lf 15235063971)) (lf 7449731143) (lf 3309935) (lf 128655343566906)) (node (lf 129205167038635) (lf 7181492323) (lf 1106006) (lf 8855355989767643299894))))))
set_option maxRecDepth 524288 in
private def p16436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88a172c2e705ca12322cbc06313e627f22cac9eb0976018a2c8c0df075502a602e80a88b1701544f444e380aa138a18ec05f063912ae1bd84aa894f015c253458182a6280a263c05f098d15fe02f8a348afb054c50f408786ee289a038c071010d019e028806680c70144031406580a2019221dc499087510e624c8438886f126421b43cd89360f32208c48f0821069e02a81a683eb01d40fa431980ae0c6219cc07706710c5e02b8316835701540d541a980aa06a20d6c05503590cde03b8336867701dc19d433d80ee0cf2042c07101090f1624883c4878f12441e343c389220f0a0fbc07503ed0a7e24e829e879f126c1e742a1893a0a821e0c4910781104e2478412881b123c206440f891e103a2bcc5970b21151e2cb85468ad3165c2b444e18b2a13822b0c5991439149e2cc85788a231664293450f8a22143a27cc51109f1135e28884d68abf15842af45538ac2154a2a5c5610a9515062b085408a63158429845258ac214922bbc58b0aed15ce2c585728a5f162c29745238b16148a2b5c58b0ad515d62d585748ae316ac2b8450b8a16160229bc50b0a6d15562aa857e8a0b15f428244df8afa137a00ac59b002912862d484a08b27169c25044a98b4a1282242c59309090056254801493cf01544f349fd81d2014c4fe454f80ba153a2d0c49b0b4126fe03e89be938301f44e0499d80be2672523c0db1341291606f89ac868f01fc1a3409980f202620dac05d03690d2603f8348837701740dd41b780ba06da0dcc05d0371082603e8208840701f4101420580fa0812103c07d040d263e03e898e8217016c085409780f2025a04ac0790129263603d898c825701ec095412980f604a218fc05f063d0c8602f83208637017c18d49b385d226ca521c0db135129062038032947f112c25244f78b1613da191c05f0645286e0e38a1a947b0a240074a3b805e006c186406f80b201ba4d5c045135528e60bc819a946f0e2c2134a3581c20e0c05d49ff81c213461c280ba898f079403744c388e610c2054c0510152014426184c70b32165425a84d113fe018a519c467074528c628a84b48957014403b84ab144901a6028806889c7138c05449e78462279a517c0e1145914a62cd8528945b01f411b80ba869701fc1a54a2b84ca02ea505c0511455041e0548a0b020d28ae0328007062d0d3603f834c9453017411c80ba810f00dc0434a2586ea014416e8a24944f0144512c3290631288e29983a29443035411344cd899a02a250fc051020d287626180a893d327a40d44a1b818a003a4fac47304e513ae02881c30076018a082c4b709fd003e02881050aaa13ac0d3800f000a27d2082c0510976135408244e389c606b24fcc015015227e425444f58aaa13d250cc0b9075d144e2ca8512942f067450ac17b0445147e285851e832f05ec0cb44c5898a02a2509c0d304d5130625b84c08b430edc1e741f380ea07ca2a7c239036914ee2d0854e8997132c05445078b4214ea259c4b30a0d13be2cc84ee89cf165427344b78b2a12da506c4fb04a913f62d5850689e313c427e8250897f166c25f499193c609422c7c485094226442c749ef890a27bc2b24a09936e103a2d1c5a3094128162cd84f089c7282427344ad80aa28320a6c04100860532255c51f015212b426644a789c613ac25384ab096a14745024a11898e02a2502ca0500cd283e0548319098e14662ca8518941b05dc0d444c980a61322082c063000604124d4c0451351281e50380a889fb166c27e438180fe0e0405d44c9899202a2505c4d11413165426344c98992134c0824a078996094c280c4ab0a0128160038318899f16642674a0380a600ec06189e180c602a44f084b4940305a416a49ff837a06d4143810493e327c427149fd82aa04124fdc59909c514562cc851493f3166c26249f789b2058a096c07b025927d6082806313e7133c4f8c599096927be2d5858e834301f40d049b180fe26c24f6c053020927ae25584ea93d313ac05484ab0995068611f82068333066400e81a093cf05dc0d349e5849e278e05484fb13c3166426149dd80ba09040bc81b48b1311ac258c4b10b1104be03d812e830b060c0c2848c93870f9c4e145438a8612ce259859d8b3a12824ebc9dd07dd167e249831507910fce25083f313ae167a4efc3f113bb1564257c4af0b3e12824edc3f109220ecc2ad853d078527661f7853b13af16842ac49d587c612922c8c5910909274e1d384748a7b165c29e454d8b5615324e8c0dd04d5273e1e784850aa2165c2c849cd8792272e29c89c98b56150a4e3c9c50919096e134825b01752716016802f0815270e0b5808b0295270611f8202937f08f410243b188960f8c1a2836687530ea405883b0937b12441d983c082fb05f40bd82a8934f0ba44d349bb89c6166427d44d38afa134a18ec31d083e12324dcc48f082626de25085690b2e168a4dac17d02fe12324d9c05f070e0c6a4d8c389069926be22984a4935b0e141d749ab80b203640ef806e935301640f1806e934f01fc1c38346933f01fc171899e934b0e0c4d1c05f05c20c724d0c383075d267e1af8381068d26761c1831a9337114c4ccc3e70949265e24d8335132b0f344c9c4a10a9a26462d5859c931f060410145678b42159a4c6c0f70255262e125846c9313126c1db83cc930f0e4c4c2c3150659) (ReplayFast.packedGroup 6 0x16ee20b805f00ba016c02c8325119e23a414482bb0b7519a602f866906520cac4a1466980be016446583251191199e02d80590cd6187434282ff051223322e7c42d0852173a32fc39b0c39196e01280170619173e2df839b0b9d188616c8a568c3f0f94252460f93960f022ddc61305fe186220bc0b707da02b420b83af075611bc4ea458f85fe25ca20bc0b707da017c02e805b004a005c30785bb05760afc14982770912109c32d865f085e0c3420b86350c62188430f86470c8612441d9849d0556124c1fd858e882f199c20b867d0cca193434146678cde1964339864d8bae29aa20bc05f062a22f445d89831302105c2a583b30cd6198422b82fd0cce0ec4326454b8926152c2cf465f8bea197c2e285c30b821724331c3b30b3e0fbc4e485568cbf016400b8023038207240ce88e28cb7197c2fa460f80be017402c8025002e183c4bb88eb0cb617d2307c05f00b601640128017051223444a6894f03921064186894b064e16fc21686468b77016401280170c1e185430986630cd20c5430d842d0b76186418681c905fe23d2334c6130c1e017c01280170c320c3417f89808cc7183c32fc05f00ba0164012801712ee23ac32dc327061a25d2329c4b90a360ca45054651845a162a253c4a70351193e243848b031518fe0b98637846a06a2319c9e90a6917e617183468bef0f6c09745ed830a06d22f4c2f1091917961ee89a68a1314242a983ce8bc701740db80290175178624d8279023a273a2efc2ff0bbb0ff420645d985fa10322ebc2ff14dd0efe24083bf082116e62c2846c8b6b115c1ff84368b5b020c55884308b0f15a42c34083810617c2187c18f0825020e1878083093a177c338865b055a124403c807b0b5a277c1da81570cda0f940a545ad892201e403d89df0b26055c2a0814701f20f0a041c30f0b6a0c3c2f685b30b5a2ab403c802b0032177c32d86370b72194404182fb0612175a2dcc3e30b71175e4878289124d16de1fd848f0b1d0c3e18780b507da01e403d83e515710c3e18785b3816a0fb22d6c0b3005206d421681ba861f17b424e85b70b7216cc2f085ad0bba176418782af09220e5c4eb45b38b7202d40558079005600641d583090bae16cc32f864f0c66020c1c9892d05fa198a2ebc5b9055a12742fb45b9816a02ac03f807900560064186836906de11bc1d745b78bda125c13c849d00f200ac00c807d09460f8c18485f90c7e17842db865f0ca60bec0418491076619ec49481ef0cfd0c3e05a80b30056006401485dd0bb217a421784290bc60c3c0da85b90bca0c8c2eb8301034a0c544b945f987c617b424e85f90b5a17742ec82af09220ecc2c9854115660f022fcc3e30946125c13c849d00fe01e403e82ad0bf22afc24384450bee16cc334808303de22bc55a45f7892229c42fb4abf855a127455f8ac1091e198a560c5930abe0fbc1c98632957f009c01484910766163c1fc8285091917e61f185f88bef0ecc1e085f905f617da55ec301081919ee03f807d088a19ec1fc8301090b121455dc54107810db61f3836c957305a40a54ab78802111a552c44915492ad613c84b295670c042f14ab180f201f41318aa889af24e409a88fc8283128426b8140955f0ed41e14037806e018a556c02702152aae25484b108d12aa62288222954f12a42b5840c8b1316242544577831e29ea21cc5770871103e1fe840e8967127415684b2954b01fc03e8442923304f4099891894d329a42d14aa394e20f0238fc567095e11f42074719847a06040db41d3847205e40e981b68e1f1c7c38c82fd0e1d11e623c8481079112ce0f784b2830f061c0c4848c954301d411584ca953f05e40eb81b6953b0a9c0944a9b81ba02ea54cc23b05a60b1252aca91017601ec154435386a60d44482431794aa0c5a54bc44708960d1a54ac0df01a2242a549c23b05892a4603e823f01752a3e225844081d3039c07488f8820f014c0834a8d809e00ca545c0b901622a260db801d00dd2a1e2338254950b03bc0854a8387160c82188c38706212a06153823f058909d615389c084db09d4057826c94ff0f9c049814e94fb15ac53dc3fb081d29e61d983c294ef1124252431185d20c8a183c307003e0c4253ac4a914e712c42364a718a82164a537c5070ace103424083c094db07fc1544a6b8ab20fba534c53d0785099e13382d4945709645154a6784c60b52532c1ff0881298e13184748017015428e851913d6284400581a894c301e406880ba93870f9c4e180bb00f2052a52fc3e307c128c618c8a3100cd29761c583db07d9296e06f84d094b3100421f4a57807a0c9c18c8a5594620192520c0d9008e2952278c20d02ea13c24f3c40914810bb6205848c85d70bb4175848c8af307244f343cd8af215441e64a5583ca01ba4f8c17309d627c40d349f581c227d20a2c1450949294e225844494a300640374a4f8892110a526c05b0175292e2288224949308ec4ff4a35889e266226dc44f094912fe28584ec82c7013c184408582c6021425f84da944f0b9418644b389660a7a511c449088927f614489fc943f00c40ce4a1d88de1292501c2e1063527de2b089f693e7158451149e9896e019a2d5c2d9063116a605c82c48b4f143c25042978a0a0a5a278c22b09e207d22a5c54b090916962a683cc8b37033c0374599853a0b1c16242e7889a)) (q (ReplayFast.packedGroup 6 0xd661ac87e306b21e3c24884990f421ebc39e839312ad0d66183849106b21e142ee86890f4a1f5447987b307ca11522eec5dd05fe1264248899705621ccc39b49978b4615a42ef45dd893212444e585a30ad21e5c18085dc8f0b1e143c94455872612944eb845508de22da3c2c78305fe1e24399c3b310890d663c283590d1223cc3414359932e0d6417f87330d05265e1da84911396265c3cb47858f0a1e4a4e5c2b10e6127262a685648cdb123c33649bf860202144c9c6590825263e18088448f0b1e0c1ac87848cff126433f458d8b1a0fba4c5c24b04921c122c4c24b0b11260e4c9892c92c715341e7496185f60e4c4ec80848aa3154429e80848b1b157c2c645838ae2160a4abc2b113ad0d261c48348929f03e40a4494385f626f2133c16904cd0d661da833505f60e4c1e083590a5e14fa496c3b5079d24a61258a74924f0ecc32d492180f600a41024917872e0e6c3cb46658cca16821a5c38906951cce39982b10f09243e24d84990fa923ce3a082b10f25236637082b10dad235e05883ec91ab0a04141803291a70e6c4c548d186de03541d748cb81720fb2464c6651311022e04580ba8d07126c34148c78b0e262a462c3c90a8e1542461c405091923063c882b10e7d0816154823f040922ee1c983ee915f114453148458d32177234ec2ff0bbe1a6655d856c8ce719cc34c82b10d391a2618082ff10891a1e180865a8d0b0bfc1e04683876a196a340c30114dd19fe1588592878f0f1c2b6467d803a153a32dc4911545022e045865a8cf7096c16a45e985de17a233cc42910e119de180867587fa12645534673856a0acc39740978092025a1e3c541078d19c653883c68cdf0c044de466d89320ff4504466b855e1a7a334c77305561e0a333c5690bb9199629d8a6a8cc31de4155878c8cbf007c0ce465d84ba089a32dc167029519662a0856c8caf1aa415987908ca7037c1d7464b87f62a9a323c39b07e5190e027830c8c6f057c4ef45578a9a155a31ac3a508e9169e2d382d088370c5420d463185fe26f2316c6ad05661e52315c15f07e518a63c782b30d4d189e0c0823d041118963bd82af0d4d030624e84990efd00fe060803e8c47031c329461d839228f230dc0cd150d18661168a1a8957031c255461784762a6a0cbc04f032d17fe1ba85fe898f03642634071817e01c22edc4210bb5166e020859a8c2b08f44c746138832129a308c38b1405183e1cb83ee8c1b11b40ab84d584860b52184c02d00360672073c3090355026e54b844080730a240e480e7007213544f680a3013616562ca81ac89ab00e40e484d509a627ac25c81ad013a018a303c48b0525129e18484a68c0705cc0e081a68097012c07f460186020bfc38645f781ee17da0cbc1e10432065a2ffc2db06a20cda2fdc181137d0f7e07b83df025d17d606180628bdf112c2038343087d179e3458699031e1a9a2edc48703b606142eac239036d173e20c86368b930f9c0a74085876a0f0201fc03f010911ee0b9847a8b8f0f2c1f645c587ba04aa27ac1f309ea2a822e1c287150117061de848c810b04f404245bf91aa236419288d68b770c944684107818a071c1168561020e12d400180628b1f05dc2c544ad846212b22a5c1c313e1141622884a488f706fc328441792c20ca44b143c5878a255c09c8920878b04f409989168537120c23d83c884ef0d1421f4025804a231c45f81351189009601288c30272234a012c13d0266230200bc5f5082e0a6c216842f04ee0f1400b839b0cba19bc33c83c30cf9005e0128017061a017c02e805b0cd61a14344867705fe0c544a4828912e50f1632f861685370f1414d85f5082e017c02e8059004a005c13b86170c2618541cd861d0852186c30c830d062a0bfc2dd88f284ef17d420b805d00b60a4c30085fb0bfe09dc13d839b09220ecc2f7860d093a10a4301860707f6152a14dc5f50536105c02f805d004a005c1e282950c4e188c1cd862d0c4a10a4315830d0c520c540d2858e878b17d420b85c50b82173c2e385c30b920f0e17f83b30c1e167a184c013000a28c214dc29b01f2105c18483c5016e141421485cf0c9619ac342867707260bfc1d98657078614fc2b5830f0bce114c25283e307d9141614d80f90b7e190c34186730a0a19822dfc29b022603e418485db0c62192c31a8647085e299c1d983c30b7e175429f818f14f9176e14d811301f2105c18483c5004a005c186805f00b2008c30886650cb219ac18a842f14ce17040cd85db031e25ac19588e08c23105c1c982ff078e14fc29c856b1392184432ac3fb081918ee1d9859e8c2319d432a83b30b3e105c1c680b70bbe1a1c2f5c3b107d90f1631d865d0cf21a0417f84290cde19f41d9859f13960f12184c417053603e402f805d061218ec32e867905fe19bc1d983c50a7e14e42b589c9081a167c1fc84270cf90c261cd85f485370a6c20b8025002e0c2418686688a0b0ecc2cf89cb14f10c2614d805b00b218ec31881190c6a055c4ed429b858e105c184829b0bea105c02f805d06520cac32d8972853700e406381c900c612e4282829a8b7707244b943098bea16ec02d8059004a005c184830d11990c262dd8611016e0aec1f6805d00b2009400b85eb0512239c4ea83088c23105c02e805b00b2196c2dd88cd11ce0a2415d861707260e6c308844f0ccd) (ReplayFast.packedGroup 6 0x8ec06c845f11f201cc271858b051205cc47b88fd149a077c10c895688bf036411d83db1202016403d80bb15020a1c271807708670e2448443db80ea163a18bc05508660c5c1bd807500e60b1c1438901150223e202dc04f02a6054447b88f9070a016c03d80ef07da2a141ed828d136a1dc218bc31709be18740b088f7026210cc03a8073120223e40778a9c886715842c584b5000a17d21bdc1ad09c627ec0008ac8837f06fc0e388fd117e0d7e06b8a431215035e0e2835d117e08d420c89a901ae044447d88f7059e0a2430d89bb03590d760668235038e0b7e194861285af0dec1bb8909121601fc268420f8c3223da009c37705be15ec29385190a660c6451982d700260b641a7820f12090b7e117846706ee1182107c38900fe08bc23383770bf20d241ee843311f2058c0a8815511fa23ec47b820f11fe10640df845d097e06a2107c05b08ce033412082910176035c45f81d106be13c411e8900801b00341178467019a0ddc02b84cd13e6142c22f82dd05b20b7c009800d019a0ddc02b88ab115a0d74296852f0aea12a421d820f140e0aac27a494783aa28e22fdc90306bf08bc06681bd0652184c47f846706ee075c47e803b00ce12d425d85270a020944105820d120217ec219845e8617046c1858111117d0c2e1938329120a242c1c2810b07da006c01780f306160d7c52f477185ca00ca1abc0bb070a11d2158c2ad05621dc21aac0c302c10d461a8894706aa242a1a8c35706a22422319c0c70c662942569c17903392a1e0e4806894a30d445434a4b808e01ba4a8c2b30c5524e62458347050a12322f8c0f50251174e2f882ad0ba5097e49c825f125d24e603c807d1495097e00c802904be06722d3c2ab0b4d24d603f807d156d24be03c807d1551135e26b892e9237246c4a881391271087e03c801900fa00a40ce821e923b04e448e43c5878a24d2059c0b301060b124bfc0ab14a109ee13d897e850b00c4017828495a3109c4d9843e8983166c08c4071898201c2567c33f087d2b36558808295971f1c3e7839b0f351cee37687d9031e1cea50fc04f143e0c324f7c9ef08192b2625a806293c703344f14ac7889a2b162008440939b109c4e6828b0919273612085ec85df0bbc1ec834c84270ab41094785830a090414581b48827073c0e88785082525561c48a588ebb1b6c126875c8297128c0a54105957e073408240998946088a020c0410131087610e826c8cff0ed41fe8301081a0cd433f493f937a0ecc4e6493d8802188a489c13d0266244a49dc2410369184e1bf8612923f0e0c1904915922a04e4099891e922b245409e8954926b24d44834931926223fa499c933026a24f249ac93f026a24d2498c931026a24ea395c76b031e1caa324c4350c912afe01d8abe958700ec0324187830e080a2fcc3890bf12b060c389c0820b04141274abf839a018a55dc0f302152ae613c82a093c708bc4f1861a956b00c4017828505c9279603a822b041a2792559c2950f1908f60c0823d03692ab606c823904e5002e0058319001a004c2c5443788d217fc21b4aa388a20882550c34514bd2a5e121846c950f0dd41d14a7d87120d1a2c3c39505fa11a42c3840c840b123c1024a33819a28ca2bcc2890af1134606d805909a1081e03e823d017506261038203031210fa53cc0db020d097e12f819e94e3141c2904a65880228f22d0c11d0b41298e282808a94af12241494a3d889a299230dc22f0c35186614486188c471124220436b891e277a1b4c36b09460da22bec32b007a019218bc4e90972018c00281a88023188c19484d30afa004400183168e3f123c38f425784c2095c05d4a318562092c1684a1b893a0abc2574a0b857a02ea4f8c15f07e127a62208615084d276608482928133033c04c49d5822e053a4e7c16b05a9084e0f782128e5b0aac396497f80f601f415442e380fe0b8a4abc0b912ad25f611d826a92af02c413542e385c600ca104c23f0411122e177834686cf122c244895686830d041b348f191e225f4193897e932f09f4246436d81e6123213ec27d04fe00ca083c385075503b602a81068127024c1b640eb81d603b42464963852a1baa4a4c2ff0ce923364a588cd065225224abc2f311a910de1fe84368837115c20d494f92c61672493c5730a91248617f830e921f0c0417f883c8a9b153449644f5845613d2479c15702360f9c4a7473386021cca33fc5a50ac9022e33f808b0fb119fe045867f0fb91cce17f883e8cff0ae4045873b01161eec3c6848f09320ac4254856b0bbe1e7a1b0c301124d0d6608d8148824f14942b6408b85720d644cc82bf0116113c09387d70fd61f943ca87a70e86123c33f85410f860bfc0424127921e0d843c7873d024e199e24887bc86c3199c1b087330e690d86247890f024f092c15884af14ea16141cd846b0ec21e9422b82950f4610b4371408b93320f9c09383eb0116122c52f807f06c20b040a5889d802e059c05d47858b0e11b2399c7410e721cc41da869d0e791a2624d8499113919361cd864c8ccf1e0c3c9878b0f1e1e1c21cc2ff076a2112102c4a907fa10e2045c3e707d6248410282a9004608fc04545dd87120fb22a8c03107790d6615c835888ab1544496435988aa0d643de445586b21f041ac84550f0e1ea417e8499091e177433385a28bbb0ac439a44558f32))) (q (q (ReplayFast.packedGroup 6 0x1cc271800b050e0c2a101c10901e603c40178203043b0c744834203804e042404e88ff121a06fc481852f03e7072445f41098212004c0ecc385121504261b9809d11fe03bc47c80650212054447d838b070a045c4868907121622fc20c83df064104261c480ef11f201cc0328373013a23fc02a890d14221464484838b120e106416e831902120c2a0d9c37906fe242c4ce8906813b042404e40a783b617ea04ec0f301e200b40dd809d120e028e212848c813b00b448681b5013a077445f8385121613442fd409d805a06d404e81dd117d02760138021017602f4016890d06fe015c0da81bd01de23e40398065013a278401d81d711f9027601380210176054447d8a95153617ea032c90d096e118c114802d046608bc480890300ca134404e81db036d027652c81b30892113410e82b704050196117890308c608a401684d1096e08cc480843d045e240c032890708c6029c051809d04520394016828704fe0a4424688f7077603dc47c81d9082a06cc0f988bf019203a448541f38c4227b448284d3133e065c25c890b11fa0ca456141d9836e074c0de81d911fa22fc01d859680cb01944848387018f00bc18d4065896e118c016833300ca2434119822f1202240c4e0844d0bb610fa032c065117e0e2c01380c7121901960178065133a242a032c0a309e6118c14888f7050e03944f684d3097209fc48684b708c6006c0168233120207fc032819f03e513ce2318229005a108c0dd44b788c608a4016890d045e240c25b84d183b606d225bc463121a08cc48082bf0c4d118e26888fe863f00c418f421986f20dfc1be890b120e242403f857e80cb004c2be890505ca0194194890708460c7a0fac8ff120e05cc2e784e909a6139c1bf823500aa045c47d80c91216004c088852711ee284414485c482e308e40ed826f06ee0e240338909144a14742aa8171120208cc21a846282e30e244848a250a3e12f4194801304322b0c47e40678026105427a88bf0652133447f823903b6074c38c85e3036e09bc47e8901071205c4105803b121a2424119843503ea13cc25b81cf00cd13d608b81e511f625fc0ea8909071228a427a44ab8956131e0e588fc895726a40578a9f038a23fa064c405120e045c47d838501b6149c1d78a4308e623f448181cb022e23ec239890301922434117837f148623f423280db00ae016425588ff040e240403a820d132112ae2398903121a08bc52188fd01b6045c47d82cf02e603242e784e709fe166412a4405880a0b8417484ab003e131c48182e9121201dc4858375097e045c47d80c91506149c211890d11fe119c02a8561059e071450644ab871629e41f68a47089e0f8c1b740c7845208bc063440587160c6a063c52f1205004e06380cb00250c860e484a6818b03240628013802623ea177c321120d0a5e21181b683e700ec47e41b1836223ea0efc21904dd06c60ab81018202046204dca031209008e2c58561000a2b2200ac181120201d40bc88fd036223dc0ef824102e21054486837f0046026c484801512162a5407088fb120607342c0409b816206040c184050062230c1ec809b05dd008e47e88f702e200a4011801d01760e141c4890b12120054081c06f117d005616e8057007628942558517020600520efc18103e624020d5c377035623fc120841503be077454441df882a06ac47f811711f6032c0a9805701b2240c16789e5120201b438c41ab899a05cc08b88fb0196054c0d584e9052e077c268c23512190b5e0de81c1039625fc47f89030482036418b806f003a06dc20a80e909a2242a074c5db05161234520890505b2090416b80d9022e23ec4bf805903aa0c9448483190a36134c0748aad04d60e2451545d589d2139c2698a110b8b00244f6459988ca119c1d7890a86db0a4408580f106d907ce119890c820b08ac10681050b3207ca2cac42315160c8a297c05901b202ea27dc0e1121602f405889050afa12d428885c70bfd018648181d102ae018407180bd0bea2afc01a800511fa016c32888ff02f2075c0ce409f8a5e044445f809f014e0dcc27d828f850e280c48f831b120a1054175803d051e23fc0e48594846308b41188903145e2402297c52f1215163e4d989088af72a54297c379121913ee48384d986fe24321a9c5c511f1094e1728a8c83ab015c1ba8077019607541928905008e290448184bf0a4e158426c84fb02ca0e6c167825504a607140e5820b11fe251c47e41d58196015c1ba807706a6240c25f81d50a4e2842296c46712190d4e1a9852782a6044447b435394820d4c48280cb05ba015c1ba80770a4e0c6428b85190a5214d4508833914a211644864527871a0ccc520836906a603640f28415135201bc38688fd003a07042ea88fe83ab0dd416e8519063207540a9815111ee23e4542829109eb23fc266c4191219075625f837505ba146418c84150196015c03b8561098a136427d8529099a23f44d48165015e02c416781d507da23fc1e581c5066e0e5c12a44cd80ae01dc1ba82cf0396278c48644bf845e24320b2c2cf02c9033648181cd019a08bc2fd84670e320944106890083ab05e40ea81b688bf031c03343df8652004e08b88be801b0ca40438a25001a004c484431783b219f403740e9850e0b4c15b88fb07be054c07489ec83bf0f6c480807d062e22fc16382cf1206) (ReplayFast.packedGroup 6 0xe1410380bb1202243421a89ad12020314232846f09e2110c47e81d70b99001e0098243001222fc015890700ce105448685fb045e119c00681d1018a002445f8053006a001c01d808711fa14740bc85010336082c128400d801222fc25a85150019019e01589070026090c54f88fd001222fc0e6803b00a612ec28080cd1219011e11580468057108c54140139206019c00988ff0472108c0534013801222fc0e4890300ce017c05b8013121201fc11d80ba8027004c47e80a91202240c01580b70192019c02f8333047602ec2e5841f088e243421a85cc816f240c1c5806681530324054890b1206019c02f8009117e28b405b8197070e11944828909007a0cac31940138152242c481802b00250326054890b120600ac0de81e103b623f447f8013802612d44fd863f1219004e00488bf002613aa054c90308e62684033c0a908e6019c1d740a980ce241c015890b01522424064890100fa28a447f8009117e289428f84bd0652004c54340c983d202a44848907001222fc485832900ce032447f85db1452111c324890c819300ac00488bf144a14744f581c9095902de11b81de8153019c03f8a2911fe242c064890680cf241c01580b906e6019c05489f504e6242c2328433001222fc1948013144a146429a8a51074624141a78306815302dc47f80a9121603264868009117e08d40e48009117e004c16f40b7921a02dc1318009117e02a40b8890a816f00ac03380b9001222fc1378473121602dc0cc88fd0076014c25a8515144a10ca05bc009016e22fa061c00903e502de0e7819911f902a605c80b7016a27fa033c0b9016e02d400488bf037a07840ed88fd11fe00ec486863f13f612d402989ff1215014e194845e8057014c47f802b099a241a015c38b005501661c6832b06a218cc16d845f08ae12d428883388057105411d805f017600ac1914053882a076c02984c31215014e20a81db0e32240448682390bc6014c4838009117e176c19480670712288c4848435001222fc0e988fd03b6073c38b40538472029a023c20d04a1002608b88fb022223dc02981530192242c0098047037a07940ee81e3120623fc47e84bf059e0a2430184e909ce27ac26984df09fe27b402c825500120e442654047921a030c4818405120e0324485804711fe06fc05440c3822e23ec064890b0026044447b815300a603644868379135601bc47e801f0186241c2ca88ff051208d42ea860281870324485811111ee0c4c02382d703e901660628164808f077408b88fb03aa2424189811111ee035c28c80e51206011c48280e9082a2a2c25580c2808f0164005804714960b8c0588179098e030a074c377064a16aa072c377148203644d58317120a23f4143832505b20b5c0d5831881af044447b81dd022e23ec0ea890900fe090406b89030a5e036418b8a8b082a03a206bc4dd022e23ec08888f702a60ddc02b8013001608bc1678a1102c201cc09883528187241c08b88fb01ca23fc06b841911fa18fc27384ff0185039608b88fb03aa242403f8467045e01641bb8057002607740728501022223dc0a982cf0996174433d85bc81cb045c07240a9920e23fc05488fd02e624341ae85cf117e139c08b84ff01cb23ec061c2cf0c3502a606b890c814f076c18f8296813b240454e88f880cb083c45f40558472015448381b7082a243410c86210026030c48588fb05a627d202ac239052d00be2268226804304bc47c400b80aa241c26c800b0026031448581031205002e02a8907001623dc05388ff013a23e40328021004e00bc0a988fb022e22fc48680a914b6242c1ef81c90c2502a605780b907da0af4092816e805f002c47b80a711fe0a24486800b11ee019407284c900aa241c05388ff0832027447c802f00ea01dc304890112120e241ee834d087a109a053c241014e22fc04e88f901ee00bc00d8021004e00b40ee81b5036e10844cb40a7921a02a404e88f901ee03d402a8907005a123421080a7036d04261c483dd07d902a60ec809d11f20154483800b11ee014c03280e5005e0084013802d1216296c1c288fb0176054c06d88bf07da0f2c1ee890900ee0b7426280a90a5200f401d8337120a23f41a78162813b24340d988ff001623dc0aa807300aa241c032841906fe080c1148903013a042445f42298476080e0ec800b11ee06cc47f8289040508761c283ec83670154483802d0482076410e81b5050e13640d9421d843a240c12081d9001623dc0aa807300aa241c0298065121a07741bf81d7117e158447e84b5157d0876016821d03b6153a10ec073001623dc0aa80650482076402a89070206242c1bb80e5050e13220ecc021004e02f400981d90175080e02a890706fe06ce00588f700e6055407280650991042611d823f1206240406281c707b5040e0108027149103be01e80130c660e8c484834f0bc9031e14488fe80ab0e2c063400b921a002c02a823b120501560058055048223fa02ac00b015e006c02a81bd038e040a04ec0c5083211ec1af88fc80ab00bc0d98055018a027400580ef11f201cc07980f100ca00bc26589eb017208fc48081770b9e087204ec0ef11f2054408788fa801700bc084800b0636241a005c90d0406009c0108109017602f404e88ff01de23e4032841906fe08a447d8151001508a605e8117152a0f7c30988be8017)) (q (ReplayFast.packedGroup 6 0x1c3d987c1015a0bec03a865a815b0bec3ee847f0782141c2ac88ba800f1f043f187a505fe001c05280c10153123c053c4a90cb615ac240840c814b266c04540078fc61aac3e687dd000e1e4c3d289f10ab2141c31887c08127125c18a83fb034a1072034ca730ab9001e00382b90181001e00387b30fba028c3f583970f9a0fbc2ac850701261f02003c00707c601a43ee80a30fd61f0424887a5013b12bc1cd8a6a800f1f5400386ab07ce01a43f1848f0b2615042a98169013a1f02003c2b90efe1f54157811d000e1f02051c7e308521f9c05184930f99028e3f387a50f820bfc3e68315127d01a64d7806881431244534409f823a253a04ec3b5155e0f3c07c835881372a5c16a409392861e92043c2b30b4501d61d987cc80e7196420640698e820ab415a877f01161aaa033c3eb0175019652c8447089a1852031c48f0922213a030c2010315017e12081ba80bb0fec55e405b8aa614ec2c98559027e0fc202cc491093a169a02ac44b1331014e0cc819d08a2285201ec4910ce100d601a803d0e350146175831a808f1e843cb83010f3100f6387803505f61c5201dc04d144d00d6300870e805f0dc41f1834d06d100ae2d1847d0819008e22684a48043112c13b4015868a293a009c3631439004622681ff0449003e2298226801b01fc1c480ba8017115c2344009889a07fc22240078936001624889828007114c0494001802623dc00481010002001c06e84bf1205000600380010af6004c47b80090361000600380ad0156002445f800b000223fc00181bd000a0a2c0e881cf120623f40bc802b00aa2412002c1bd002623dc00380bd015e002445f81b50372277447e81cd1206038406e8423121623ec48380150021000e00988f70006008c00180530976140425a8515002623dc0aa88f9000223fc00280351206001c54a800d0516003c483802111fa00ec4808181054e09d401786268077001c05e852d008d00860038a95015e02b40558009117e002c0bc802b120a03a420a81b70bf62432007c01311ee055447c8a8314ba028a006c0070006014c25a84ef002623dc0aa88f9000223fc0028035120602f40578009117e002c0078901001a23f40eb89dc801f2a740b58a80801b05d40824003800223fc002801311ee001c05e8009117e01444f080030076132447e828700410016005807500ee01cc480890911f2060415382750c4e04bc22683d70949000600988f70186001447e8173000212d44fd8289034d0016061801311ee001c05e8009117e014445588ad007a240c00682c7000212d425c84bb001e137c28088fb049e054c1aa8561056a01cc0a040018186001c05e8009117e018c02980010009003e4fd84cf002623dc0038009117e002c0b5857913fa0272006c03d1206030c00988f7000e002445f800f000a054c47d8a9500a612f429b8059001a241a02cc007002623dc0a988fb152a055447c80c3015a02ac00488bf0016297402c805b120a14b4077405b809e0b844da803280b3001c00988f702a623ec54a8009117e0cac308890480a7001c00988f702a623ec54a80bd001222fc2be8069120a0f7c3088906800b00f448180c3002623dc00380bd0162002445f80510ac228444f080ed096a139c002806903520c5420a82ee801f004c47b8007017a002445f807500e6028448088f90b86003a01ec01311ee001c05e8009117e037447d81530c3900d600988f7000e037447d815301c2242c05e80b1001222fc028856113c212d401e8069120a0ca45018906804305e400380af004100ae0bc82528043075c0da40138016042c009829111fd004e0098907099a0084481822d001222fc0e38013120e002c085809f050e001c05e8621094e06b41bd8905065227ec0508a95096a018447d40218026241c005810b013e0a1c00380bd001222fc070890b06520a4447f81c900d212d44fd84cd01cd004e00380b1001222fc0878a030026038c27d858e8027002c0858007017a02c40568009117e0a3c4ce891f0462100c1b688fe800f00ac483838b0056241c00488bf000e23fc00988f700be2a444808053096a27ec2bc40138042242c01a802b120e004c00388ff045a002445f81c70016042c1438053096a27ec0d381ad000a105418889a31212241402c890c80a70084485802b120e002445f8013000e23fc0e3809b007a0cac22f40218056241c0108415123d008e0a988fa8043014c484890d0056241c1c1805f00462a444808435000e23fc0bb8035002608b400488bf038e002c25684e509da2814294850b03ee117414e8465075a0d3c19d83cb023e0082011c053121201dc0118013000e23fc11680c500a6242403b8009117e014401a802b120e071c20a89a5120a00f44f04023806a004c00388ff045a002445f81c7018a014401140538056241c174899c806b00ac483890d06fa163a015c00b0056029401a809f021500ae005802b050e014c08588f680a700ac00380c68057001c47f802b1216133400488bf0026071c11681ad09da142c02980c5121a129c19389050a9623f402d88fb148a11942304053800e23fc2668013045a002445f81c7018a002c01a810b050e0dea01ac013000e23fc00480648057004c00388ff001222fc006c35d1219001e120805d0026002445f800712160e0448481d1000e242c02e80130666) (ReplayFast.packedGroup 6 0x48442a884710560aac2d1853d0cde2182090c0f70ee6018c05b8137095e156409088390c1e2132090c77301ee018c05b81370b4614f425785590276048441d413b8cde183c42c41378556207440d80a11045048605b85a30a7a047e337879681ef1dcc03180b710ea210441282ab037103a61f982cf14e902861808a6f00471564307400580c6008c00280a1146a0aec214877301ee212c42786b90fde21440eb80e881ef1dcc011800501420aec03187a108521e7451a80f7076a1a7c07487a281ef28d421786af0dea10a43fb805b0fe21d142d089c90aed02863cc80a10ee61e743c1869f0f3e047407b40e987f612542f040a1804628d40024077874e09a423a405b802e2ac4131844f14ce05b431a8a0a800b1e6403b802300c6016c3b982bb0f3a032c00280a107ce28fc04fc2bb0ec209e40744005876a02dc434809f14d200144ef88f30d7d03a639884b30145032e1568730814304f41da80a104f2032c22580e9016e1aec24b81970b6e0ccc52c86a8819704f406540a181421aba065c279016e027c34d84b30d81016e011806300b61e744cd866b00c602dc1da809f0d3d028605b818080b7202c40483b5101a266c35980b7100e016c002836b0266028202dc05b155e276c29c81370a99016e09d805b125901de3cc802300c61dcc0b1879d0f4e1e8404287830e6202dc257850d095213dc1da824b032e24a403b833306ea0e3416880050196047c090868305ea0be41818369010208540f581ed0be627e20b1c79d010a018c0b183b5016e027a0b1c99b0d3d03360b1840e810b0aac0e182af13361ad2011c797010a03340118063030e212c402885305761fbc0eb8335016e06cc0df4187810a0334011806303b60aec0c381df060202dc3f9842910ca071c1d9885683bf0c0433f81df05761fe20efc3b5016e071c214887683b702dc431880d10e60ed419a867903660aec3fa41b387fe06ca011c449154a06b40ec8023115e0fa41c281cc819b03343cb416382c615ba0ecc23f0312055456040cd819a1e620ebc3b7109106fe2148850836709e424a83cc819b021403187a1019a061c0df830110ce06cc41041bf860202dc1da867f10520aac32d4187901219fc40840cd860203340d681e9030e075c2b2856d037e13f42a0882105560a7c24183c083af0c0432a87a2835b293c0d6862283ab09e415d87ec819b005c2248401019a24f44aa89a7068e2a44215842713d2007c1328ad3144211d20e3c3fb04f2071a0e9c0f914d102160428796839b005c5058257139d02163ce81cd010a19fc42a8335109a0e5c4648848810b021405141cd810a21cc431833510ea21a41cb88c910b506ce1558674810b1e5c042848702aa06cc251843e836702140aa81b3004627040a8c02d0aa105160aa843e810b02142518145080229644d38150828b1e5c3cc87a10602051443286550ada15044de8856828b1e840a283010d05051604287a100c6073421884a30cd2097416a89bf031a0fa40a2865c838f12544f741879012074c407408580c6061c19989a707120d1c1788151010a20f44018839076a008c3a682ad032d05462468427085a1e12042c79900c602dc042880910c6219448786550ad2008c0e38750810b0ccc0ea815106020ed404285a50a7105461c4834705e2018c43a80230eaa054441282bb12710756406880f0602074e32a81bf8ada15040424187830e1e5c0d9cab7004602dc0d98ab700c606fc3cc81cd860202dc042853f0a7a15ac32a880f0eae071e15685a283870ab41558746837f018c406875510ea0ab405b81b98b26157c307886882a321c415680b712520e5c25785850942143c1cc838f076a191432080bd146200140c0815113ed06de155817283672024431884b10ca1d4448782ad02e506c61808172830f08fc252844d030d06ae0d582a7154106ae2258345088506a61f189ae834f005c4f340b783521e0c0d382bf03561d8424c849f052a001c3cd86e3085a1e643d187a1016e066c3cb41ad880e29f20d5c49b0f3906a615c81a7893a1dca0cdc3e3147d03ee09180fa832f126c4ca412d854e04b20c8c305032229ea0c9c32712e9062e1ff841a83030abc04f417b855e03a20bcc32712c9015e235845708b2015a0bbc1c511b905d6200842682e7123c3254171823a19920b5c26102da0b5209ec2ad055e1a6a09cc13d09ad04d60b58139026a25020b5c0010266248a0b2c0470f7a0bec3d7413d923604f4099891082c713e4109412f828e022c0974161891a05561ec83890915015e16c805706fe283a0a9c3bb077200ca0a0c3fb0a7e15ac291857308220cbc0e1841c827f20ac361815f10dd04c6226840903fa1102094c1ff05cd049e36e86db05fe1b6207dc0fb028d049607083ae820b0c041e38abc820726f4538832c82030fec2ec40f7925a155c4f840ef81020dba076c39b12a103a608e83b50a122ae205fc193032a00ca01bc0bf006d039e2f889c7025103963ec86a702be1e3a06ec2af0eed0366078810a80cb100403240a580aa029206bc263154503362248a588193124424240c787c60d0204cc199033a05ec04c40c5848206e2061c053044d02f6122845b08d5028e05187c0815b049c4c340a38f4a028c05687ea816f0fec3378659157902b63ee864d0fc501a603483f680eb0f9453140078f4a)))) (q (q (q (ReplayFast.packedGroup 6 0x196c2b583be808301044ea419383ee064a0cbc0b9032d08662478a08842f0d0c529421587361ffa01cc94512ea252c01c88f4834f069c44a4213911e0bec442420f85fa0bfc43e420d864e25ba103c32b065225ea0fbc289119a07dc2dd88ce8403064c0e2820111de23c419288ec83ab07543fe4203809a0c320e8c2bd02c5064e0c98202839307440e781c912cd081647088e3064a237a101c8eb11ce0c9447442018392064e0c9832b065225ca0c9c19312ed07f6476832511dd07de1958327129907ce1cd81f2819b063c06641f58ae214e20f9c58d08d907c6247894883df0bfc4c9863083db1244254856b05fe1034240865a83d70e5417d8103862a040a0f4c7b703cb1e6418a87be83c70e4c3da41e18dc2063c39741df8736002a0edc39b1109071e0e3867280ef113c03b40478572011a0ecc4990145036614680d88057123c01541d78936275a0c5c4930315075617f87fa83a70bfc17e8812826f0b0409b41cd8e6a0ab43ba41c7811606ca0e1c79505561e020c0c1810f1d06fe4988913123a254a0dcc68b056a1b5a0dbc77b055a1cf20d9c2b10e5a1cba04bc097044103460688222834f0bec4434197816209c20c8c0d50445025e04b822283130e9c1d280ba830f02c40b740eb938a03aa0c0c2ab0ef5054e155849d13bd03de0c4844281df0aac3ba40498442012411140cb84fe2762041c66b0ee50126024819c80eb123c5534063889207640d6405791960b12028c0af02dd011e15d80b302b500fe1428050800b001415c87990f06001401f8063014a020c07b403f81de018c05b805701061e842d185690a7a011c214803e808f011c32a405781de001402b861f089201d202bc0ef085e1e840028063016e054c4e585a30852032c02b4153820a1e5c3ce867f0145005e00b8152817f005c05f4067802e019a006c0170019058e00b835682bb005c524415b802e282a0acc01706cd053e00b827c827f005c33d413d802e235209dc017152104de00b8a548267005c30b4127802e28aa090c01714c1047e00b8a5a8237005c12d40bb802e02ea019c017006504260ff81ac820b28f40ff8489149e042415440ef8f321e0c077808300c603de34f879f016e18da077c7a7000a02943d0879701421e7a041c2b30d3d001e0d38a3c800b0014003808307d60aec069cacd010b005c505816d0cf5020e3cc800501a60f8c18387a10ee6020c042800700c610a40778121000a1dcc04180850f42034c1f1811e81df005c1f184a3010a0fac05b8aa507a20f541e980f7149e10fc5608a9107f228ac23a838d0b220354077881f0c561aea077c11b10361ad418089150209034e3d087730106001c002806301a610bc3cf812708521e6c1d9844f010a04cc4148701104e0ff442282f503521d1c0f7818f0aee15942b7857509f210ec10b833301dd04ce05b85930abe27c434f412780c61dcc04180850f42034c08f8121907619dc42f411f876602dc32d83010f2d034e3d0877301060214003800507d6018c05b8449154a0054214842f01ee034c40f883b0d761c44180815f1372072c2d340d3810a018c05b80d3002e02145158475071a1e0c08dc3b3016e254432d83010d6d03de42c883f0e6621ac32a856d0a8219ba041c799000e00141f2850507d603dc08d82bb0105046e00b81690cf503de00380050ee6018c3d08a3507ca14140e180b70b4614f408f879a81a7015c2d180cb8ad214f401f8577006a195202bc0b70e9a0d843a74015802e113c552801500ae027c0fd8a2b13a6019a04fc44f068a005411f8188813705b4533408585560abc35a4057802e02e40588066807f210c337885c800f1e64002809b000e00fc1f189af0ee604f403180b70b4614f404f83eb00ae0bd402cc9bd0f35015e225834507c623441d8403f802e00fc002809b000e1dcc03180b70b3a13f415e82bb02d20fac4e1811b15721d8201fc09b000a0f8c4d780cb0ee5001e04d877300c602dc0428007007e21bc09f89de807f1e0c003809b0ee602141a7800500c602dc07b84af0b2615142c28541007e034c125892900b20e341cf815f02b61aec2d889bd05ea0ec436084b300ae0a6a069c063000a026c1a78773010a001c07b803f024202dc34d815f12a20164233824d0db210b43ab81b705f20c0c069403f816e128427c84af0a1a18e431e87530d7a092c494858906f2216451883b302ba056453483a1007e14cc10a82330ac1048643486bf0eaa057c125805881ef026c0d48004800f1e9c3c1879b00c61dcc04d8085000a0ecc05b8a690cb60bd407c80b7094213e4257850d13361cc4125892914620e340ab83b10b92020410a81ef000d034e17a8063016e12a42b5859d0aea12bc2c2834f07962aac2c4846b071a09341d881270eb210b410284370eae07c429584e10a26064204dc79901ee1dcc0028063016e0fac04d8121107620fc0ea83b301a61adc157836b0b3a29a409984fd0541034e00b862f016e0f940b481cd14160b543a680d3055a074c0a7412186021a042a2813710c20ecc337898f0a7e21ec2b58abd0caa0fe423c812110f104de34085590a8a0c04050813b10b214fc1d9856b131e2af432a886d07f211e44358121862610b421389cd02aa019204dc06310ea2104434839707de15642ae8a1b09621afc0b4809a81ef1dcc03180b701ee) (ReplayFast.packedGroup 6 0x199c3ec82330fca1a2404e4071885e01c400a80bf114a226c43a8887034e22544de853f0a4610b44c388a6817f00dc05f81ab00e200543e480150fb210b400a800503b60ea433382bf1506060404e849d117a0c5440c40bf802a1f9403883070752005433382bb000a076c2168a83017e2264419888b0da6220407682fb116d02fe0ed80bf1146223c1078102817f199c3f08315117a027405bc2bf030101c6038899b006d01c600a82bb006e199c21680b71136225443a88a70c5a01c40d4889e816f005400287c9002a1f641cd87e1016e028c15f819b0cc61b3c40b8171111900de00280ef017e00dc15d801503321f943e4878f0e7a1ef421482c3048e2a0c3f08493062a04c44ab847108e609ac50988d7127e0bd40638164826325a40e781c111de25c42cd8719125608444bc40ef806e005437740c7818e0ec401740bf857600543ec814f002a199c04e8015093a0afc3bd40378576005421780370fc901c624d85430c7500de00a842d0fb21f8400287c9006e00f6002839b0cc500de3ad882f049607ca015c139038206fa00ac037005610a400a87bb007a1e7c17f87c70fb618c418a8493028100f6394872307861c4a00ac005017e0aec015803d08a210a401b82ff057e03bc3e587890eee127415581f10362028c3d5899b002a1f14038845481df10a41d986310786141c3c8877d0ab2127415586870f6227c44cd86a8817f0aec0158429007a123c3db8799057e1efc3c38775014e1ea44cd86a102be054a015c03d017e0aec07787bb0f8e1e7c17f8631017a14fc29e80a30ad600ac532866081df04c407781770f9e1e9c31880bd0a0e15643ca80a3089a093c14589f102c2266c3564177816a0012077c48f0f321f0c077809d093a0afc3ba4131806e04c4379864d000904c601b86e6823b01cc32d40e38ab209ca05ac2ff0bae0e6c2908413066102b604680e2813f161430683f6802b00541a28a59086100f601b82bb023a00f421482c3029e066433680a308920afc05a809f060e02b40e988b2807b00dc0a7800504da06642478131031e00f40d188b1013a07b43e1403d800a09b42478177007a20c44c588b1013904c60c581b302621c7c2c288d30e4207bc39241b38e0a07bc38341a3849a091c3a1418f8f3e1f1c0f787ba83171c4c38e81ef0e4505de3a4874703de1d2a098c1310db1047615d80370e7607840c5842902ee00140f9864d0239062e01b80050316063c37486e707861bc20c5c7350e7e0f0c39b41778e86063c37941738dd6063c39c4131891e1b6c01ec2ff0079032e06581c902ee236a065c1cb0382073c47240bf806e10c2056c9b904320fec12d40a785fa02b408040378576029c01b827b0ba6097c0d98668814f00dc05385fc817b0ecc34e4037857600da053c22f014d01ae24e809c806f10bc01b40598456103201bc03700b208bc0774059806e01ac05e8059045e1eec3cc839b091e075c04e849d03520afc40a405980b200da05ec037045e01ac01b842d0f7601641a781bd091e0a1c3df82990f0e1e6439a87b70a060bdc18a839b016e092c29481d7014629d419e87b9068a2a0c45c40b78426077a02cc22f0f8500de01b806b016e10b407780bd0caa15b42a08059137a1f1a02cc6550ada15043268058817b07743d140b78c5a02940e14037806e10b405b40a7891e01cc05340b7891e01cc2d1853d095215ac0b9840d0f461204342403780d60d3c0de8287085a09f410587c3016e2134416889107f619542b2856d0ace15c42928585017a22245418493062a26140c5832f083a0e7444980370346152c2f78131019602fc0198091124902de24780b70736027423e840d0ada157c1f740b7816e05cc428427d8f861eec3df87870f321cd432a839b118d00f601e847d08fe1a64208407388fa11fc05b80730d0908ae23f827d0ad901ae0a5806a8427160c0c5406b80d600140d9c1b3085a03bc0ee83c30c9a1f1a077c2bf01dd077632687da83670afc0e1406b87520c1c002842d1506084c11581dd00d5053e15f81b280db25ac4b68329040901ae035806d0222181c52b82930586053c05d838905e5084e247864b03da225c04e889083a7127410981d284fb1504342414b800a084c13e407d80f601f403c814b044906760148019033909f617f87a884ef062411b425d8efa0aac3c840ef81de1e1a10bc0fd006506ae12e8a00827b00c432f413788962b3a008c44b03fe0044048808d042e01e409e8137067e110a010c0150356008213ac345001206ae24381aa80c30a040304145890e0512139c2cb07ed074e0e9880284df1a84157877484c31ba439b85770f9501862048060842f101c10b425b8f620c043df421385fa0012107c20f0425095e14285e880830454020411d84961d7206ec0dd0d4501c63e2811d0d4500de038803682ab1004547815484ab0f8c26d4155880212340aa8ab6816b235c1f6826b016a058a129c3d3149d09461ec8a58849f10045684245936a0bb211cc1ed000908de2248474846b11341188a58846711342ee8a5884630f4c252408587d60212103c0e107550586226840102c229620fec8f1040e07f2117c2ff000908b61c983f483b70e540ed422b915222dc19488b480032454499800084530b942e041798b7e105c19581788443061c32941f78216046201ec4a9007a)) (q (ReplayFast.packedGroup 6 0x10bc1d48015037a05b408b8113021e0c1c01c80ef00be00a40168031030a019c1de4039802a064c01c805102ed00be3d8800502d2035c3d7802f0c9a0f0c441402f84de21fc0358812804b0ae415d8a990b5a0af408f823708610066137808305f609bc4de80dc802700640de8015018a24ec01680310306230c1de80030076012414a800500261e543c380b50f1d004e0de8015003224ec0628005030608f40aa81bd003200541f5893b0052056c0b680030076028c00980250f8602f43f2402589aa07ca00cc019010200ec00a8025057206f41f5803f02ea10c200cc03b01460064015c7c30f9e0ecc002869d0fc90066002803b0032020415c80c10146000c06b8013013a073405e81b6803302040de808d00320b4c10f802e8033020403e8093005e01ec00c802700f216bc07f802a812702040de819d005d01f60de8081005e067403e408d804a0202042c005122e078a040c0050076012414a87950f0e1e3c05a800280b7024c0fa86308077012414a803b00a71e3c21480050f22067c3c4403b802a0ae4566803a80930124068405185f60752024c01500921dbc214818a809300540018763016a1daa01dc085004900be0b5819a804b00940018015005e00143b1876f0c9a1daa017c01508521d943b1876d0ec20f0c3b54025801e126c0de8025085200bc00287c90f961edc17f843907f612541da83c10192028c29f82790ad61ddc0248260805f10a40028497076e00bc01d87e1034a0c540c0859f127e0ccc2a482fb0ae61ebc20e844f07f20ffc21f80a28077125c34282ff0a7e24fc2b583151242182c39f8a6702da05c2017c7bd0f7e024c493859e804b000c0de8015000a10c401287c30f7a0e6c1f781f30ab209240e585670e6a103c07280a2804b000c0028013001e0edc0de8431004a1f94342869d0a7e028c2b5892104661d0a012c015073619344b083ef0f5e15642838aaf01f20ae43bd817b0d4e05a404040138f9e1f2405a87b6801f1f4c00780150ecd003e007878b0026258a007c1a7001e00ec023802f08e2009421787c5000a05cc15c80b9071203dc028856d0a8218c43dc402f805e0b5201dc02f034e02c401d4051881e22843af85770e4d00ee055813e805f069c2178025001e066415d80c5022e0b4c06586ea804b10a40d3400f834e037c02d81a704be003a009c42f034d003e0d380df133611440028429001e02e405883a507120e2c0c38163085e063c5278137025a086c24483690076292c01286d10d9a0f0c36a400f933610bc017800f024e11440578129047e004c111400f824e062405d80ad011a003c0228052805f049c22880510242062413b8227027a190c01740df81be08740d3818f021208dc00a8a92831f069c214842f031e001206fc1a7013711441318ab101be026c0b1405985fe11f402c41a78fae00143dc864d0005068e1cd800483370af4033418f831e028c0cd82950f121e3c3c8819f87861e1a0cdc6e90dce02f4377418f802a062a0c6c6f90dee1bf405e86fe83171d943b5876307861db209cc06d032604e20c0c989076e124c18a88c482ff29b4141800682fb1f943e487bd03d61eba0a0c7c30f9e05043da41778dee10b4400417184c611440e8406d80da0814195820c82c304ac0be414f815e286204cc227008a0262097c01b025d052624786ee825302ec11d847482031a341c9869081bf11440578259020e11d2043c70b02be1a52040c3e70292172454284c080cb053c1a4401181be041a001c00302c2004405180650fb610b415d80e480cb1e7c0b887d880231f643e387bb017a1e7a001c0030fb6019421686ec80172b1453281fb0589000e00187df085e054a001c7d9091e000c3bc849d0cc226dc3cf865505fe1eea001c79f0f1a05843ec80810f5a004405180030bbe1eea001c01103b2028c24781610aca159c2b485750b0a16d40058333071a000c0434011891e05840088275031a1f4453d849b0ad2266c043c0870d4902061fd839505fa04042c3856d0ace115c2988585014611b422681ff0486110c094833301020d6a0b0c79f0fb205843ed81718f8e0f0c3dd4161885a1f6439d818e82a71bb4032c01515661da2006c00d00ca28da0a7c255136105063188659020104e639586de826b0f94282413187260852081c2c90b7101de03b83a502b503be0d7805e802f193c00b40ed89120a8c31140d7891e199a024c44903fe098c06b804902fe28f2072c44d158e08f412740d1802a1d82063c1e10f1d00265368489001100fe01f831a816f02bc162407191ae041a012c025018e0ca41e24037805a006c0cf4015806e0054302403781a201c401b801505761f643e487a108521f943de839b0766266c18387af07520bec45b80b70cb5034601b8071002a00143e4899b0f7a1f84249831502ca24fa000c001078a0c94063c13512b204d448c8936817f0484113409781a2025a038c071006e005405f82bb08521e843e480c705862a0c1f580ed024e1bbc07287e1062a257c0e581c512b62a7c4ae40ed806e0b0c22881330176037c23a40c7802a0aec05f87c90f7a1e8421487d90c5200dc16180e508a20fb4058816304860fc42ad85630a8e143c31d82d1106902fe0388037002a0aec31487d90fca10c43d08667017e031c0ec809c818f113452c840104a226cc4e640bf802a) (ReplayFast.packedGroup 6 0x8bc039807514de040a005c0090026005401e842d00820ecc377822f108a01cc32d80a300162362020c0130dcd00f654180350006035c01e87bf002222f407482c9059601a201ec03500060ecc01e87e1045e01cc53780e30cb500f601e8002800b08bc0024035801200d43c38789076600042188041000f002441a822f00e602a4422825d1182195c003883680830024002822f0f1d00d60048013085a1b82010c0090f0e1eec0af87b70566004c37387bb0056068c1fb855b0a8e10b406b802108ee11fc0f283c8805700043e1402380be079a006c00d006900260018043085e00243db87cf00821f22004c0030012010c2178085085a00ac01187a9000a1ec2011c003007e00ac021842d00461f0c00287e8804700241d48003007e00ac021842d15060c1c01189810a0e26f40f44043802600ac00486e50dd21b9c37789bd0a7e15ac021842900ba1bc2021c6e700060104379402b8012052c0b240098056000c0d1800902d20b5412180a500aa028c4cd849901ae29d40e68041036d00ae021800900aa028c133802a808700240b482d5048602944cd8055014628d43f287430de603343c040098012035c15c86250572000c00087e50ef6068c02240098002123c00180090082068c02182b90eea011624e89d680870ae41374041834608bc5378559013d00263e787c3076608bc1e088450a7e028c2b58041085a1bcc18780090e8501063e1822f0f9e1fa42498011127d00d646883a8806708840fb40318b52171a010c1a307e500164de8a710022001200fc0010751006e1c285c6800b0cb40024011862a0012007c345001d00361f5800e801308d41194001800200540068005004204d451a8071020a097c2288307058210a421780c5002200240b3889d071600cc00d801f0062042c1de848d05460894022819300260632019c00500de043c0c980130dbd00460068001004204d451a81050696097c28283070852050c047808915060564154821b00a100260008015001a008409a8a3500e2041421480fb0012007c07e8031028e0ef4152848c8013000400a8021146a0c1c214842f018a0014008805904ca01bc541810b02f2064c00982cb0dfa002437b4021801a0b040008a35085210bc0628011058e06640458449154a03b4030861f028a12340d684071502008411b8a1313a203ec10b81468043000451a8070802300d402940018026000412a8021006600440024033885e1bba010c42f0dc900460018011014e10bc3744011885210bc37840018b660014019842f0332005400682c1001e126c01a86730852004c0a981491506235c10e897d02de058c11b844f0022008418380010c6e031c0364035802a0ae40064033802a00cc082800c806710bc00a800d0582097c28284510852010412a8189002211d40198a8307da0e2401a82a904360da451d8a27006208a201ac2a3006a089404881588083010c00a800d057214141f483eb0582097c22884290176049c0248a83060e011c1f5825f024e0b0405d850508a210a406a8aa90082089a023c005085205e40fe801302a60b3c04387090e0e029c3814043802a003428283e907d610a4160825f08a204cc04b804700830a8c09e83d1048900d61b28a1f04490046095898d01ea271a006c011001a015a010c68f0d2e10e43494011885210bc06282bd159a00442278a35000a01dc06980b107120e2c0b188af153200841b4859b012a01ac00d810a8043292c55a8203147607da00bcab5061900060cc859b060e001408a80010bce004c01a810112d900460338307000a0044214842f018a2b34006815d04c609a40318a8308e212941f4801700d62aec08580d9138d005e2cd806f008604ba006c05b07d602cc006811b1525003612a800d00ce02da006c429001a0954032830700b610bc0cc80c501662a0c002802107d6041c094815b0946010455d85f7002e01ac2cd8043022e0534027406b833204e2020c19907c22a1407380410271019e00882d4809f0004351804f0026054c34980a70d29019612b834880b7095402d845100420fac08382070321016e22888af08ea0964162404f8d8a1a3436486b10d8e016c3654021801a068410481f9058a06a404d400d88920034118843e801b0fac243804f02762b0405b82650042003416a404f84a629da019c25f04aa0c2409e816100ca00cc048804f06d1016622880c280a324bc22882c102c501260678098808b166c4d58045142d011e09980be807f0e4c002403b8842123201cc1c7095d00c600e801f081500be1f1800e8053036c4d64025810a000a005c44d0015002617f80590151001e0ff844d004a08940ca8007001201fc0bf400783fe11340128225032a01ec003402580f2023c0bf80078246001a00cc3c30009004615c800d02ae0094008842f000a05a406b8003005e08b42ac80c10a0e006432380288023001400880251506045c0878307086222bc00a8199018a04e2014c7e902821f92012c42d057a009415d85ed036a00a40b6819b02a1009615d842d057a2a640b68025146e107c0028429075210b408b84150226043c183819304021bec0988038804b02ec10f8046801b00940b682b9126a100415e800d02b500960128005085e0ae4001802f006205f40a080a1014e1eda018c025085e000c00282b9005e0e4c01280051506))) (q (q (ReplayFast.packedGroup 4 0x2e08880078016001c00c801b0009002e0008029000a053c0238001005200141d4802f001e053c00f800b014a26bc02b80130232005c00680eb01fe012c00e80228053001c00cc0011595001e00080070926004400c80050052000a015c0010053068c015893f045e1f9200cc0010752006c0178007002229144d7800f071a124c06b800302320fbc00b85590ab600342a3803908fe0f22007c0010051001e003801f0002000c3f487e1009a1efc1178a6f00e6156402c83f6800f014400f800b001e013c1d98006801f013c00c8042801b00041d4802f0896003c006401f885a002a009c0e10091002e00580130002011400280a500a626b2009c05500be00fc00f80048017004c020805d0066002c01a40618dd21bbc005c3b30015017e00986e480bb004c377405b808a001202cc22f047229bc16685b8809b000c0d187e8808b004c37981a300a900ce02282b30d15005e0268a3b01fe0c1c0528016801300240194031801200c201cc0090071015e004822080ab00240a94053801202da028c0090f11013e004878680930024138404780120b12022c0090dc1010e004878e807b00240cb402180421a3a01ac0130dd1002e117811c800b004c000800b00561bcc21687e50fd200143e7400b806a002c3db80130dd210b43e587c907f6) (ReplayFast.packedGroup 2 0x4a007c00f007a00640928013804a0012007c0070026002c007810a8033001c00b803d1576042c09280f1147612342f589c4802f005c0a7842d00b5005e00580070216004c0138047085a0c2402d83a902ba006c052802f019626bc01081b900c1004e00380d90216090401680f3007606ea007c03703cd)) (q (ReplayFast.packedGroup 1 0x10c2001c007002e002c087810d150a003c0098a7f0006002455d80f1147612344e28a6d00620032001c0051596005c0268011092600ac00140138752) (ReplayFast.packedGroup 0 0x540008003002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16436 : (runProg 6 (evenMask 217) (s16436,get4 s16436 0) p16436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6631 := (m.poolC false [34, 36] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h76 h90 h94 h100 h114 h119 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u31 := (R u95 Z1553 95)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s16436 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5468 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1067,(R u121 Z2544 121),(R (R (R Z4286 u26 26) u90 90) u112 112)⟩,⟨⟨Z247,(R (R Z5719 u107 107) u114 114),Z247,Z247⟩,(R u121 Z1279 121),(R u57 Z2945 57),(R Z4662 u112 112)⟩,⟨⟨Z493,Z6889,Z493,Z493⟩,Z1729,Z3550,(R Z5115 u100 100)⟩,⟨⟨(R u65 Z849 65),Z7798,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2007 71),Z3825,(R (R Z5337 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5590 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1124 u94 94),(R u116 Z2643 116),(R Z4422 u100 100)⟩,⟨⟨(R u7 Z308 7),Z5828,(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1470 u31 31),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R (R Z4942 u26 26) u90 90) u106 106)⟩,⟨⟨Z618,Z6939,Z618,Z618⟩,(R (R Z1816 u100 100) u107 107),Z3653,(R Z5154 u106 106)⟩,⟨(R (R Z916 u90 90) u114 114),Z2052,Z3875,(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5657 u100 100) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u95 (R u71 Z1172 71) 95),(R (R Z2767 u119 119) u125 125),(R (R Z4489 u100 100) u114 114)⟩,⟨⟨(R u7 Z336 7),Z6715,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u127 (R u95 Z1594 95) 127),Z3375,(R Z4998 u100 100)⟩,⟨⟨(R Z677 u46 46),Z7077,(R Z677 u46 46),(R Z677 u46 46)⟩,Z1902,Z3713,(R (R Z5204 u26 26) u90 90)⟩,⟨(R u28 Z972 28),(R (R Z2157 u44 44) u46 46),(R Z4150 u106 106),(R (R (R Z5378 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5677 u100 100) u107 107),Z141,Z141⟩,Z1222,(R Z2850 u63 63),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨(R u71 Z370 71),Z6799,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1689 65),Z3491,(R (R Z5075 u26 26) u90 90)⟩,⟨⟨(R Z779 u12 12),Z7461,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1960,Z3763,(R (R (R Z5315 u26 26) u90 90) u100 100)⟩,⟨(R u116 Z1009 116),(R Z2346 u125 125),(R Z4228 u112 112),(R (R (R Z5403 u26 26) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5524 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1075,(R u121 Z2551 121),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z287,(R (R (R Z5754 u106 106) u107 107) u112 112),Z287,Z287⟩,(R u28 Z1349 28),(R u121 Z2962 121),Z4698⟩,⟨⟨(R u76 Z522 76),Z6895,(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R Z1760 u100 100) u106 106),Z3595,(R Z5121 u114 114)⟩,⟨(R u65 Z856 65),(R u111 (R u71 Z2018 71) 111),Z3829,(R (R (R Z5343 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5594 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,(R u124 (R u116 Z2697 116) 124),(R Z4446 u114 114)⟩,⟨⟨(R u7 Z317 7),Z5999,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1498 u94 94) u125 125),Z3319,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R Z646 u79 79),Z6974,(R Z646 u79 79),(R Z646 u79 79)⟩,Z1825,Z3663,(R Z5173 u112 112)⟩,⟨Z940,(R (R Z2077 u100 100) u112 112),Z3879,(R (R (R Z5363 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1195,(R u126 Z2800 126),(R Z4500 u100 100)⟩,⟨⟨(R u7 Z342 7),Z6740,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u28 Z1617 28),Z3386,(R Z5006 u114 114)⟩,⟨⟨(R Z701 u94 94),Z7265,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1920,Z3721,(R Z5237 u106 106)⟩,⟨(R u28 Z978 28),(R (R Z2210 u44 44) u47 47),Z4170,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5687 u100 100) u112 112) u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,Z1228,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4576 u106 106)⟩,⟨⟨(R u1 Z398 1),Z6811,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1698 65),Z3503,(R (R (R Z5079 u26 26) u90 90) u107 107)⟩,⟨⟨(R u76 Z796 76),Z7515,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1972,Z3778,(R (R (R Z5320 u26 26) u90 90) u112 112)⟩,⟨Z1023,(R (R Z2396 u106 106) u112 112),Z4244,(R (R Z5409 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5528 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1082,(R Z2585 u54 54),Z4326⟩,⟨⟨Z292,(R (R Z5769 u106 106) u112 112),Z292,Z292⟩,(R u95 Z1384 95),(R u62 (R u57 Z2971 57) 62),(R Z4914 u112 112)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z6918,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,(R (R (R Z1764 u100 100) u106 106) u114 114),Z3620,(R (R Z5129 u100 100) u107 107)⟩,⟨(R Z885 u26 26),Z2038,Z3837,(R (R Z5347 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5614 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1141 7),(R u116 (R (R Z2715 u100 100) u114 114) 116),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u71 Z322 71),Z6359,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u62 Z1515 62),Z3335,Z4955⟩,⟨⟨Z652,Z7055,Z652,Z652⟩,(R (R Z1844 u44 44) u52 52),Z3677,(R (R (R Z5196 u26 26) u90 90) u100 100)⟩,⟨Z947,(R (R Z2082 u100 100) u112 112),(R Z4075 u100 100),(R (R Z5368 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5667 u100 100) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1205,(R u126 Z2813 126),(R Z4520 u107 107)⟩,⟨⟨(R u71 Z362 71),Z6759,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1630 u31 31) u64 64),Z3425,(R Z5021 u107 107)⟩,⟨⟨(R u7 Z707 7),Z7293,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1925,Z3737,(R Z5250 u100 100)⟩,⟨(R u28 Z987 28),(R u111 Z2322 111),Z4179,(R (R (R Z5390 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5693 u100 100) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1232,(R u116 Z2917 116),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨(R u65 Z427 65),Z6834,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1704 65),Z3519,(R (R Z5083 u26 26) u90 90)⟩,⟨⟨Z811,Z7581,Z811,Z811⟩,Z1976,Z3784,(R (R Z5327 u26 26) u90 90)⟩,⟨Z1041,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R Z4260 u26 26) u90 90),(R (R Z5445 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5572 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1103,Z2632,(R Z4346 u114 114)⟩,⟨⟨Z296,(R (R (R Z5796 u107 107) u112 112) u114 114),Z296,Z296⟩,(R (R u28 (R (R Z1418 u12 12) u26 26) 28) u60 60),(R u62 (R u57 Z3129 57) 62),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z6927,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,Z1788,Z3645,(R Z5138 u106 106)⟩,⟨(R (R Z912 u90 90) u114 114),Z2046,Z3866,(R (R (R (R Z5353 u26 26) u90 90) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5653 u100 100) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1161 71),(R Z2741 u54 54),(R (R Z4485 u100 100) u112 112)⟩,⟨⟨(R u71 Z332 71),Z6631,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u127 (R u95 Z1583 95) 127),Z3355,(R (R Z4992 u100 100) u106 106)⟩,⟨⟨Z657,Z7068,Z657,Z657⟩,Z1894,Z3707,(R (R Z5200 u26 26) u90 90)⟩,⟨Z968,(R u121 Z2126 121),Z4124,(R (R (R Z5374 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1212,Z2829,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u71 Z366 71),Z6788,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u1 Z1663 1),Z3469,(R Z5061 u100 100)⟩,⟨⟨Z761,Z7302,Z761,Z761⟩,(R (R Z1945 u46 46) u54 54),Z3759,(R Z5254 u100 100)⟩,⟨Z1002,(R u111 Z2332 111),Z4212,(R (R (R (R Z5397 u26 26) u90 90) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5699 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u57 Z1248 57),(R u57 Z2939 57),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨Z440,Z6885,Z440,Z440⟩,Z1720,Z3534,(R Z5093 u107 107)⟩,⟨⟨(R u65 Z840 65),Z7636,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1987 7),Z3818,(R (R (R Z5333 u26 26) u90 90) u112 112)⟩,⟨Z1050,Z2507,(R (R Z4272 u26 26) u90 90),(R Z5450 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5521 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1070,(R u121 Z2547 121),(R (R (R Z4290 u26 26) u90 90) u114 114)⟩,⟨⟨Z267,(R Z5722 u107 107),Z267,Z267⟩,(R u121 Z1280 121),(R u57 Z2947 57),(R Z4674 u114 114)⟩,⟨⟨Z506,Z6890,Z506,Z506⟩,Z1732,Z3582,Z5116⟩,⟨⟨(R u65 Z851 65),(R Z7826 u119 119),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2010 71),Z3826,(R (R (R Z5340 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5591 u100 100) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1126 u94 94),(R u116 Z2649 116),(R Z4430 u106 106)⟩,⟨⟨(R u7 Z314 7),(R (R Z5838 u112 112) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u95 Z1484 95),(R u126 Z3207 126),(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨Z631,Z6941,Z631,Z631⟩,(R Z1817 u107 107),Z3656,(R (R Z5158 u107 107) u112 112)⟩,⟨Z917,Z2053,Z3876,(R (R (R Z5358 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5658 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,(R (R Z2769 u119 119) u125 125),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u7 Z339 7),Z6716,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u127 (R u95 Z1597 95) 127),Z3382,(R Z4999 u100 100)⟩,⟨⟨Z687,Z7145,Z687,Z687⟩,Z1903,Z3716,(R (R Z5205 u26 26) u90 90)⟩,⟨Z973,(R (R Z2159 u44 44) u46 46),(R Z4154 u107 107),(R (R (R Z5379 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5681 u100 100) u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1223,(R Z2851 u63 63),(R (R Z4568 u106 106) u114 114)⟩,⟨⟨Z386,Z6801,Z386,Z386⟩,(R u65 Z1692 65),Z3498,(R (R (R Z5076 u26 26) u90 90) u100 100)⟩,⟨⟨(R Z780 u12 12),Z7463,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1965,Z3764,(R (R (R Z5317 u26 26) u90 90) u106 106)⟩,⟨(R u116 Z1012 116),(R u126 Z2382 126),(R Z4232 u114 114),(R (R (R Z5404 u26 26) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5525 u100 100) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1076,(R Z2556 u114 114),(R (R Z4296 u26 26) u90 90)⟩,⟨⟨Z288,(R (R (R Z5755 u106 106) u107 107) u114 114),Z288,Z288⟩,(R u95 Z1378 95),(R u121 Z2963 121),(R (R Z4905 u26 26) u90 90)⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z6896,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,(R (R Z1761 u100 100) u114 114),Z3613,Z5122⟩,⟨Z859,(R u111 (R u71 Z2021 71) 111),Z3830,(R (R Z5344 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5595 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1132 7),(R u116 Z2699 116),Z4450⟩,⟨⟨(R u71 Z318 71),Z6029,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u62 Z1504 62),Z3326,(R (R Z4948 u26 26) u90 90)⟩,⟨⟨(R Z647 u79 79),Z6985,(R Z647 u79 79),(R Z647 u79 79)⟩,Z1831,Z3665,(R (R Z5193 u26 26) u90 90)⟩,⟨Z941,(R (R Z2078 u100 100) u112 112),Z3881,(R (R (R Z5364 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5664 u100 100) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1197,(R u126 Z2806 126),(R Z4502 u100 100)⟩,⟨⟨(R u7 Z343 7),Z6741,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u28 Z1618 28),Z3388,Z5007⟩,⟨⟨(R Z702 u94 94),Z7267,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1921,Z3722,(R Z5238 u107 107)⟩,⟨(R u28 Z981 28),Z2295,Z4172,(R (R (R Z5385 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5688 u100 100) u112 112),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1229,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4578 u106 106)⟩,⟨⟨(R u65 Z421 65),Z6813,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1700 65),Z3505,(R (R Z5080 u26 26) u90 90)⟩,⟨⟨Z798,Z7539,Z798,Z798⟩,Z1973,Z3780,(R (R (R Z5321 u26 26) u90 90) u114 114)⟩,⟨Z1025,(R u127 (R u111 Z2441 111) 127),(R (R Z4254 u26 26) u90 90),(R (R Z5412 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5532 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1098 u54 54),(R (R Z2586 u52 52) u54 54),(R Z4330 u106 106)⟩,⟨⟨Z293,(R (R Z5770 u106 106) u112 112),Z293,Z293⟩,(R (R Z1391 u92 92) u123 123),(R u57 Z3032 57),(R Z4915 u114 114)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z6919,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,Z1765,Z3635,(R (R Z5131 u100 100) u112 112)⟩,⟨Z891,Z2041,Z3840,(R (R Z5348 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5619 u107 107) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u7 Z1145 7),Z2719,(R (R Z4476 u100 100) u106 106)⟩,⟨⟨(R u71 Z325 71),Z6371,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u62 Z1516 62),Z3341,(R Z4967 u100 100)⟩,⟨⟨Z653,Z7060,Z653,Z653⟩,Z1871,Z3689,(R (R Z5197 u26 26) u90 90)⟩,⟨Z952,(R u57 Z2086 57),(R Z4084 u106 106),(R (R Z5369 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5668 u100 100) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1206,(R u126 Z2818 126),(R Z4528 u112 112)⟩,⟨⟨(R u71 Z363 71),Z6764,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u95 Z1640 95),Z3427,(R (R Z5023 u107 107) u114 114)⟩,⟨⟨(R u7 Z710 7),Z7294,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1928,Z3739,(R (R Z5251 u100 100) u112 112)⟩,⟨Z997,(R u111 Z2323 111),(R (R Z4192 u26 26) u90 90),(R (R (R Z5391 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5694 u100 100) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1233,(R u116 Z2923 116),(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R u65 Z428 65),Z6856,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1706,Z3521,(R (R Z5085 u26 26) u90 90)⟩,⟨⟨(R u1 Z814 1),Z7605,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1977,Z3789,(R (R (R Z5328 u26 26) u90 90) u100 100)⟩,⟨Z1044,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z4265 u26 26) u90 90) u100 100),(R Z5446 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5587 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1105,(R Z2634 u52 52),Z4350⟩,⟨⟨(R u7 Z304 7),(R (R Z5804 u107 107) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u28 (R (R Z1420 u12 12) u26 26) 28) u60 60),(R u62 (R u57 Z3130 57) 62),(R Z4925 u100 100)⟩,⟨⟨Z599,Z6932,Z599,Z599⟩,(R (R Z1813 u100 100) u107 107),Z3647,(R Z5142 u114 114)⟩,⟨(R Z913 u114 114),Z2047,Z3868,(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5654 u100 100) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u95 (R u71 Z1163 71) 95),(R Z2744 u54 54),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z6633,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,(R u127 (R u95 Z1586 95) 127),Z3357,(R (R Z4993 u100 100) u107 107)⟩,⟨⟨Z658,Z7069,Z658,Z658⟩,Z1895,Z3708,(R (R (R Z5201 u26 26) u90 90) u112 112)⟩,⟨Z969,(R u121 Z2128 121),Z4130,(R (R (R (R Z5375 u26 26) u90 90) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1217,Z2832,(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R u71 Z367 71),Z6793,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u1 Z1666 1),Z3470,(R Z5063 u106 106)⟩,⟨⟨Z768,Z7404,Z768,Z768⟩,(R Z1947 u54 54),Z3760,(R (R Z5271 u106 106) u114 114)⟩,⟨(R u116 Z1003 116),(R u111 Z2334 111),(R Z4214 u106 106),(R (R (R Z5398 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5702 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u121 Z1274 121),(R u57 Z2941 57),(R (R Z4652 u112 112) u114 114)⟩,⟨⟨(R u76 Z467 76),Z6886,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1723,Z3545,(R Z5095 u112 112)⟩,⟨⟨(R u65 Z843 65),Z7705,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1990 7),Z3821,(R (R (R Z5334 u26 26) u90 90) u114 114)⟩,⟨Z1053,(R u57 Z2509 57),(R (R (R Z4274 u26 26) u90 90) u106 106),(R Z5454 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5522 u100 100) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1072,(R u121 Z2548 121),(R (R (R Z4292 u26 26) u90 90) u114 114)⟩,⟨⟨Z269,(R (R Z5732 u112 112) u114 114),Z269,Z269⟩,(R Z1282 u90 90),(R u57 Z2948 57),(R Z4682 u114 114)⟩,⟨⟨(R Z514 u12 12),Z6893,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1735,Z3585,(R Z5117 u106 106)⟩,⟨(R u65 Z853 65),(R u111 (R u71 Z2012 71) 111),Z3827,(R (R Z5341 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5592 u100 100) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1127 u94 94),Z2655,(R Z4434 u107 107)⟩,⟨⟨(R u7 Z315 7),(R (R Z5840 u112 112) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u95 Z1485 95),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R (R Z4945 u26 26) u90 90) u112 112)⟩,⟨⟨Z632,Z6952,Z632,Z632⟩,Z1819,Z3658,(R Z5162 u107 107)⟩,⟨Z926,Z2059,Z3877,(R (R (R Z5359 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5659 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1191,(R Z2770 u125 125),(R (R Z4491 u100 100) u114 114)⟩,⟨⟨(R u7 Z340 7),Z6732,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u95 (R Z1600 u79 79) 95),Z3384,(R Z5002 u106 106)⟩,⟨⟨Z693,Z7147,Z693,Z693⟩,Z1905,Z3718,(R Z5210 u100 100)⟩,⟨(R u28 Z975 28),(R Z2160 u44 44),(R Z4162 u112 112),(R (R (R Z5382 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5682 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1224,Z2878,(R Z4570 u106 106)⟩,⟨⟨Z387,Z6807,Z387,Z387⟩,(R u65 Z1694 65),Z3500,(R (R Z5077 u26 26) u90 90)⟩,⟨⟨(R Z783 u12 12),Z7469,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1968,Z3775,(R (R (R Z5318 u26 26) u90 90) u107 107)⟩,⟨(R u116 Z1015 116),(R u126 Z2384 126),Z4236,(R (R (R Z5405 u26 26) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5526 u100 100) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1077,(R (R Z2581 u52 52) u54 54),(R (R Z4302 u26 26) u90 90)⟩,⟨⟨Z289,(R (R Z5762 u106 106) u114 114),Z289,Z289⟩,(R u95 Z1379 95),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4910⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z6900 u119 119),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,(R (R (R Z1762 u100 100) u106 106) u114 114),Z3615,(R Z5127 u100 100)⟩,⟨Z864,Z2030,Z3831,(R (R (R Z5345 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5610 u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1135 7),(R u124 (R u116 Z2701 116) 124),Z4458⟩,⟨⟨(R u71 Z319 71),Z6031,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u62 Z1509 62),Z3328,(R (R Z4949 u26 26) u90 90)⟩,⟨⟨(R Z649 u79 79),Z7011,(R Z649 u79 79),(R Z649 u79 79)⟩,(R (R Z1839 u44 44) u52 52),Z3671,(R (R Z5194 u26 26) u90 90)⟩,⟨Z942,(R Z2079 u100 100),Z4056,(R (R (R Z5366 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1200,(R u126 Z2807 126),(R Z4514 u106 106)⟩,⟨⟨(R u7 Z344 7),Z6756,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1620,Z3390,(R Z5013 u106 106)⟩,⟨⟨(R Z703 u94 94),Z7273,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1923,Z3733,(R Z5247 u100 100)⟩,⟨Z982,(R (R Z2316 u46 46) u47 47),Z4176,(R (R (R Z5386 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5689 u100 100) u112 112),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1230,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4592 u107 107)⟩,⟨⟨(R u65 Z422 65),Z6831,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1701 65),Z3506,(R (R (R Z5081 u26 26) u90 90) u112 112)⟩,⟨⟨(R u76 Z801 76),Z7541,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1974,Z3782,(R (R Z5322 u26 26) u90 90)⟩,⟨Z1028,(R (R u111 (R (R Z2449 u79 79) u107 107) 111) u112 112),(R (R Z4256 u26 26) u90 90),(R Z5443 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5543 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1100 u54 54),Z2613,(R Z4334 u107 107)⟩,⟨⟨Z294,(R (R Z5776 u106 106) u114 114),Z294,Z294⟩,(R u28 Z1399 28),(R u57 Z3033 57),Z4916⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z6924,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,Z1773,Z3642,(R (R Z5132 u100 100) u114 114)⟩,⟨Z902,Z2042,Z3854,(R (R Z5349 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z5638 u114 114),Z35,Z35⟩,(R u7 Z1148 7),Z2735,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u71 Z326 71),Z6603,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u62 Z1520 62),Z3351,(R Z4979 u100 100)⟩,⟨⟨Z654,Z7061,Z654,Z654⟩,Z1879,Z3691,(R (R (R Z5198 u26 26) u90 90) u106 106)⟩,⟨Z964,(R u57 Z2089 57),(R Z4088 u107 107),(R (R Z5370 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5669 u100 100) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1207,(R Z2821 u114 114),Z4534⟩,⟨⟨(R u71 Z364 71),Z6785,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z3428,Z5031⟩,⟨⟨(R u7 Z716 7),Z7299,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1931,Z3756,(R (R Z5252 u100 100) u114 114)⟩,⟨Z999,(R u111 Z2325 111),(R Z4206 u100 100),(R (R Z5393 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5695 u100 100) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1234,(R (R Z2928 u119 119) u128 128),(R Z4602 u107 107)⟩,⟨⟨(R u65 Z430 65),Z6858,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1712,Z3524,(R Z5090 u100 100)⟩,⟨⟨(R u1 Z817 1),Z7607,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1981 7),Z3801,(R (R (R Z5330 u26 26) u90 90) u106 106)⟩,⟨Z1046,(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z4266 u26 26) u90 90) u100 100),(R (R Z5448 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5588 u100 100) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1106,(R Z2637 u52 52),Z4358⟩,⟨⟨(R u7 Z305 7),(R Z5824 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1447,(R u62 (R u57 Z3131 57) 62),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z609,Z6933,Z609,Z609⟩,(R Z1814 u100 100),Z3649,(R (R Z5150 u106 106) u112 112)⟩,⟨(R (R Z914 u90 90) u114 114),Z2049,Z3873,(R (R (R Z5355 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5655 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),Z2764,(R (R Z4487 u100 100) u112 112)⟩,⟨⟨Z334,Z6635,Z334,Z334⟩,(R u127 (R u95 Z1588 95) 127),Z3359,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨Z663,Z7074,Z663,Z663⟩,Z1896,Z3710,(R (R (R Z5202 u26 26) u90 90) u114 114)⟩,⟨Z970,(R (R Z2131 u106 106) u107 107),Z4139,(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5675 u100 100) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1219,Z2848,(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R u71 Z368 71),Z6795,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u1 Z1672 1),Z3471,(R Z5067 u114 114)⟩,⟨⟨Z772,Z7416,Z772,Z772⟩,(R (R Z1949 u46 46) u54 54),Z3761,(R Z5274 u106 106)⟩,⟨(R u116 Z1006 116),(R u111 Z2336 111),(R Z4216 u106 106),(R (R (R Z5399 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5710 u106 106) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u121 Z1276 121),(R u57 Z2942 57),(R Z4654 u112 112)⟩,⟨⟨(R u76 Z477 76),Z6887,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1724,Z3546,(R Z5096 u114 114)⟩,⟨⟨(R u65 Z845 65),Z7707,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1993 7),Z3823,(R (R Z5335 u26 26) u90 90)⟩,⟨Z1056,(R u57 Z2512 57),(R (R (R Z4276 u26 26) u90 90) u106 106),(R Z5458 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5523 u100 100) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1073,(R u121 Z2550 121),(R (R Z4294 u26 26) u90 90)⟩,⟨⟨Z270,(R Z5740 u114 114),Z270,Z270⟩,Z1341,(R u121 Z2961 121),Z4694⟩,⟨⟨(R Z515 u12 12),Z6894,(R Z515 u12 12),(R Z515 u12 12)⟩,(R (R (R Z1759 u100 100) u106 106) u114 114),Z3589,(R Z5118 u107 107)⟩,⟨(R u65 Z854 65),(R u71 Z2016 71),Z3828,(R (R (R Z5342 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5593 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1128 u94 94),(R (R Z2665 u119 119) u123 123),(R Z4442 u112 112)⟩,⟨⟨(R u7 Z316 7),(R Z5854 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u95 Z1487 95),Z3318,(R (R (R Z4946 u26 26) u90 90) u114 114)⟩,⟨⟨Z635,Z6963,Z635,Z635⟩,Z1822,Z3661,Z5168⟩,⟨Z938,Z2072,Z3878,(R (R (R Z5360 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5660 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1193,(R (R Z2771 u119 119) u125 125),(R Z4494 u100 100)⟩,⟨⟨(R u7 Z341 7),Z6733,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1606,Z3385,(R Z5003 u107 107)⟩,⟨⟨(R Z699 u94 94),Z7158,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1919,Z3719,(R Z5235 u100 100)⟩,⟨Z976,(R (R Z2162 u44 44) u46 46),(R Z4166 u114 114),(R (R (R (R Z5383 u26 26) u90 90) u107 107) u112 112)⟩⟩,⟨⟨⟨Z164,(R Z5683 u100 100),Z164,Z164⟩,Z1226,Z2888,(R Z4574 u106 106)⟩,⟨⟨(R u1 Z389 1),Z6810,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1695 65),Z3501,(R (R (R Z5078 u26 26) u90 90) u106 106)⟩,⟨⟨(R u76 Z795 76),Z7490,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1971,Z3776,(R (R Z5319 u26 26) u90 90)⟩,⟨(R Z1017 u92 92),(R u126 Z2394 126),Z4242,(R (R Z5408 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5527 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1078,(R (R Z2582 u52 52) u54 54),(R Z4322 u100 100)⟩,⟨⟨Z290,(R (R (R Z5768 u106 106) u112 112) u114 114),Z290,Z290⟩,Z1381,(R u62 (R u57 Z2970 57) 62),(R Z4911 u106 106)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z6909,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,(R (R Z1763 u106 106) u114 114),Z3619,(R (R Z5128 u100 100) u106 106)⟩,⟨Z877,Z2033,Z3833,(R (R (R Z5346 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5611 u106 106) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1139 7),(R u124 (R u116 Z2710 116) 124),(R Z4472 u100 100)⟩,⟨⟨(R u71 Z321 71),Z6053,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u62 Z1510 62),Z3331,(R Z4954 u100 100)⟩,⟨⟨(R Z651 u79 79),Z7054,(R Z651 u79 79),(R Z651 u79 79)⟩,(R (R Z1842 u44 44) u52 52),Z3675,(R (R Z5195 u26 26) u90 90)⟩,⟨Z944,(R (R Z2081 u100 100) u112 112),(R (R Z4060 u26 26) u90 90),(R (R (R Z5367 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5666 u100 100) u106 106) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1203,(R u126 Z2812 126),(R Z4516 u106 106)⟩,⟨⟨(R u71 Z361 71),Z6757,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z1623 28),Z3422,(R (R Z5015 u106 106) u114 114)⟩,⟨⟨(R Z704 u94 94),(R Z7286 u119 119),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1924,Z3735,(R (R Z5249 u100 100) u107 107)⟩,⟨(R u28 Z984 28),(R (R Z2318 u46 46) u47 47),Z4178,(R (R (R Z5387 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5690 u100 100) u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1231,(R u116 Z2916 116),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u65 Z424 65),Z6832,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1703 65),Z3517,(R (R (R Z5082 u26 26) u90 90) u114 114)⟩,⟨⟨(R (R Z808 u79 79) u112 112),Z7547,(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,Z1975,Z3783,(R (R Z5324 u26 26) u90 90)⟩,⟨Z1032,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R Z4258 u26 26) u90 90),(R (R Z5444 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5545 u106 106) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1101 u54 54),Z2626,(R Z4342 u112 112)⟩,⟨⟨Z295,(R Z5780 u106 106),Z295,Z295⟩,(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u57 Z3034 57),Z4917⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z6925,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,Z1787,Z3644,(R Z5134 u100 100)⟩,⟨(R Z911 u90 90),Z2044,Z3861,(R (R (R Z5352 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5643,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1158 71),(R Z2740 u54 54),(R (R Z4480 u100 100) u107 107)⟩,⟨⟨(R u71 Z329 71),Z6611,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u95 Z1580 95),Z3353,(R Z4991 u100 100)⟩,⟨⟨Z655,Z7063,Z655,Z655⟩,Z1893,Z3696,(R (R (R Z5199 u26 26) u90 90) u107 107)⟩,⟨Z966,(R u57 Z2095 57),(R Z4096 u112 112),(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5672 u100 100) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,Z2826,Z4542⟩,⟨⟨(R u71 Z365 71),Z6786,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1659,Z3458,(R (R Z5057 u26 26) u90 90)⟩,⟨⟨Z758,Z7300,Z758,Z758⟩,Z1937,Z3758,(R Z5253 u100 100)⟩,⟨(R u116 Z1000 116),Z2330,(R Z4208 u100 100),(R (R Z5394 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5698 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1235,(R u57 Z2938 57),(R Z4610 u107 107)⟩,⟨⟨(R u65 Z431 65),Z6884,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1715,Z3531,(R Z5092 u106 106)⟩,⟨⟨(R u1 Z823 1),Z7613,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1984 7),Z3806,(R (R (R Z5331 u26 26) u90 90) u107 107)⟩,⟨Z1049,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z4268 u26 26) u90 90) u100 100),(R Z5449 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5589 u100 100) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1123 u94 94),(R u116 Z2642 116),(R Z4374 u100 100)⟩,⟨⟨(R u7 Z306 7),(R Z5825 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1469 u31 31),(R u62 Z3183 62),(R (R (R Z4940 u26 26) u90 90) u100 100)⟩,⟨⟨Z615,Z6938,Z615,Z615⟩,(R (R Z1815 u100 100) u107 107),Z3651,(R (R Z5151 u106 106) u114 114)⟩,⟨(R (R Z915 u90 90) u114 114),Z2050,Z3874,(R (R (R (R Z5356 u26 26) u90 90) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5656 u100 100) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u95 (R u71 Z1169 71) 95),(R (R Z2766 u119 119) u125 125),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R u7 Z335 7),Z6713,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u127 (R u95 Z1592 95) 127),Z3373,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨Z664,Z7075,Z664,Z664⟩,Z1900,Z3712,(R (R Z5203 u26 26) u90 90)⟩,⟨Z971,Z2145,(R Z4142 u100 100),(R (R (R Z5377 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5676 u100 100) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1221,(R Z2849 u63 63),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨(R u71 Z369 71),Z6798,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u1 Z1675 1),Z3472,(R (R Z5073 u26 26) u90 90)⟩,⟨⟨Z774,Z7437,Z774,Z774⟩,Z1951,Z3762,Z5288⟩,⟨Z1008,Z2339,(R Z4220 u107 107),(R (R (R Z5400 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5714 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u121 Z1277 121),(R u57 Z2943 57),(R Z4660 u112 112)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6888,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1726,Z3547,Z5098⟩,⟨⟨(R u65 Z847 65),Z7713,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1996 7),Z3824,(R (R Z5336 u26 26) u90 90)⟩,⟨Z1058,(R u57 Z2518 57),(R (R (R Z4278 u26 26) u90 90) u107 107),Z5461⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16436 ok16436)
